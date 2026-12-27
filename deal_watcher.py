#!/usr/bin/env python3
"""
Gaming & Electronics Multi-Retailer Discord Deal Notifier (v2)
Zero external dependencies (Python 3.9+ standard library only).

Monitors:
  1. Best Buy Open-Box & Clearance (Official Best Buy API — free key)
  2. Amazon Top Price Drops (CamelCamelCamel RSS — no key needed)
  3. Multi-Retailer Gaming Deals across Best Buy, Amazon, Walmart, Target,
     Newegg, Micro Center, B&H Photo, GameStop, Costco, Lenovo, Dell, HP, eBay
     via Slickdeals Frontpage/Popular/Open-Box RSS + Reddit
     (r/buildapcsales, r/LaptopDeals, r/ConsoleDeals)
  4. Optional CheapShark PC Game Deals

Features:
  - Price-Target Sniper (like "$200 PS5" or "$1000 RTX 5070 Ti laptop") with
    min_price floors to prevent cheap accessories from triggering false alerts
  - Automatic retailer detection & tagging
  - High-signal filtering (upvote thresholds, % off thresholds, Frontpage curation)
  - SQLite deduplication (tracks price drops even if an item was seen higher before!)
  - Rich color-coded Discord Webhook embeds with 429 rate-limit handling
"""

from __future__ import annotations

import argparse
import html
import json
import logging
import os
import re
import sqlite3
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CONFIG_PATH = SCRIPT_DIR / "config.json"
DEFAULT_DB_PATH = SCRIPT_DIR / "seen_deals.db"
DEFAULT_USER_AGENT = "GamingDealsDiscordNotifier/2.0 (+local-personal-script)"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
log = logging.getLogger("deal_watcher")

PRICE_RE = re.compile(r"\$\s?(\d{1,4}(?:,\d{3})*(?:\.\d{2})?)")
TAG_RE = re.compile(r"<[^>]+>")

CATEGORY_COLORS = {
    "price_target": 0xEF4444, # Bright Red — instant snipe alert!
    "open_box": 0x0046BE,     # Best Buy Blue
    "wishlist": 0xF59E0B,     # Gold
    "gpu": 0x8B5CF6,          # Purple
    "laptop": 0xF97316,       # Orange
    "storage": 0x3B82F6,      # Blue
    "monitor": 0x14B8A6,      # Teal
    "peripherals": 0xEC4899,  # Pink
    "pc_parts": 0x6366F1,     # Indigo
    "console": 0x10B981,      # Emerald
    "games": 0x22C55E,        # Green
    "default": 0x5865F2,      # Discord Blurple
}

RETAILER_PATTERNS: list[tuple[str, tuple[str, ...]]] = [
    ("Best Buy", ("bestbuy.com", "best buy")),
    ("Amazon", ("amazon.com", "amzn.to", "camelcamelcamel.com", "amazon")),
    ("Newegg", ("newegg.com", "newegg")),
    ("Walmart", ("walmart.com", "walmart")),
    ("Target", ("target.com", "target")),
    ("Micro Center", ("microcenter.com", "micro center", "microcenter")),
    ("B&H Photo", ("bhphotovideo.com", "b&h")),
    ("GameStop", ("gamestop.com", "gamestop")),
    ("Costco", ("costco.com", "costco")),
    ("Lenovo", ("lenovo.com", "lenovo")),
    ("Dell", ("dell.com", "alienware")),
    ("HP", ("hp.com", "hp omen")),
    ("eBay", ("ebay.com", "ebay")),
    ("Antonline", ("antonline.com", "antonline")),
    ("Woot", ("woot.com", "woot")),
]


@dataclass
class Deal:
    deal_id: str
    title: str
    url: str
    source: str
    retailer: str = ""
    price: str = ""
    price_num: float | None = None
    discount_pct: float | None = None
    score_label: str = ""
    summary: str = ""
    category: str = "default"
    is_wishlist: bool = False
    wishlist_match: str = ""
    is_price_target: bool = False
    target_name: str = ""


def load_config(path: Path) -> dict[str, Any]:
    if not path.exists():
        raise FileNotFoundError(f"Config file not found: {path}")
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


SLICKDEALS_ID_RE = re.compile(r"/f/(\d+)")


def normalize_title_key(title: str) -> str:
    """Canonical title fingerprint for cross-feed deduplication (ignores prices & punctuation)."""
    t = PRICE_RE.sub("", (title or "").lower())
    t = re.sub(r"\b(open[- ]?box|free shipping|shipping|plus|w/|with|from|at)\b", " ", t)
    t = re.sub(r"[^a-z0-9]+", " ", t).strip()
    return t[:120]


def canonical_rss_id(guid: str, link: str) -> str:
    """Builds a source-independent deal ID so the same item across multiple RSS feeds never double-posts."""
    for candidate in (link, guid):
        m = SLICKDEALS_ID_RE.search(candidate or "")
        if m:
            return f"slickdeals:{m.group(1)}"
    raw = (link or guid or "").strip()
    parsed = urllib.parse.urlsplit(raw)
    if parsed.scheme and parsed.netloc:
        clean_url = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc.lower(), parsed.path.rstrip("/"), "", ""))
        return f"url:{clean_url}"
    return f"guid:{raw}"


def keyword_in_text(keyword: str, text: str) -> bool:
    """Matches keyword on alphanumeric word boundaries to prevent partial-word false positives."""
    k = keyword.strip().lower()
    if not k:
        return False
    return re.search(rf"(?<![a-z0-9]){re.escape(k)}(?![a-z0-9])", text) is not None


def init_db(db_path: Path) -> sqlite3.Connection:
    conn = sqlite3.connect(db_path)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS seen_deals (
            deal_id TEXT PRIMARY KEY,
            source TEXT NOT NULL,
            title TEXT NOT NULL,
            title_key TEXT,
            price_num REAL,
            seen_at TEXT NOT NULL
        )
        """
    )
    cols = {row[1] for row in conn.execute("PRAGMA table_info(seen_deals)").fetchall()}
    if "price_num" not in cols:
        conn.execute("ALTER TABLE seen_deals ADD COLUMN price_num REAL")
    if "title_key" not in cols:
        conn.execute("ALTER TABLE seen_deals ADD COLUMN title_key TEXT")
    conn.commit()
    return conn


def should_notify_deal(conn: sqlite3.Connection, deal: Deal) -> bool:
    """Returns True if unseen by both deal_id and title fingerprint, OR if price dropped >= 5%."""
    tkey = normalize_title_key(deal.title)
    row = conn.execute(
        "SELECT price_num FROM seen_deals WHERE deal_id = ?", (deal.deal_id,)
    ).fetchone()
    if row is None and tkey:
        row = conn.execute(
            "SELECT price_num FROM seen_deals WHERE title_key = ?", (tkey,)
        ).fetchone()
    if row is None:
        return True
    prev_price = row[0]
    if prev_price is not None and deal.price_num is not None and deal.price_num < prev_price * 0.95:
        return True
    return False


def mark_seen(conn: sqlite3.Connection, deal: Deal) -> None:
    tkey = normalize_title_key(deal.title)
    conn.execute(
        """
        INSERT INTO seen_deals (deal_id, source, title, title_key, price_num, seen_at)
        VALUES (?, ?, ?, ?, ?, ?)
        ON CONFLICT(deal_id) DO UPDATE SET
            title_key = excluded.title_key,
            price_num = excluded.price_num,
            seen_at = excluded.seen_at
        """,
        (deal.deal_id, deal.source, deal.title, tkey, deal.price_num, datetime.now(timezone.utc).isoformat()),
    )
    conn.commit()


def clean_text(raw: str) -> str:
    text = html.unescape(raw or "")
    text = TAG_RE.sub(" ", text)
    return re.sub(r"\s+", " ", text).strip()


def extract_price_info(text: str) -> tuple[str, float | None]:
    matches = PRICE_RE.findall(text or "")
    if not matches:
        return "", None
    # Use the first extracted dollar value as primary deal price
    raw_num = matches[0]
    try:
        val = float(raw_num.replace(",", ""))
        return f"${raw_num}", val
    except ValueError:
        return f"${raw_num}", None


def detect_retailer(title: str, url: str, summary: str = "", default: str = "") -> str:
    blob = f"{url} {title} {summary}".lower()
    for name, tokens in RETAILER_PATTERNS:
        if any(tok in blob for tok in tokens):
            return name
    return default or "Retailer"


def http_get(url: str, user_agent: str = DEFAULT_USER_AGENT, timeout: int = 20) -> bytes:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": user_agent,
            "Accept": "application/json, application/xml, application/rss+xml, text/xml;q=0.9, */*;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def detect_category(title: str, source: str) -> str:
    t = title.lower()
    if source == "CheapShark":
        return "games"
    if "open-box" in t or "open box" in t or "Best Buy Open-Box" in source:
        return "open_box"
    if any(k in t for k in ("laptop", "strix", "zephyrus", "legion", "alienware", "omen", "victus", "nitro", "raider")):
        return "laptop"
    if any(k in t for k in ("rtx", "radeon", "rx ", "gpu", "graphics card", "geforce")):
        return "gpu"
    if any(k in t for k in ("ssd", "nvme", "m.2", "hard drive", "hdd", "storage", "microsd")):
        return "storage"
    if any(k in t for k in ("monitor", "oled", "144hz", "165hz", "240hz", "360hz", "ultrawide", "1440p", "4k")):
        return "monitor"
    if any(k in t for k in ("mouse", "keyboard", "headset", "headphone", "mic", "microphone", "controller", "webcam", "mousepad")):
        return "peripherals"
    if any(k in t for k in ("ps5", "playstation", "xbox", "nintendo", "switch", "steam deck", "rog ally", "legion go")):
        return "console"
    if any(k in t for k in ("ryzen", "intel", "cpu", "motherboard", "b550", "b650", "am4", "am5", "ram", "ddr4", "ddr5", "psu", "power supply", "aio", "cooler", "case")):
        return "pc_parts"
    return "default"


def check_price_targets(
    title: str,
    summary: str,
    price_num: float | None,
    price_targets: list[dict[str, Any]],
    global_excludes: list[str] | None = None,
) -> str:
    """Returns matched target name if title keywords match AND min_price <= price_num <= max_price."""
    if price_num is None or not price_targets:
        return ""
    title_l = (title or "").lower()
    full_l = f"{title} {summary}".lower()
    for bad in (global_excludes or []):
        if keyword_in_text(bad, title_l):
            return ""
    for rule in price_targets:
        keywords = [k.strip().lower() for k in rule.get("keywords", []) if k.strip()]
        if not keywords:
            continue
        match_mode = rule.get("match", "any").lower()
        kw_ok = (
            all(keyword_in_text(k, title_l) for k in keywords)
            if match_mode == "all"
            else any(keyword_in_text(k, title_l) for k in keywords)
        )
        if not kw_ok:
            continue
        rule_excludes = [e.strip().lower() for e in rule.get("exclude", []) if e.strip()]
        if any(keyword_in_text(e, full_l) for e in rule_excludes):
            continue
        min_p = float(rule.get("min_price", 0))
        max_p = float(rule.get("max_price", 999999))
        if min_p <= price_num <= max_p:
            return str(rule.get("name", keywords[0]))
    return ""


def matches_filters(
    title: str,
    summary: str,
    include_keywords: list[str],
    exclude_keywords: list[str],
    wishlist_keywords: list[str],
    require_include: bool = True,
) -> tuple[bool, str]:
    """Matches electronics keywords strictly against the deal title on word boundaries."""
    title_l = (title or "").lower()

    for bad in exclude_keywords:
        if keyword_in_text(bad, title_l):
            return False, ""

    for wish in wishlist_keywords:
        if keyword_in_text(wish, title_l):
            return True, wish.strip()

    if not require_include or not include_keywords:
        return True, ""

    for kw in include_keywords:
        if keyword_in_text(kw, title_l):
            return True, ""

    return False, ""


def fetch_bestbuy_open_box(bb_cfg: dict[str, Any], config: dict[str, Any]) -> list[Deal]:
    """
    Uses the official free Best Buy Developer API:
      - /beta/products/openBox(categoryId=...) for Open-Box gaming laptops, consoles, GPUs, monitors
      - Optionally /v1/products(...) for steep clearance / on-sale discounts
    """
    api_key = (bb_cfg.get("api_key") or "").strip()
    if not api_key or "PASTE_YOUR_BEST_BUY_API_KEY" in api_key:
        return []

    deals: list[Deal] = []
    ua = config.get("user_agent", DEFAULT_USER_AGENT)
    min_discount = float(bb_cfg.get("min_discount_percent", 30))
    categories = bb_cfg.get("category_ids", ["pcmcat287600050003", "abcat0700000", "abcat0500000"])
    include_kw = config.get("include_keywords", [])
    exclude_kw = config.get("exclude_keywords", [])
    wishlist_kw = config.get("wishlist_keywords", [])
    price_targets = config.get("price_targets", [])
    allowed_conditions = {c.lower() for c in bb_cfg.get("conditions", ["excellent", "good", "fair"])}

    for cat_id in categories:
        url = (
            f"https://api.bestbuy.com/beta/products/openBox(categoryId={urllib.parse.quote(cat_id)})"
            f"?apiKey={urllib.parse.quote(api_key)}&pageSize=50"
        )
        try:
            raw = http_get(url, user_agent=ua)
            payload = json.loads(raw.decode("utf-8"))
            for item in payload.get("results", []):
                sku = str(item.get("sku", ""))
                title = clean_text((item.get("names") or {}).get("title", ""))
                web_url = (item.get("links") or {}).get("web") or f"https://www.bestbuy.com/site/searchpage.jsp?st={sku}"
                offers = item.get("offers") or []
                if not sku or not title or not offers:
                    continue

                # Pick the lowest-priced qualifying open-box condition offer
                best_offer = None
                best_price = None
                for offer in offers:
                    cond = str(offer.get("condition", "")).lower()
                    if allowed_conditions and cond and not any(c in cond for c in allowed_conditions):
                        continue
                    prices = offer.get("prices") or {}
                    curr = prices.get("current")
                    if curr is None:
                        continue
                    curr_f = float(curr)
                    if best_price is None or curr_f < best_price:
                        best_price = curr_f
                        best_offer = offer

                if best_offer is None or best_price is None:
                    continue

                prices = best_offer.get("prices") or {}
                reg_price = float(prices.get("regular") or 0)
                cond_label = str(best_offer.get("condition", "Open-Box")).title()
                pct_off = ((reg_price - best_price) / reg_price * 100.0) if reg_price > 0 else 0.0

                target_hit = check_price_targets(title, cond_label, best_price, price_targets)
                keep, wish_hit = matches_filters(
                    title, cond_label, include_kw, exclude_kw, wishlist_kw, require_include=True
                )

                if not target_hit and (not keep or pct_off < min_discount):
                    continue

                price_str = f"${best_price:,.2f}"
                if reg_price > best_price:
                    price_str += f" (was ${reg_price:,.2f}, {int(round(pct_off))}% off)"

                cat = "price_target" if target_hit else ("wishlist" if wish_hit else "open_box")
                deals.append(
                    Deal(
                        deal_id=f"bestbuy_openbox:{sku}:{cond_label.lower()}",
                        title=f"[Open-Box {cond_label}] {title}",
                        url=web_url,
                        source="Best Buy Open-Box API",
                        retailer="Best Buy",
                        price=price_str,
                        price_num=best_price,
                        discount_pct=pct_off,
                        score_label=f"Open-Box {cond_label} | {int(round(pct_off))}% off",
                        category=cat,
                        is_wishlist=bool(wish_hit),
                        wishlist_match=wish_hit,
                        is_price_target=bool(target_hit),
                        target_name=target_hit,
                    )
                )
            time.sleep(0.35)  # Respect Best Buy QPS limits
        except Exception as exc:
            log.warning("Best Buy Open-Box API error for category %s: %s", cat_id, exc)

    return deals


def fetch_reddit_deals(
    subreddit: str,
    min_upvotes: int,
    limit: int,
    config: dict[str, Any],
    require_include: bool,
) -> list[Deal]:
    """Fetches deals from Reddit JSON (for upvote quality filtering), falling back to RSS."""
    deals: list[Deal] = []
    ua = config.get("user_agent", DEFAULT_USER_AGENT)
    include_kw = config.get("include_keywords", [])
    exclude_kw = config.get("exclude_keywords", [])
    wishlist_kw = config.get("wishlist_keywords", [])
    price_targets = config.get("price_targets", [])

    json_url = f"https://www.reddit.com/r/{subreddit}/hot.json?limit={limit}"
    try:
        raw = http_get(json_url, user_agent=ua)
        payload = json.loads(raw.decode("utf-8"))
        children = payload.get("data", {}).get("children", [])
        for child in children:
            post = child.get("data", {})
            if post.get("stickied") or post.get("over_18"):
                continue
            flair = (post.get("link_flair_text") or "").lower()
            if any(x in flair for x in ("expired", "out of stock", "meta", "discussion")):
                continue

            post_id = post.get("id", "")
            title = clean_text(post.get("title", ""))
            score = int(post.get("score", 0))
            num_comments = int(post.get("num_comments", 0))
            permalink = f"https://www.reddit.com{post.get('permalink', '')}"
            direct_url = post.get("url_overridden_by_dest") or permalink

            price_str, price_num = extract_price_info(title)
            target_hit = check_price_targets(title, flair, price_num, price_targets)
            keep, wish_hit = matches_filters(
                title, flair, include_kw, exclude_kw, wishlist_kw, require_include=require_include
            )
            if not target_hit and not keep:
                continue

            if not target_hit:
                effective_min = max(10, min_upvotes // 2) if wish_hit else min_upvotes
                if score < effective_min:
                    continue

            retailer = detect_retailer(title, direct_url, default="Various")
            cat = "price_target" if target_hit else ("wishlist" if wish_hit else detect_category(title, f"r/{subreddit}"))
            deals.append(
                Deal(
                    deal_id=f"reddit:{subreddit}:{post_id}",
                    title=title,
                    url=direct_url if direct_url.startswith("http") else permalink,
                    source=f"r/{subreddit}",
                    retailer=retailer,
                    price=price_str,
                    price_num=price_num,
                    score_label=f"{score} upvotes | {num_comments} comments",
                    summary=f"[Reddit thread]({permalink})",
                    category=cat,
                    is_wishlist=bool(wish_hit),
                    wishlist_match=wish_hit,
                    is_price_target=bool(target_hit),
                    target_name=target_hit,
                )
            )
        return deals
    except Exception as exc:
        log.warning("Reddit JSON failed for r/%s (%s); trying RSS fallback...", subreddit, exc)

    rss_url = f"https://www.reddit.com/r/{subreddit}/hot/.rss?limit={limit}"
    try:
        raw = http_get(rss_url, user_agent=ua)
        root = ET.fromstring(raw)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        for entry in root.findall("atom:entry", ns):
            entry_id = (entry.findtext("atom:id", default="", namespaces=ns) or "").strip()
            title = clean_text(entry.findtext("atom:title", default="", namespaces=ns) or "")
            link_el = entry.find("atom:link", ns)
            link = link_el.attrib.get("href", "") if link_el is not None else ""
            if not entry_id or not title:
                continue
            price_str, price_num = extract_price_info(title)
            target_hit = check_price_targets(title, "", price_num, price_targets)
            keep, wish_hit = matches_filters(
                title, "", include_kw, exclude_kw, wishlist_kw, require_include=True
            )
            if not target_hit and not keep:
                continue
            retailer = detect_retailer(title, link, default="Various")
            cat = "price_target" if target_hit else ("wishlist" if wish_hit else detect_category(title, f"r/{subreddit}"))
            deals.append(
                Deal(
                    deal_id=f"reddit_rss:{subreddit}:{entry_id}",
                    title=title,
                    url=link,
                    source=f"r/{subreddit} (RSS)",
                    retailer=retailer,
                    price=price_str,
                    price_num=price_num,
                    score_label="Hot feed",
                    category=cat,
                    is_wishlist=bool(wish_hit),
                    wishlist_match=wish_hit,
                    is_price_target=bool(target_hit),
                    target_name=target_hit,
                )
            )
    except Exception as exc:
        log.error("Reddit RSS fallback also failed for r/%s: %s", subreddit, exc)

    return deals


def fetch_generic_rss(
    feed_url: str,
    source_name: str,
    config: dict[str, Any],
    default_retailer: str = "",
    score_label: str = "Curated Deal",
) -> list[Deal]:
    deals: list[Deal] = []
    ua = config.get("user_agent", DEFAULT_USER_AGENT)
    include_kw = config.get("include_keywords", [])
    exclude_kw = config.get("exclude_keywords", [])
    wishlist_kw = config.get("wishlist_keywords", [])
    price_targets = config.get("price_targets", [])

    try:
        raw = http_get(feed_url, user_agent=ua)
        root = ET.fromstring(raw)
        for item in root.findall(".//item"):
            title = clean_text(item.findtext("title") or "")
            link = (item.findtext("link") or "").strip()
            guid = (item.findtext("guid") or link).strip()
            desc = clean_text(item.findtext("description") or "")
            if not title or not guid:
                continue

            price_str, price_num = extract_price_info(title)
            if not price_str:
                price_str, price_num = extract_price_info(desc)

            target_hit = check_price_targets(title, desc, price_num, price_targets, global_excludes=exclude_kw)
            keep, wish_hit = matches_filters(
                title, desc, include_kw, exclude_kw, wishlist_kw, require_include=True
            )
            if not target_hit and not keep:
                continue

            retailer = detect_retailer(title, link, desc, default=default_retailer or "Retailer")
            cat = "price_target" if target_hit else ("wishlist" if wish_hit else detect_category(title, source_name))
            deals.append(
                Deal(
                    deal_id=canonical_rss_id(guid, link),
                    title=title,
                    url=link,
                    source=source_name,
                    retailer=retailer,
                    price=price_str,
                    price_num=price_num,
                    score_label=score_label,
                    summary=desc[:220] + ("..." if len(desc) > 220 else ""),
                    category=cat,
                    is_wishlist=bool(wish_hit),
                    wishlist_match=wish_hit,
                    is_price_target=bool(target_hit),
                    target_name=target_hit,
                )
            )
    except Exception as exc:
        log.warning("Failed to fetch RSS %s: %s", source_name, exc)

    return deals


def fetch_cheapshark_deals(cs_cfg: dict[str, Any], config: dict[str, Any]) -> list[Deal]:
    deals: list[Deal] = []
    ua = config.get("user_agent", DEFAULT_USER_AGENT)
    min_rating = float(cs_cfg.get("min_deal_rating", 8.5))
    min_savings = float(cs_cfg.get("min_savings_percent", 70))
    max_price = int(cs_cfg.get("max_price", 30))
    min_steam_rating = int(cs_cfg.get("min_steam_rating", 80))
    page_size = int(cs_cfg.get("limit", 25))
    wishlist_kw = config.get("wishlist_keywords", [])

    params = urllib.parse.urlencode(
        {
            "onSale": 1,
            "sortBy": "DealRating",
            "pageSize": page_size,
            "upperPrice": max_price,
            "steamRating": min_steam_rating,
            "AAA": 1 if cs_cfg.get("aaa_only", True) else 0,
        }
    )
    url = f"https://www.cheapshark.com/api/1.0/deals?{params}"

    try:
        raw = http_get(url, user_agent=ua)
        items = json.loads(raw.decode("utf-8"))
        for item in items:
            deal_id = item.get("dealID", "")
            title = clean_text(item.get("title", ""))
            rating = float(item.get("dealRating", 0) or 0)
            savings = float(item.get("savings", 0) or 0)
            sale_price = item.get("salePrice", "")
            normal_price = item.get("normalPrice", "")
            steam_pct = item.get("steamRatingPercent", "")
            if not deal_id or not title:
                continue

            wish_hit = ""
            for w in wishlist_kw:
                if w.strip() and w.strip().lower() in title.lower():
                    wish_hit = w.strip()
                    break

            if not wish_hit and (rating < min_rating or savings < min_savings):
                continue

            try:
                p_num = float(sale_price)
            except ValueError:
                p_num = None

            deals.append(
                Deal(
                    deal_id=f"cheapshark:{deal_id}",
                    title=f"{title} ({int(round(savings))}% off)",
                    url=f"https://www.cheapshark.com/redirect?dealID={deal_id}",
                    source="CheapShark",
                    retailer="PC Digital Store",
                    price=f"${sale_price} (was ${normal_price})",
                    price_num=p_num,
                    discount_pct=savings,
                    score_label=f"Deal Rating {rating:.1f}/10 | Steam {steam_pct}%",
                    category="wishlist" if wish_hit else "games",
                    is_wishlist=bool(wish_hit),
                    wishlist_match=wish_hit,
                )
            )
    except Exception as exc:
        log.warning("Failed to fetch CheapShark deals: %s", exc)

    return deals


def build_discord_payload(deal: Deal, ping_role_id: str = "") -> dict[str, Any]:
    color = CATEGORY_COLORS.get(deal.category, CATEGORY_COLORS["default"])
    if deal.is_price_target:
        prefix = "TARGET PRICE HIT: "
    elif deal.is_wishlist:
        prefix = "WISHLIST MATCH: "
    else:
        prefix = ""

    fields = []
    if deal.price:
        fields.append({"name": "Price", "value": deal.price, "inline": True})
    if deal.retailer:
        fields.append({"name": "Retailer", "value": deal.retailer, "inline": True})
    fields.append({"name": "Source", "value": deal.source, "inline": True})
    if deal.score_label:
        fields.append({"name": "Signal", "value": deal.score_label, "inline": True})
    if deal.target_name:
        fields.append({"name": "Price Target", "value": f"`{deal.target_name}`", "inline": True})
    elif deal.wishlist_match:
        fields.append({"name": "Watch Term", "value": f"`{deal.wishlist_match}`", "inline": True})

    embed: dict[str, Any] = {
        "title": f"{prefix}{deal.title}"[:256],
        "url": deal.url,
        "color": color,
        "fields": fields,
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "footer": {"text": "Gaming Deals Notifier v2"},
    }
    if deal.summary:
        embed["description"] = deal.summary[:350]

    payload: dict[str, Any] = {
        "username": "Gaming Deal Sniper",
        "embeds": [embed],
    }

    if (deal.is_price_target or deal.is_wishlist) and ping_role_id:
        if ping_role_id.lower() in ("@everyone", "@here") or ping_role_id.startswith("<@"):
            mention = ping_role_id
        else:
            mention = f"<@&{ping_role_id}>"
        label = f"Price target hit ({deal.target_name})!" if deal.is_price_target else "Priority wishlist deal!"
        payload["content"] = f"{mention} {label}"

    return payload


def send_discord_webhook(webhook_url: str, payload: dict[str, Any], user_agent: str) -> bool:
    if not webhook_url or "PASTE_YOUR_DISCORD_WEBHOOK_URL_HERE" in webhook_url:
        log.error("Discord webhook URL is not configured in config.json.")
        return False

    data = json.dumps(payload).encode("utf-8")
    for attempt in range(3):
        req = urllib.request.Request(
            webhook_url,
            data=data,
            headers={
                "Content-Type": "application/json",
                "User-Agent": user_agent,
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                if 200 <= resp.status < 300:
                    return True
        except urllib.error.HTTPError as err:
            if err.code == 429:
                retry_after = 2.0
                try:
                    body = json.loads(err.read().decode("utf-8"))
                    retry_after = float(body.get("retry_after", 2.0))
                except Exception:
                    pass
                log.warning("Discord rate limited; sleeping %.1fs...", retry_after)
                time.sleep(retry_after + 0.5)
                continue
            log.error("Discord webhook HTTP %s: %s", err.code, err.read().decode("utf-8", errors="ignore"))
            return False
        except Exception as exc:
            log.error("Discord webhook error (attempt %d): %s", attempt + 1, exc)
            time.sleep(2)
    return False


def collect_all_deals(config: dict[str, Any]) -> list[Deal]:
    sources = config.get("sources", {})
    collected: list[Deal] = []

    # 1. Best Buy Open-Box API (if API key configured)
    bb_cfg = sources.get("bestbuy_open_box", {})
    if bb_cfg.get("enabled", True):
        collected.extend(fetch_bestbuy_open_box(bb_cfg, config))

    # 2. Reddit Gaming Hardware, Laptop, and Console Deal Feeds
    for key, sub, def_min, def_lim in [
        ("buildapcsales", "buildapcsales", 50, 25),
        ("laptopdeals", "LaptopDeals", 30, 20),
        ("consoledeals", "ConsoleDeals", 25, 20),
    ]:
        scfg = sources.get(key, {})
        if scfg.get("enabled", True):
            collected.extend(
                fetch_reddit_deals(
                    subreddit=sub,
                    min_upvotes=int(scfg.get("min_upvotes", def_min)),
                    limit=int(scfg.get("limit", def_lim)),
                    config=config,
                    require_include=bool(scfg.get("require_include_keywords", False)),
                )
            )

    # 3. Multi-Retailer RSS Feeds (Slickdeals Frontpage/Popular/Open-Box + CamelCamelCamel Amazon Drops)
    for feed in sources.get("rss_feeds", []):
        if not feed.get("enabled", True):
            continue
        url = feed.get("url", "").strip()
        if not url:
            continue
        collected.extend(
            fetch_generic_rss(
                feed_url=url,
                source_name=feed.get("name", "RSS Feed"),
                config=config,
                default_retailer=feed.get("default_retailer", ""),
                score_label=feed.get("score_label", "Curated Deal"),
            )
        )

    # 4. Optional CheapShark PC Game Deals
    cs = sources.get("cheapshark_games", {})
    if cs.get("enabled", False):
        collected.extend(fetch_cheapshark_deals(cs, config))

    return collected


def run_cycle(
    config: dict[str, Any],
    conn: sqlite3.Connection,
    dry_run: bool = False,
    seed_only: bool = False,
) -> int:
    deals = collect_all_deals(config)
    unique_deals: list[Deal] = []
    seen_ids_in_run: set[str] = set()
    seen_titles_in_run: set[str] = set()
    for d in deals:
        tkey = normalize_title_key(d.title)
        if d.deal_id in seen_ids_in_run or (tkey and tkey in seen_titles_in_run):
            continue
        seen_ids_in_run.add(d.deal_id)
        if tkey:
            seen_titles_in_run.add(tkey)
        unique_deals.append(d)
    new_deals = [d for d in unique_deals if should_notify_deal(conn, d)]

    if seed_only:
        for d in new_deals:
            mark_seen(conn, d)
        log.info("Seeded %d existing deals into seen_deals.db without posting.", len(new_deals))
        return 0

    webhook_url = os.environ.get("DISCORD_WEBHOOK_URL", "").strip() or config.get("discord_webhook_url", "")
    ping_role_id = config.get("ping_role_id", "")
    ua = config.get("user_agent", DEFAULT_USER_AGENT)
    max_per_run = int(config.get("max_notifications_per_run", 10))

    # Prioritize Price-Target Hits first, then Wishlist matches, then Open-Box
    new_deals.sort(
        key=lambda d: (not d.is_price_target, not d.is_wishlist, d.category != "open_box", d.source)
    )
    sent_count = 0

    for deal in new_deals[:max_per_run]:
        if dry_run:
            tag = "[TARGET] " if deal.is_price_target else ("[WISHLIST] " if deal.is_wishlist else "")
            log.info(
                "[DRY RUN] %s%s | %s | %s (%s) | %s",
                tag,
                deal.title,
                deal.price,
                deal.retailer,
                deal.source,
                deal.url,
            )
            sent_count += 1
            continue

        payload = build_discord_payload(deal, ping_role_id=ping_role_id)
        if send_discord_webhook(webhook_url, payload, user_agent=ua):
            mark_seen(conn, deal)
            sent_count += 1
            log.info("Posted deal: %s [%s]", deal.title, deal.retailer)
            time.sleep(1.0)

    if not dry_run and config.get("skip_overflow", False):
        for deal in new_deals[max_per_run:]:
            mark_seen(conn, deal)

    if sent_count == 0:
        log.info("No new qualifying deals found.")
    return sent_count


def send_test_message(config: dict[str, Any]) -> bool:
    test_deal = Deal(
        deal_id="test",
        title="Test Alert: Multi-Retailer Gaming Deal Sniper Connected!",
        url="https://www.reddit.com/r/buildapcsales/",
        source="System Check",
        retailer="All Retailers",
        price="$0.00",
        score_label="Webhook Active",
        summary="Monitoring Best Buy Open-Box, Amazon price drops, Newegg, Walmart, Target, Micro Center, B&H, GameStop, and more.",
        category="price_target",
        is_price_target=False,
    )
    payload = build_discord_payload(test_deal)
    ok = send_discord_webhook(
        os.environ.get("DISCORD_WEBHOOK_URL", "").strip() or config.get("discord_webhook_url", ""),
        payload,
        user_agent=config.get("user_agent", DEFAULT_USER_AGENT),
    )
    if ok:
        log.info("Test alert sent successfully! Check your Discord channel.")
    return ok


def main() -> int:
    parser = argparse.ArgumentParser(description="Multi-Retailer Gaming & Electronics Discord Deal Notifier")
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG_PATH, help="Path to config.json")
    parser.add_argument("--db", type=Path, default=DEFAULT_DB_PATH, help="Path to SQLite state DB")
    parser.add_argument("--once", action="store_true", help="Run one check cycle and exit (for Task Scheduler)")
    parser.add_argument("--dry-run", action="store_true", help="Print matching deals without sending to Discord")
    parser.add_argument("--seed", action="store_true", help="Mark current deals as seen without sending alerts")
    parser.add_argument("--test", action="store_true", help="Send a test alert to verify the Discord webhook")
    args = parser.parse_args()

    try:
        config = load_config(args.config)
    except Exception as exc:
        log.error("Could not load config: %s", exc)
        return 1

    if args.test:
        return 0 if send_test_message(config) else 1

    conn = init_db(args.db)
    try:
        if args.once or args.dry_run or args.seed:
            run_cycle(config, conn, dry_run=args.dry_run, seed_only=args.seed)
            return 0

        interval_min = max(2, int(config.get("check_interval_minutes", 10)))
        log.info("Starting continuous watch loop (every %d minutes). Press Ctrl+C to stop.", interval_min)
        while True:
            run_cycle(config, conn, dry_run=False, seed_only=False)
            time.sleep(interval_min * 60)
    except KeyboardInterrupt:
        log.info("Stopped by user.")
        return 0
    finally:
        conn.close()


if __name__ == "__main__":
    sys.exit(main())
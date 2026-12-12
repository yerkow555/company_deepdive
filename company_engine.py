from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
import gc
from html.parser import HTMLParser
import json
import logging
import math
import os
from pathlib import Path
import re
import sqlite3
import threading
import time
import warnings

import numpy as np
import pandas as pd
import requests
import yfinance as yf

try:
    from curl_cffi import requests as cffi_requests
except ImportError:
    cffi_requests = None

warnings.filterwarnings("ignore")

logger = logging.getLogger("company_engine")
if not logger.handlers:
    _log_handler = logging.StreamHandler()
    _log_handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(name)s: %(message)s"))
    logger.addHandler(_log_handler)
    logger.setLevel(logging.INFO)

DB_PATH = Path(os.getenv("CACHE_DB_PATH", str(Path(__file__).resolve().parent / "cache.db")))

_HEAVY_SEM = threading.Semaphore(3)
FULL_RESULT_TTL_SEC = 300
PARTIAL_DEEP_TTL_SEC = 900
PARTIAL_FULL_TTL_SEC = 60
NEGATIVE_CACHE_TTL_SEC = 1800
CACHE_CLEANUP_INTERVAL_SEC = 86400
CACHE_MAX_AGE_SEC = 35 * 86400

_LAST_CLEANUP_TS = 0.0
_CLEANUP_LOCK = threading.Lock()
_THREAD_LOCAL = threading.local()

_YF_LOCK = threading.Lock()
_YF_SESS = None
_YF_CRUMB = None
_YF_CRUMB_TS = 0.0
_YF_RATE_LIMIT_UNTIL = 0.0

_BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

EXCHANGE_CURRENCY = {
    ".L": "GBP", ".IL": "USD", ".DE": "EUR", ".PA": "EUR", ".AS": "EUR",
    ".MI": "EUR", ".MC": "EUR", ".SW": "CHF", ".HK": "HKD", ".T": "JPY",
    ".TO": "CAD", ".AX": "AUD", ".KS": "KRW", ".TW": "TWD",
}

CURRENCY_SIGN = {
    "USD": "$", "EUR": "€", "GBP": "£", "CHF": "CHF ", "KZT": "₸",
    "HKD": "HK$", "CAD": "C$", "AUD": "A$", "JPY": "¥",
    "CNY": "¥", "RMB": "¥", "TWD": "NT$", "KRW": "₩", "DKK": "DKK ",
}

SECTOR_PE_BENCHMARK = {
    "Technology": 28.0, "Semiconductors": 30.0, "Software": 32.0,
    "Communication Services": 22.0, "Media": 20.0, "Telecommunication": 15.0,
    "Consumer Cyclical": 22.0, "Retail": 22.0, "Automobiles": 18.0,
    "Consumer Defensive": 21.0, "Consumer Products": 21.0, "Food Products": 20.0,
    "Beverages": 22.0, "Healthcare": 22.0, "Health Care": 22.0,
    "Pharmaceuticals": 19.0, "Biotechnology": 25.0, "Financial Services": 14.0,
    "Banking": 12.0, "Insurance": 13.0, "Energy": 12.0, "Oil & Gas": 12.0,
    "Industrials": 20.0, "Aerospace & Defense": 22.0, "Utilities": 18.0,
    "Basic Materials": 16.0, "Metals & Mining": 14.0, "Real Estate": 24.0,
    "Other": 18.0,
}

CURATED_PEERS = {
    "NVDA": ["AMD", "AVGO", "TSM"], "AAPL": ["MSFT", "GOOGL", "AMZN"],
    "MSFT": ["AAPL", "GOOGL", "AMZN"], "AMZN": ["MSFT", "GOOGL", "WMT"],
    "GOOGL": ["MSFT", "META", "AMZN"], "GOOG": ["MSFT", "META", "AMZN"],
    "META": ["GOOGL", "NFLX", "AMZN"], "TSLA": ["GM", "F", "RIVN"],
    "AVGO": ["NVDA", "AMD", "MRVL"], "AMD": ["NVDA", "AVGO", "INTC"],
    "MRVL": ["AVGO", "NVDA", "AMD"], "INTC": ["AMD", "NVDA", "TSM"],
    "TSM": ["NVDA", "AVGO", "INTC"], "QCOM": ["AVGO", "NVDA", "AMD"],
    "PLTR": ["SNOW", "CRWD", "NOW"], "NFLX": ["DIS", "META", "GOOGL"],
    "UBER": ["LYFT", "DASH", "ABNB"], "ORCL": ["MSFT", "SAP", "CRM"],
    "JPM": ["BAC", "WFC", "GS"], "BAC": ["JPM", "WFC", "C"],
    "V": ["MA", "AXP", "PYPL"], "MA": ["V", "AXP", "PYPL"],
    "KO": ["PEP", "MNST", "MDLZ"], "PEP": ["KO", "MDLZ", "MNST"],
    "LLY": ["NVO", "JNJ", "ABBV"], "NVO": ["LLY", "JNJ", "PFE"],
    "WMT": ["COST", "AMZN", "TGT"], "COST": ["WMT", "TGT", "AMZN"],
    "BABA": ["PDD", "JD", "AMZN"], "PDD": ["BABA", "JD", "AMZN"],
    "KSPI": ["MELI", "NU", "PYPL"], "XOM": ["CVX", "COP", "SLB"],
    "CVX": ["XOM", "COP", "SLB"],
}

# (mapped_ticker, display_name, sector, financial_currency_hint)
KASE_DUAL_MAP = {
    "HSBK": ("HSBK.IL", "Halyk Bank (GDR / KASE)", "Banking", "KZT"),
    "KZAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy", "KZT"),
    "KAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy", "KZT"),
    "AIRA": ("AIRA.IL", "Air Astana (GDR / AIX)", "Industrials", "USD"),
    "KSPI": ("KSPI", "Kaspi.kz (NASDAQ / KASE)", "Financial Services", "KZT"),
}

COMPANY_PROFILES = {}

KASE_LOCAL_DB = {
    "KMGZ": {
        "name": "КазМунайГаз (KASE)", "sector": "Energy", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 8.2, "pb": 0.85, "roe": 11.4, "net_margin": 12.8, "gross_margin": 29.5,
        "rev_growth": 7.5, "debt_to_equity": 0.42, "div_yield": 3.8, "beta": 0.85,
        "website": "https://www.kmg.kz",
        "business": "Национальная вертикально интегрированная нефтегазовая компания РК: добыча (включая доли в ТШО, Кашагане, Карачаганаке), транспортировка и переработка.",
        "moat": "Эксклюзивный доступ к крупнейшим нефтегазовым проектам страны и контроль ключевых НПЗ и магистральной инфраструктуры.",
        "risks": "Зависимость от мировых цен на нефть Brent, стабильности экспортного маршрута КТК и социальных обязательств на внутреннем рынке ГСМ.",
    },
    "CCBN": {
        "name": "Банк ЦентрКредит (KASE)", "sector": "Banking", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 4.1, "pb": 1.15, "roe": 31.0, "net_margin": 28.5, "gross_margin": None,
        "rev_growth": 24.0, "debt_to_equity": None, "div_yield": 0.0, "beta": 1.10,
        "website": "https://www.bcc.kz",
        "business": "Один из крупнейших универсальных частных банков Казахстана с сильным фокусом на МСБ, ипотеку, автокредитование и розничные сервисы.",
        "moat": "Высокая операционная эффективность, сильные позиции в сегменте МСБ и быстрый рост доли рынка за последние годы.",
        "risks": "Отсутствие регулярных дивидендов на простые акции в пользу капитализации прибыли и чувствительность к циклу базовой ставки НБ РК.",
    },
    "KCEL": {
        "name": "Kcell (KASE)", "sector": "Telecommunication", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 14.5, "pb": 3.2, "roe": 21.5, "net_margin": 14.2, "gross_margin": 42.0,
        "rev_growth": 8.8, "debt_to_equity": 0.95, "div_yield": 0.0, "beta": 0.90,
        "website": "https://www.kcell.kz",
        "business": "Один из ведущих мобильных операторов Казахстана (бренды Kcell и activ), предоставляющий голосовую связь и мобильный интернет.",
        "moat": "Олигопольный рынок мобильной связи с высокими барьерами входа и крупной абонентской базой.",
        "risks": "Высокие капитальные затраты на развёртывание сети 5G (давление на долг и отсутствие дивидендов) и регулирование тарифов.",
    },
    "KZTK": {
        "name": "Казахтелеком (KASE)", "sector": "Telecommunication", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 6.8, "pb": 0.95, "roe": 15.2, "net_margin": 16.5, "gross_margin": 45.0,
        "rev_growth": 6.4, "debt_to_equity": 0.58, "div_yield": 7.5, "beta": 0.80,
        "website": "https://telecom.kz",
        "business": "Крупнейший телеком-оператор РК: фиксированный широкополосный интернет, корпоративные каналы связи, дата-центры и мобильные активы.",
        "moat": "Монопольная магистральная волоконно-оптическая инфраструктура по всей территории Казахстана.",
        "risks": "Необходимость модернизации сетей, реструктуризация мобильного сегмента и зависимость дивидендной политики от решений мажоритария.",
    },
    "KEGC": {
        "name": "KEGOC (KASE)", "sector": "Utilities", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 8.9, "pb": 0.72, "roe": 8.5, "net_margin": 18.0, "gross_margin": 31.0,
        "rev_growth": 11.2, "debt_to_equity": 0.35, "div_yield": 9.2, "beta": 0.65,
        "website": "https://www.kegoc.kz",
        "business": "Системный оператор единой электроэнергетической системы Казахстана, отвечающий за передачу электроэнергии по высоковольтным сетям.",
        "moat": "Естественная государственная монополия на магистральные электросети с предсказуемой тарифной выручкой и регулярными дивидендами.",
        "risks": "Государственное регулирование тарифов и масштабные инвестпрограммы по обновлению и расширению энергосетей.",
    },
    "KZTO": {
        "name": "КазТрансОйл (KASE)", "sector": "Energy", "currency": "KZT",
        "as_of": "Ориентиры KASE (FY2025)",
        "pe": 7.4, "pb": 0.48, "roe": 6.4, "net_margin": 12.0, "gross_margin": 22.0,
        "rev_growth": 5.5, "debt_to_equity": 0.12, "div_yield": 8.4, "beta": 0.75,
        "website": "https://kaztransoil.kz",
        "business": "Национальный оператор магистральных нефтепроводов Казахстана, обеспечивающий транспортировку нефти на внутренние НПЗ и экспортные направления.",
        "moat": "Естественная монополия на внутреннюю трубопроводную сеть и практически нулевая долговая нагрузка.",
        "risks": "Регулируемые внутренние тарифы, рост операционных издержек и постепенное истощение зрелых месторождений на отдельных ветках.",
    },
}


# ---------------- SQLite кэш ----------------

def _get_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.execute("PRAGMA journal_mode=WAL;")
    return conn


def init_db() -> None:
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    with _get_conn() as conn:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS kv_cache (
                cache_key TEXT PRIMARY KEY,
                updated_ts REAL NOT NULL,
                payload TEXT NOT NULL
            )
            """
        )


init_db()


def _maybe_cleanup_cache() -> None:
    global _LAST_CLEANUP_TS
    now = time.time()
    if now - _LAST_CLEANUP_TS < CACHE_CLEANUP_INTERVAL_SEC:
        return
    with _CLEANUP_LOCK:
        if now - _LAST_CLEANUP_TS < CACHE_CLEANUP_INTERVAL_SEC:
            return
        _LAST_CLEANUP_TS = now
        try:
            cutoff = now - CACHE_MAX_AGE_SEC
            with _get_conn() as conn:
                conn.execute("DELETE FROM kv_cache WHERE updated_ts < ?", (cutoff,))
        except Exception as e:
            logger.warning("[cache] cleanup error: %s", e)


def _cache_get(
    key: str,
    ttl_sec: int,
    partial_ttl_sec: int | None = None,
    negative_ttl_sec: int | None = None,
):
    with _get_conn() as conn:
        row = conn.execute(
            "SELECT updated_ts, payload FROM kv_cache WHERE cache_key = ?",
            (key,),
        ).fetchone()
    if not row:
        return None
    ts, payload = row
    age = time.time() - ts
    if age > ttl_sec:
        return None
    data = json.loads(payload)
    if isinstance(data, dict):
        if data.get("_empty"):
            if negative_ttl_sec is not None and age > negative_ttl_sec:
                return None
            return {}
        if partial_ttl_sec is not None and data.get("_partial") and age > partial_ttl_sec:
            return None
    return data


def _cache_age(key: str) -> float:
    with _get_conn() as conn:
        row = conn.execute(
            "SELECT updated_ts FROM kv_cache WHERE cache_key = ?",
            (key,),
        ).fetchone()
    return (time.time() - float(row[0])) if row else float("inf")


def _cache_set(key: str, data) -> None:
    with _get_conn() as conn:
        conn.execute(
            """
            INSERT INTO kv_cache (cache_key, updated_ts, payload)
            VALUES (?, ?, ?)
            ON CONFLICT(cache_key) DO UPDATE SET
                updated_ts = excluded.updated_ts,
                payload = excluded.payload
            """,
            (key, time.time(), json.dumps(data, ensure_ascii=False)),
        )


def _get_http_session() -> requests.Session:
    sess = getattr(_THREAD_LOCAL, "http_session", None)
    if sess is None:
        sess = requests.Session()
        sess.headers.update(_BROWSER_HEADERS)
        _THREAD_LOCAL.http_session = sess
    return sess


# ---------------- HTML-парсер таблиц ----------------

class _TableExtractor(HTMLParser):
    """Извлекает HTML-таблицы, корректно игнорируя теги внутри атрибутов data-boxover."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.tables: list[dict] = []
        self._stack: list[dict] = []
        self._cur_cell: list[str] | None = None

    def _flush_cell(self):
        if self._cur_cell is not None:
            if self._stack and self._stack[-1]["rows"]:
                text = re.sub(r"\s+", " ", "".join(self._cur_cell)).strip()
                self._stack[-1]["rows"][-1].append(text)
            self._cur_cell = None

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        if t == "table":
            self._flush_cell()
            attr_d = dict(attrs)
            self._stack.append({"class": attr_d.get("class") or "", "rows": []})
        elif t == "tr" and self._stack:
            self._flush_cell()
            self._stack[-1]["rows"].append([])
        elif t in ("td", "th") and self._stack:
            self._flush_cell()
            if not self._stack[-1]["rows"]:
                self._stack[-1]["rows"].append([])
            self._cur_cell = []

    def handle_data(self, data):
        if self._cur_cell is not None:
            self._cur_cell.append(data)

    def handle_endtag(self, tag):
        t = tag.lower()
        if t in ("td", "th", "tr"):
            self._flush_cell()
        elif t == "table" and self._stack:
            self._flush_cell()
            tbl = self._stack.pop()
            rows = [r for r in tbl["rows"] if any(c for c in r)]
            if rows:
                tbl["rows"] = rows
                self.tables.append(tbl)


def _extract_html_tables(html_text: str) -> list[dict]:
    parser = _TableExtractor()
    parser.feed(html_text)
    parser.close()
    return parser.tables


# ---------------- Вспомогательные функции ----------------

def _first_not_none(*vals):
    for v in vals:
        if v is not None:
            return v
    return None


def _safe_num(val, digits=1):
    if val is None or (isinstance(val, float) and (np.isnan(val) or np.isinf(val))):
        return None
    try:
        v = float(val)
        return None if (math.isnan(v) or math.isinf(v)) else round(v, digits)
    except Exception:
        return None


def _is_foreign_ticker(symbol: str) -> bool:
    """Отличает иностранные биржевые суффиксы (.AS, .DE, .L, .IL, .T) от US-классов акций (BRK.B, BF.B)."""
    if "." not in symbol:
        return False
    suffix = "." + symbol.rsplit(".", 1)[1].upper()
    if suffix in EXCHANGE_CURRENCY:
        return True
    return len(suffix) >= 3


def _provider_symbols(symbol: str, is_foreign: bool) -> tuple[str, str, str, str]:
    """Возвращает (yf_sym, fh_sym, fv_sym, sa_sym) с учётом BRK.B / BRK-B."""
    s = symbol.upper()
    if is_foreign:
        return s, s, s.replace(".", "-"), s.lower()
    yf_sym = s.replace(".", "-")
    fh_sym = s.replace("-", ".")
    fv_sym = yf_sym
    sa_sym = fh_sym.lower()
    return yf_sym, fh_sym, fv_sym, sa_sym


def _clean_text(text: str | None) -> str | None:
    if not text:
        return text
    s = str(text).replace(" — ", ": ").replace(" – ", ": ")
    return s.replace("—", "-").replace("–", "-").strip()


def _parse_float_str(s: str | None) -> float | None:
    if not s:
        return None
    cleaned = re.sub(r"[^0-9.\-]", "", str(s).replace(",", ""))
    if not cleaned or cleaned in ("-", ".", "-."):
        return None
    try:
        v = float(cleaned)
        return None if (math.isnan(v) or math.isinf(v)) else v
    except Exception:
        return None


def _parse_abbrev_millions(s: str | None) -> float | None:
    if not s:
        return None
    txt = str(s).strip().upper().replace(",", "").replace("$", "").strip()
    m = re.match(r"^(-?[\d.]+)\s*([TBMK])?$", txt)
    if not m:
        return None
    num, unit = float(m.group(1)), (m.group(2) or "")
    if unit == "T":
        return round(num * 1e6, 2)
    if unit == "B":
        return round(num * 1000.0, 2)
    if unit == "M":
        return round(num, 2)
    if unit == "K":
        return round(num / 1000.0, 3)
    return round(num / 1e6, 2) if abs(num) > 1e5 else round(num, 2)


def _parse_abbrev_billions(s: str | None) -> float | None:
    if not s:
        return None
    txt = str(s).strip().upper().replace(",", "").replace("$", "").replace("€", "").replace("£", "").strip()
    m = re.match(r"^(-?[\d.]+)\s*([TBMK])?$", txt)
    if not m:
        return None
    num, unit = float(m.group(1)), (m.group(2) or "")
    if unit == "T":
        return round(num * 1000.0, 2)
    if unit == "B":
        return round(num, 2)
    if unit == "M":
        return round(num / 1000.0, 3)
    if unit == "K":
        return round(num / 1e6, 4)
    return round(num / 1e9, 2) if abs(num) > 1e6 else round(num, 2)


def _fmt_split_ratio(val: float) -> str:
    if not val or val <= 0:
        return str(val)
    if val >= 1:
        r = round(val, 2)
        return f"{int(r) if r.is_integer() else r}:1"
    inv = round(1.0 / val, 2)
    return f"1:{int(inv) if inv.is_integer() else inv}"


def _http_get_chrome(url: str, timeout: int = 7):
    if cffi_requests is not None:
        try:
            return cffi_requests.get(
                url,
                impersonate="chrome",
                headers={"Accept-Language": "en-US,en;q=0.9"},
                timeout=timeout,
            )
        except Exception as e:
            logger.warning("[http_chrome] curl_cffi error for %s: %s", url, e)
    return _get_http_session().get(url, timeout=timeout)


def _get_fx_rate(from_curr: str | None, to_curr: str | None) -> float | None:
    """Возвращает курс 1 from_curr -> to_curr с кэшем 6 часов и резервным API."""
    if not from_curr or not to_curr:
        return None
    fc = "CNY" if from_curr.upper() == "RMB" else from_curr.upper()
    tc = "CNY" if to_curr.upper() == "RMB" else to_curr.upper()
    if fc == tc:
        return 1.0

    cache_key = f"fx_v2:{fc}:{tc}"
    cached = _cache_get(cache_key, ttl_sec=21600)
    if cached is not None:
        try:
            r = float(cached)
            return r if r > 0 else None
        except Exception:
            pass

    rate = None
    # 1. Резервный/быстрый JSON-источник (1 запрос, стабильно поддерживает KZT, TWD, CNY, DKK и т.д.)
    try:
        resp = _get_http_session().get(f"https://open.er-api.com/v6/latest/{fc}", timeout=4)
        if resp.ok:
            rates = resp.json().get("rates") or {}
            v = rates.get(tc)
            if v and float(v) > 0:
                rate = float(v)
    except Exception:
        pass

    # 2. Fallback через yfinance (прямой и обратный тикер, т.к. USDKZT=X есть, а KZTUSD=X часто нет)
    if rate is None:
        for pair, invert in ((f"{fc}{tc}=X", False), (f"{tc}{fc}=X", True)):
            try:
                h = yf.Ticker(pair).history(period="5d")
                if h is not None and not h.empty:
                    v = float(h["Close"].dropna().iloc[-1])
                    if v > 0:
                        rate = (1.0 / v) if invert else v
                        break
            except Exception:
                pass

    if rate and rate > 0:
        _cache_set(cache_key, rate)
        return rate
    logger.warning("[fx] could not fetch rate %s -> %s", fc, tc)
    return None


def _is_yahoo_rate_limited() -> bool:
    return time.time() < _YF_RATE_LIMIT_UNTIL


def _get_yf_session_and_crumb(force_refresh: bool = False):
    global _YF_SESS, _YF_CRUMB, _YF_CRUMB_TS, _YF_RATE_LIMIT_UNTIL
    with _YF_LOCK:
        if time.time() < _YF_RATE_LIMIT_UNTIL:
            return None, None
        if not force_refresh and _YF_SESS is not None and _YF_CRUMB and (time.time() - _YF_CRUMB_TS) < 1800:
            return _YF_SESS, _YF_CRUMB

        try:
            sess = cffi_requests.Session(impersonate="chrome") if cffi_requests is not None else requests.Session()
            if cffi_requests is None:
                sess.headers.update(_BROWSER_HEADERS)
            try:
                sess.get("https://fc.yahoo.com", timeout=5)
            except Exception:
                pass

            crumb, got_429 = None, False
            for host in ("query1.finance.yahoo.com", "query2.finance.yahoo.com"):
                try:
                    r = sess.get(f"https://{host}/v1/test/getcrumb", timeout=5)
                    if r.status_code == 429:
                        got_429 = True
                        break
                    txt = (r.text or "").strip()
                    if r.status_code == 200 and txt and "<" not in txt and "{" not in txt and len(txt) < 64:
                        crumb = txt
                        break
                except Exception:
                    pass

            if crumb:
                _YF_SESS, _YF_CRUMB, _YF_CRUMB_TS = sess, crumb, time.time()
                return _YF_SESS, _YF_CRUMB

            cooldown = 600 if got_429 else 180
            _YF_RATE_LIMIT_UNTIL = time.time() + cooldown
            logger.warning("[yahoo_qs] crumb %s -> cooldown %ss", "HTTP 429" if got_429 else "unavailable", cooldown)
        except Exception as e:
            logger.warning("[yahoo_qs] session init error: %s", e)
    return None, None


def _fetch_yahoo_quote_summary(symbol: str) -> dict:
    global _YF_RATE_LIMIT_UNTIL
    if _is_yahoo_rate_limited():
        return {}
    modules = "price,financialData,defaultKeyStatistics,earningsTrend,assetProfile,summaryDetail"
    for attempt in range(2):
        sess, crumb = _get_yf_session_and_crumb(force_refresh=(attempt == 1))
        if not sess or not crumb:
            return {}
        for host in ("query2.finance.yahoo.com", "query1.finance.yahoo.com"):
            try:
                resp = sess.get(
                    f"https://{host}/v10/finance/quoteSummary/{symbol}",
                    params={"modules": modules, "crumb": crumb},
                    timeout=7,
                )
                if resp.status_code == 200:
                    res = ((resp.json().get("quoteSummary") or {}).get("result")) or []
                    return res[0] if (res and isinstance(res[0], dict)) else {}
                if resp.status_code == 429:
                    _YF_RATE_LIMIT_UNTIL = time.time() + 600
                    logger.warning("[yahoo_qs] %s HTTP 429 -> cooldown 600s", symbol)
                    return {}
                if resp.status_code in (401, 403):
                    break
            except Exception as e:
                logger.warning("[yahoo_qs] %s error on %s: %s", symbol, host, e)
    return {}


def _raw_yf(obj: dict | None, key: str):
    if not isinstance(obj, dict):
        return None
    v = obj.get(key)
    return v.get("raw") if isinstance(v, dict) else v


def _finnhub_get(endpoint: str, params: dict, ttl_sec: int) -> dict | list | None:
    api_key = os.getenv("FINNHUB_API_KEY", "").strip()
    if not api_key:
        return None

    cache_key = f"fh:{endpoint}:{json.dumps(params, sort_keys=True)}"
    cached = _cache_get(cache_key, ttl_sec, negative_ttl_sec=NEGATIVE_CACHE_TTL_SEC)
    if cached is not None:
        return cached if cached else None

    try:
        resp = _get_http_session().get(
            f"https://finnhub.io/api/v1{endpoint}",
            params={**params, "token": api_key},
            timeout=5,
        )
        if resp.ok:
            data = resp.json()
            if data:
                _cache_set(cache_key, data)
            else:
                _cache_set(cache_key, {"_empty": True})
            return data
        logger.warning("[finnhub] %s (%s) HTTP %s", endpoint, params.get("symbol", ""), resp.status_code)
    except Exception as e:
        logger.warning("[finnhub] %s error: %s", endpoint, e)
    return None


def _fetch_finviz_snapshot(fv_sym: str) -> dict:
    """Объединяет все блоки snapshot-table2 Finviz (шорты, доли, Target Price, Forward P/E, PEG)."""
    cache_key = f"fv_snap_v5:{fv_sym}"
    cached = _cache_get(cache_key, ttl_sec=43200, negative_ttl_sec=NEGATIVE_CACHE_TTL_SEC)
    if cached is not None:
        return cached

    out = {}
    try:
        resp = _http_get_chrome(f"https://finviz.com/quote.ashx?t={fv_sym}", timeout=6)
        status_code = getattr(resp, "status_code", None)
        body = getattr(resp, "text", "") or ""
        if status_code != 200 or not body:
            logger.warning("[finviz] %s failed: HTTP %s", fv_sym, status_code)
            _cache_set(cache_key, {"_empty": True})
            return out

        tables = _extract_html_tables(body)
        matched_tables = [t for t in tables if "snapshot-table2" in t["class"].lower()]
        if not matched_tables:
            for tbl in tables:
                flat = " ".join(c for r in tbl["rows"] for c in r)
                if "Target Price" in flat or "Short Float" in flat or "Forward P/E" in flat:
                    matched_tables.append(tbl)

        if not matched_tables:
            logger.warning("[finviz] %s snapshot-table2 not found (tables=%s, len=%s)", fv_sym, len(tables), len(body))
            _cache_set(cache_key, {"_empty": True})
            return out

        kv = {}
        kv_all: dict[str, list[str]] = {}
        for tbl in matched_tables:
            for row in tbl["rows"]:
                for i in range(0, len(row) - 1, 2):
                    k, v = row[i].strip(), row[i + 1].strip()
                    if k:
                        if k not in kv:
                            kv[k] = v
                        kv_all.setdefault(k, []).append(v)

        def _num(key, digits=1):
            raw = kv.get(key)
            if not raw or raw == "-":
                return None
            val = _parse_float_str(raw)
            return round(val, digits) if val is not None else None

        for src_k, dst_k, d, pos_only in (
            ("Forward P/E", "forward_pe", 1, True),
            ("P/E", "pe", 1, True),
            ("PEG", "peg", 2, True),
            ("P/FCF", "p_fcf", 1, True),
            ("Target Price", "target_price", 2, True),
            ("Beta", "beta", 2, False),
            ("EPS (ttm)", "eps_ttm", 2, False),
            ("EPS this Y", "eps_this_y_growth", 1, False),
        ):
            v = _num(src_k, d)
            if v is not None and (not pos_only or v > 0):
                out[dst_k] = v

        emp_raw = kv.get("Employees")
        if emp_raw and emp_raw != "-":
            emp_v = _parse_float_str(emp_raw)
            if emp_v and emp_v > 0:
                out["employees"] = int(emp_v)

        fv_eps_next = {}
        for raw_v in kv_all.get("EPS next Y", []):
            if not raw_v or raw_v == "-":
                continue
            v_num = _parse_float_str(raw_v)
            if v_num is None:
                continue
            if "%" in raw_v:
                fv_eps_next["growth_pct"] = round(v_num, 1)
            else:
                fv_eps_next["avg"] = round(v_num, 2)
        if fv_eps_next.get("avg") is not None:
            out["eps_next_y"] = {"avg": fv_eps_next["avg"], "growth_pct": fv_eps_next.get("growth_pct")}

        div_raw = kv.get("Dividend %") or kv.get("Dividend TTM") or kv.get("Dividend Est.")
        if div_raw:
            if div_raw.strip() == "-":
                out["div_yield"] = 0.0
            else:
                m_pct = re.search(r"\(([\d.]+)%\)", div_raw)
                if m_pct:
                    out["div_yield"] = round(float(m_pct.group(1)), 2)
                elif "%" in div_raw:
                    dv = _parse_float_str(div_raw)
                    if dv is not None:
                        out["div_yield"] = round(dv, 2)

        sh = {}
        sf = _num("Short Float", 2)
        if sf is not None:
            sh["short_pct_float"] = sf
        si = _parse_abbrev_millions(kv.get("Short Interest"))
        if si is not None:
            sh["short_shares_m"] = si
        sr = _num("Short Ratio", 2)
        if sr is not None:
            sh["days_to_cover"] = sr
        io = _num("Inst Own", 1)
        if io is not None:
            sh["inst_pct"] = io
        ino = _num("Insider Own", 2)
        if ino is not None:
            sh["insider_pct"] = ino
        fl = _parse_abbrev_millions(kv.get("Shs Float"))
        if fl is not None:
            sh["float_m"] = fl
        if sh:
            out["share_stats"] = sh

        logger.info(
            "[finviz] %s parsed %s kv fields (tables=%s, tp=%s, sh=%s, emp=%s)",
            fv_sym, len(kv), len(matched_tables), out.get("target_price"), len(sh), out.get("employees"),
        )
    except Exception as e:
        logger.warning("[finviz] %s parse error: %s", fv_sym, e)

    _cache_set(cache_key, out if out else {"_empty": True})
    return out


def _fetch_stockanalysis_extra(sa_sym: str, last_fy: int | None = None) -> dict:
    """Резерв StockAnalysis (кэш 12ч, параллельная загрузка 3 страниц): /forecast/, /statistics/, /company/."""
    cache_key = f"sa_extra_v3:{sa_sym}"
    cached = _cache_get(cache_key, ttl_sec=43200, negative_ttl_sec=NEGATIVE_CACHE_TTL_SEC)
    if cached is not None:
        return cached

    out: dict = {}
    now_year = datetime.now(timezone.utc).year
    target_y0 = (last_fy + 1) if (last_fy and 2020 <= last_fy <= now_year + 1) else now_year
    target_y1 = target_y0 + 1

    def _get_page(subpath: str) -> str:
        try:
            resp = _http_get_chrome(f"https://stockanalysis.com/stocks/{sa_sym}/{subpath}/", timeout=6)
            if getattr(resp, "status_code", None) == 200:
                return getattr(resp, "text", "") or ""
        except Exception as e:
            logger.warning("[stockanalysis] %s /%s/ error: %s", sa_sym, subpath, e)
        return ""

    with ThreadPoolExecutor(max_workers=3) as pool:
        f_fc = pool.submit(_get_page, "forecast")
        f_st = pool.submit(_get_page, "statistics")
        f_co = pool.submit(_get_page, "company")
        body_fc, body_s, body_c = f_fc.result(), f_st.result(), f_co.result()

    if body_fc:
        try:
            tables = _extract_html_tables(body_fc)
            pt = {}
            for tbl in tables:
                rows = tbl["rows"]
                if len(rows) < 2:
                    continue
                hdr = [c.lower() for c in rows[0]]
                if any("low" in c for c in hdr) and any(("average" in c or "mean" in c) for c in hdr) and any("high" in c for c in hdr):
                    idx_map = {}
                    for idx, c in enumerate(hdr):
                        if "low" in c and "low" not in idx_map:
                            idx_map["low"] = idx
                        elif ("average" in c or "mean" in c) and "mean" not in idx_map:
                            idx_map["mean"] = idx
                        elif "median" in c and "median" not in idx_map:
                            idx_map["median"] = idx
                        elif "high" in c and "high" not in idx_map:
                            idx_map["high"] = idx
                    for data_row in rows[1:]:
                        cand = {}
                        for k, idx in idx_map.items():
                            if idx < len(data_row) and "%" not in data_row[idx]:
                                val = _parse_float_str(data_row[idx])
                                if val and 0.1 < val < 100000:
                                    cand[k] = round(val, 2)
                        if cand.get("mean"):
                            pt = cand
                            break
                    if pt:
                        break

                cand_rows = {}
                for r in rows:
                    if len(r) < 2 or "%" in r[1]:
                        continue
                    k_lbl = r[0].lower().strip()
                    val = _parse_float_str(r[1].strip())
                    if not (val and 0.1 < val < 100000):
                        continue
                    if k_lbl in ("low", "low target", "lowest"):
                        cand_rows["low"] = round(val, 2)
                    elif k_lbl in ("average", "mean", "average target", "price target"):
                        cand_rows["mean"] = round(val, 2)
                    elif k_lbl in ("median", "median target"):
                        cand_rows["median"] = round(val, 2)
                    elif k_lbl in ("high", "high target", "highest"):
                        cand_rows["high"] = round(val, 2)
                if cand_rows.get("mean") and (cand_rows.get("low") or cand_rows.get("high")):
                    pt = cand_rows
                    break

            if not pt:
                m_pt = re.search(
                    r'"?low"?\s*:\s*([\d.]+)\s*,\s*"?average"?\s*:\s*([\d.]+)\s*,\s*"?median"?\s*:\s*([\d.]+)\s*,\s*"?high"?\s*:\s*([\d.]+)',
                    body_fc,
                    re.IGNORECASE,
                )
                if m_pt:
                    lo, av, md, hi = [round(float(x), 2) for x in m_pt.groups()]
                    if 0.1 < lo <= av <= hi < 100000:
                        pt = {"low": lo, "mean": av, "median": md, "high": hi}

            if pt.get("mean"):
                out["price_targets"] = {
                    "low": pt.get("low"), "mean": pt.get("mean"),
                    "median": pt.get("median") or pt.get("mean"), "high": pt.get("high"),
                }

            fc: dict = {}
            for tbl in tables:
                rows = tbl["rows"]
                if len(rows) < 2:
                    continue
                hdr = rows[0]

                year_cols: dict[int, int] = {}
                for idx, cell in enumerate(hdr):
                    m_y = re.search(r"\b(20\d{2})\b", cell)
                    if m_y:
                        year_cols[int(m_y.group(1))] = idx

                if len(year_cols) >= 2:
                    row_map = {r[0].lower().strip(): r for r in rows[1:] if r}
                    rev_row = next((r for k, r in row_map.items() if (k == "revenue" or k.startswith("revenue (") or k == "sales") and "growth" not in k), None)
                    rev_g_row = next((r for k, r in row_map.items() if "revenue growth" in k), None)
                    eps_row = next((r for k, r in row_map.items() if (k == "eps" or k.startswith("eps ") or k.startswith("eps(")) and "growth" not in k and "surp" not in k), None)
                    eps_g_row = next((r for k, r in row_map.items() if "eps growth" in k), None)

                    if rev_row or eps_row:
                        sorted_years = sorted(year_cols.keys())
                        y0 = target_y0 if target_y0 in year_cols else (sorted_years[-2] if len(sorted_years) >= 2 else sorted_years[0])
                        y1 = target_y1 if target_y1 in year_cols else sorted_years[-1]
                        for y_num, r_key, e_key in ((y0, "rev_curr_y", "eps_curr_y"), (y1, "rev_next_y", "eps_next_y")):
                            c_idx = year_cols.get(y_num)
                            if c_idx is None:
                                continue
                            if rev_row and r_key not in fc and c_idx < len(rev_row):
                                rv = _parse_abbrev_billions(rev_row[c_idx])
                                rg = _parse_float_str(rev_g_row[c_idx]) if (rev_g_row and c_idx < len(rev_g_row)) else None
                                if rv and rv > 0:
                                    fc[r_key] = {"avg_b": rv, "growth_pct": round(rg, 1) if rg is not None else None}
                            if eps_row and e_key not in fc and c_idx < len(eps_row):
                                ev = _parse_float_str(eps_row[c_idx])
                                eg = _parse_float_str(eps_g_row[c_idx]) if (eps_g_row and c_idx < len(eps_g_row)) else None
                                if ev is not None:
                                    fc[e_key] = {"avg": round(ev, 2), "growth_pct": round(eg, 1) if eg is not None else None}

                hdr_l = [c.lower() for c in hdr]
                if any("revenue" in c and "growth" not in c for c in hdr_l) or any("eps" in c and "growth" not in c for c in hdr_l):
                    c_rev = next((i for i, c in enumerate(hdr_l) if "revenue" in c and "growth" not in c), None)
                    c_rev_g = next((i for i, c in enumerate(hdr_l) if "revenue" in c and "growth" in c), None)
                    c_eps = next((i for i, c in enumerate(hdr_l) if "eps" in c and "growth" not in c), None)
                    c_eps_g = next((i for i, c in enumerate(hdr_l) if "eps" in c and "growth" in c), None)
                    year_rows = {}
                    for r in rows[1:]:
                        if r:
                            m_y = re.search(r"\b(20\d{2})\b", r[0])
                            if m_y:
                                year_rows[int(m_y.group(1))] = r
                    if len(year_rows) >= 2:
                        sorted_years = sorted(year_rows.keys())
                        y0 = target_y0 if target_y0 in year_rows else sorted_years[-2]
                        y1 = target_y1 if target_y1 in year_rows else sorted_years[-1]
                        for y_num, r_key, e_key in ((y0, "rev_curr_y", "eps_curr_y"), (y1, "rev_next_y", "eps_next_y")):
                            r = year_rows.get(y_num)
                            if not r:
                                continue
                            if c_rev is not None and r_key not in fc and c_rev < len(r):
                                rv = _parse_abbrev_billions(r[c_rev])
                                rg = _parse_float_str(r[c_rev_g]) if (c_rev_g is not None and c_rev_g < len(r)) else None
                                if rv and rv > 0:
                                    fc[r_key] = {"avg_b": rv, "growth_pct": round(rg, 1) if rg is not None else None}
                            if c_eps is not None and e_key not in fc and c_eps < len(r):
                                ev = _parse_float_str(r[c_eps])
                                eg = _parse_float_str(r[c_eps_g]) if (c_eps_g is not None and c_eps_g < len(r)) else None
                                if ev is not None:
                                    fc[e_key] = {"avg": round(ev, 2), "growth_pct": round(eg, 1) if eg is not None else None}

            if "rev_curr_y" in fc and "rev_next_y" in fc and fc["rev_next_y"]["growth_pct"] is None and fc["rev_curr_y"]["avg_b"] > 0:
                fc["rev_next_y"]["growth_pct"] = round(((fc["rev_next_y"]["avg_b"] / fc["rev_curr_y"]["avg_b"]) - 1) * 100, 1)
            if "eps_curr_y" in fc and "eps_next_y" in fc and fc["eps_next_y"]["growth_pct"] is None and fc["eps_curr_y"]["avg"] > 0:
                fc["eps_next_y"]["growth_pct"] = round(((fc["eps_next_y"]["avg"] / fc["eps_curr_y"]["avg"]) - 1) * 100, 1)
            if fc:
                out["financial_forecast"] = fc
        except Exception as e:
            logger.warning("[stockanalysis] %s parse /forecast/ error: %s", sa_sym, e)

    if body_s:
        try:
            sh: dict = {}
            for tbl in _extract_html_tables(body_s):
                for r in tbl["rows"]:
                    if len(r) < 2:
                        continue
                    k, v = r[0].lower().strip().rstrip(":"), r[1].strip()
                    if not v or v in ("-", "n/a", "N/A"):
                        continue
                    if "short % of float" in k and "short_pct_float" not in sh:
                        val = _parse_float_str(v)
                        if val is not None:
                            sh["short_pct_float"] = round(val, 2)
                    elif k == "short interest" and "short_shares_m" not in sh:
                        val = _parse_abbrev_millions(v)
                        if val is not None:
                            sh["short_shares_m"] = val
                    elif ("short ratio" in k or "days to cover" in k) and "days_to_cover" not in sh:
                        val = _parse_float_str(v)
                        if val is not None:
                            sh["days_to_cover"] = round(val, 2)
                    elif "owned by institutions" in k and "inst_pct" not in sh:
                        val = _parse_float_str(v)
                        if val is not None:
                            sh["inst_pct"] = round(val, 1)
                    elif "owned by insiders" in k and "insider_pct" not in sh:
                        val = _parse_float_str(v)
                        if val is not None:
                            sh["insider_pct"] = round(val, 2)
                    elif k == "float" and "float_m" not in sh:
                        val = _parse_abbrev_millions(v)
                        if val is not None:
                            sh["float_m"] = val
            if sh:
                out["share_stats"] = sh
        except Exception as e:
            logger.warning("[stockanalysis] %s parse /statistics/ error: %s", sa_sym, e)

    if body_c:
        try:
            c_info: dict = {}
            execs: list[dict] = []
            for tbl in _extract_html_tables(body_c):
                rows = tbl["rows"]
                if not rows:
                    continue
                hdr_l = [c.lower() for c in rows[0]]
                if len(hdr_l) >= 2 and "name" in hdr_l[0] and ("position" in hdr_l[1] or "title" in hdr_l[1]):
                    for r in rows[1:6]:
                        if len(r) >= 2 and r[0].strip():
                            execs.append({"name": r[0].strip(), "title": r[1].strip() or "Executive"})
                    continue
                for r in rows:
                    if len(r) < 2:
                        continue
                    k, v = r[0].lower().strip().rstrip(":"), r[1].strip()
                    if not v or v in ("-", "n/a", "N/A"):
                        continue
                    if k == "country" and "country" not in c_info:
                        c_info["country"] = v
                    elif k in ("headquarters", "location", "city") and "city" not in c_info:
                        c_info["city"] = v.split(",")[0].strip()
                    elif k == "employees" and "employees" not in c_info:
                        ev = _parse_float_str(v)
                        if ev and ev > 0:
                            c_info["employees"] = int(ev)
                    elif k == "website" and "website" not in c_info:
                        c_info["website"] = v
            if "city" not in c_info:
                m_hq = re.search(r"headquartered in\s+([A-Z][a-zA-Z .'-]+),", body_c)
                if m_hq:
                    c_info["city"] = m_hq.group(1).strip()
            if execs:
                c_info["executives"] = execs
            if c_info:
                out["company_info"] = c_info
        except Exception as e:
            logger.warning("[stockanalysis] %s parse /company/ error: %s", sa_sym, e)

    if out:
        logger.info(
            "[stockanalysis] %s loaded: targets=%s forecast=%s sh=%s execs=%s city=%s",
            sa_sym, bool(out.get("price_targets")),
            list((out.get("financial_forecast") or {}).keys()),
            len(out.get("share_stats") or {}),
            len((out.get("company_info") or {}).get("executives") or []),
            (out.get("company_info") or {}).get("city"),
        )
        _cache_set(cache_key, out)
    else:
        _cache_set(cache_key, {"_empty": True})
    return out


def _fetch_yf_history(symbol: str) -> pd.DataFrame:
    cache_key = f"yf_hist_5y:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=7200)
    if cached is not None:
        df = pd.DataFrame(cached)
        df.index = pd.to_datetime(df.index)
        return df

    raw = yf.download(symbol, period="5y", auto_adjust=True, progress=False, threads=False)
    if raw is None or raw.empty:
        return pd.DataFrame()
    if isinstance(raw.columns, pd.MultiIndex):
        raw.columns = [c[0] for c in raw.columns]

    needed = [c for c in ["Close", "High", "Low", "Volume"] if c in raw.columns]
    df = raw[needed].dropna()
    if df.index.tz is not None:
        df.index = df.index.tz_localize(None)

    if not df.empty:
        serializable = {
            col: {idx.strftime("%Y-%m-%d"): round(float(v), 4) for idx, v in df[col].items()}
            for col in df.columns
        }
        _cache_set(cache_key, serializable)
    return df


def _fetch_yf_deep_financials(
    symbol: str,
    is_foreign: bool = False,
    trade_curr_hint: str = "USD",
    fin_curr_hint: str | None = None,
) -> dict:
    """Фундаментальная база из yfinance + quoteSummary (4 года + TTM) с разделением валюты торгов и отчётности."""
    cache_key = f"yf_deep_v13:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=43200, partial_ttl_sec=PARTIAL_DEEP_TTL_SEC)
    if cached is not None:
        return cached

    out: dict = {}
    is_us = not is_foreign
    try:
        tk = yf.Ticker(symbol)
        qs = _fetch_yahoo_quote_summary(symbol)
        price_mod = qs.get("price") or {}
        fd = qs.get("financialData") or {}
        ks = qs.get("defaultKeyStatistics") or {}
        sd = qs.get("summaryDetail") or {}
        ap = qs.get("assetProfile") or {}
        et = qs.get("earningsTrend") or {}

        raw_trade_curr = price_mod.get("currency")
        mcap_raw = _raw_yf(price_mod, "marketCap")
        try:
            fi = tk.fast_info
            if fi:
                if not mcap_raw and fi.get("marketCap"):
                    mcap_raw = float(fi["marketCap"])
                if not raw_trade_curr and fi.get("currency"):
                    raw_trade_curr = str(fi["currency"])
        except Exception as e:
            logger.warning("[yfinance] %s fast_info error: %s", symbol, e)

        is_gbp_pence = str(raw_trade_curr or "") in ("GBp", "GBX")
        if is_gbp_pence:
            out["price_in_pence"] = True
            trade_curr = "GBP"
        elif not is_foreign:
            trade_curr = "USD"
        else:
            trade_curr = str(raw_trade_curr or trade_curr_hint or "USD").upper()

        out["trade_currency"] = trade_curr
        out["currency"] = trade_curr

        fin_curr_raw = fd.get("financialCurrency") or fin_curr_hint or trade_curr
        fin_curr = "GBP" if str(fin_curr_raw) in ("GBp", "GBX") else str(fin_curr_raw).upper()
        out["financial_currency"] = fin_curr

        if price_mod.get("longName") or price_mod.get("shortName"):
            out["yf_name"] = str(price_mod.get("longName") or price_mod.get("shortName"))
        if ap.get("sector") or ap.get("industry"):
            out["yf_sector"] = str(ap.get("sector") or ap.get("industry"))
        if price_mod.get("exchangeName"):
            out["yf_exchange"] = str(price_mod.get("exchangeName"))

        if mcap_raw and float(mcap_raw) > 0:
            mcap_raw = float(mcap_raw)
            out["market_cap_b"] = round(mcap_raw / 1e9, 2)
        else:
            mcap_raw = None

        inc, bal, cf = tk.income_stmt, tk.balance_sheet, tk.cashflow
        q_inc, q_bal, q_cf = tk.quarterly_income_stmt, tk.quarterly_balance_sheet, tk.quarterly_cashflow

        def _val(df, keys, col=0):
            if df is None or df.empty or col >= df.shape[1]:
                return None
            for k in keys:
                if k in df.index:
                    v = df.loc[k].iloc[col]
                    if pd.notna(v):
                        return float(v)
            return None

        def _ttm(qdf, keys, start_col=0):
            if qdf is None or qdf.empty or qdf.shape[1] < start_col + 4:
                return None
            for k in keys:
                if k in qdf.index:
                    vals = [qdf.loc[k].iloc[i] for i in range(start_col, start_col + 4)]
                    if all(pd.notna(v) for v in vals):
                        return float(sum(vals))
            return None

        def _val_yoy_pair(df, keys, col0=0, col1=1, min_days=300, max_days=430):
            if df is None or df.empty or col0 >= df.shape[1] or col1 >= df.shape[1]:
                return None, None
            try:
                d0, d1 = df.columns[col0], df.columns[col1]
                if hasattr(d0, "to_pydatetime") and hasattr(d1, "to_pydatetime"):
                    if not (min_days <= abs((d0 - d1).days) <= max_days):
                        return None, None
            except Exception:
                pass
            for k in keys:
                if k in df.index:
                    v0, v1 = df.loc[k].iloc[col0], df.loc[k].iloc[col1]
                    if pd.notna(v0) and pd.notna(v1) and float(v0) > 0 and float(v1) > 0:
                        return float(v0), float(v1)
            return None, None

        def _latest_dt(df):
            if df is None or df.empty:
                return None
            c = df.columns[0]
            return c.strftime("%Y-%m-%d") if hasattr(c, "strftime") else str(c)[:10]

        q_bal_date, q_inc_date = _latest_dt(q_bal), _latest_dt(q_inc)
        ann_inc_date, ann_bal_date = _latest_dt(inc), _latest_dt(bal)
        has_newer_q = bool(q_inc_date and (not ann_inc_date or q_inc_date > ann_inc_date))
        out["report_period"] = f"TTM на {q_inc_date}" if has_newer_q else (f"FY на {ann_inc_date}" if ann_inc_date else "TTM")

        annual_history, last_fy_num = [], None
        if inc is not None and not inc.empty:
            for c_idx in range(min(4, inc.shape[1]) - 1, -1, -1):
                col_dt = inc.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                if year_lbl.isdigit():
                    last_fy_num = int(year_lbl)
                rev = _val(inc, ["Total Revenue", "Operating Revenue"], c_idx)
                prev_rev = _val(inc, ["Total Revenue", "Operating Revenue"], c_idx + 1)
                op_inc = _val(inc, ["Operating Income", "EBIT"], c_idx)
                ni = _val(inc, ["Net Income", "Net Income Common Stockholders"], c_idx)
                eps_y = _val(inc, ["Diluted EPS", "Basic EPS"], c_idx)
                rev_g = round(((rev / prev_rev) - 1) * 100, 1) if (rev is not None and prev_rev is not None and prev_rev > 0) else None
                if rev is not None or ni is not None:
                    annual_history.append({
                        "year": year_lbl,
                        "revenue_b": round(rev / 1e9, 3) if rev is not None else None,
                        "rev_growth_pct": rev_g,
                        "op_income_b": round(op_inc / 1e9, 3) if op_inc is not None else None,
                        "net_income_b": round(ni / 1e9, 3) if ni is not None else None,
                        "eps": round(eps_y, 2) if eps_y is not None else None,
                    })
        if last_fy_num:
            out["last_fy"] = last_fy_num

        ttm_rev = _ttm(q_inc, ["Total Revenue", "Operating Revenue"], 0)
        ttm_rev_prev = _ttm(q_inc, ["Total Revenue", "Operating Revenue"], 4)
        ttm_op = _ttm(q_inc, ["Operating Income", "EBIT"], 0)
        ttm_ni = _ttm(q_inc, ["Net Income", "Net Income Common Stockholders"], 0)

        ttm_rev_growth_yoy = round(((ttm_rev / ttm_rev_prev) - 1) * 100, 1) if (ttm_rev is not None and ttm_rev_prev is not None and ttm_rev_prev > 0) else None
        q_rev_0, q_rev_prev = _val_yoy_pair(q_inc, ["Total Revenue", "Operating Revenue"], 0, 4)
        q_rev_growth_yoy = round(((q_rev_0 / q_rev_prev) - 1) * 100, 1) if (q_rev_0 and q_rev_prev) else None
        if ttm_rev_growth_yoy is not None:
            out["ttm_rev_growth_yoy"] = ttm_rev_growth_yoy
        if q_rev_growth_yoy is not None:
            out["q_rev_growth_yoy"] = q_rev_growth_yoy

        if has_newer_q and (ttm_rev is not None or ttm_ni is not None):
            annual_history.append({
                "year": "TTM",
                "revenue_b": round(ttm_rev / 1e9, 3) if ttm_rev is not None else None,
                "rev_growth_pct": _first_not_none(ttm_rev_growth_yoy, q_rev_growth_yoy),
                "op_income_b": round(ttm_op / 1e9, 3) if ttm_op is not None else None,
                "net_income_b": round(ttm_ni / 1e9, 3) if ttm_ni is not None else None,
                "eps": None,
            })
        if annual_history:
            out["annual_history"] = annual_history

        cf_history = []
        if cf is not None and not cf.empty:
            for c_idx in range(min(4, cf.shape[1]) - 1, -1, -1):
                col_dt = cf.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                ocf = _val(cf, ["Operating Cash Flow", "Cash Flow From Continuing Operating Activities"], c_idx)
                capex = _val(cf, ["Capital Expenditure", "Purchase Of PPE"], c_idx)
                fcf = _val(cf, ["Free Cash Flow"], c_idx)
                if fcf is None and ocf is not None and capex is not None:
                    fcf = ocf - abs(capex)
                if ocf is not None or fcf is not None:
                    cf_history.append({
                        "year": year_lbl,
                        "ocf_b": round(ocf / 1e9, 3) if ocf is not None else None,
                        "capex_b": round(-abs(capex) / 1e9, 3) if capex is not None else None,
                        "fcf_b": round(fcf / 1e9, 3) if fcf is not None else None,
                    })

        ttm_ocf = _ttm(q_cf, ["Operating Cash Flow", "Cash Flow From Continuing Operating Activities"])
        ttm_capex = _ttm(q_cf, ["Capital Expenditure", "Purchase Of PPE"])
        ttm_fcf = _ttm(q_cf, ["Free Cash Flow"])
        if ttm_fcf is None and ttm_ocf is not None and ttm_capex is not None:
            ttm_fcf = ttm_ocf - abs(ttm_capex)
        if has_newer_q and (ttm_ocf is not None or ttm_fcf is not None):
            cf_history.append({
                "year": "TTM",
                "ocf_b": round(ttm_ocf / 1e9, 3) if ttm_ocf is not None else None,
                "capex_b": round(-abs(ttm_capex) / 1e9, 3) if ttm_capex is not None else None,
                "fcf_b": round(ttm_fcf / 1e9, 3) if ttm_fcf is not None else None,
            })
        if cf_history:
            out["cashflow_history"] = cf_history

        bal_history = []
        if bal is not None and not bal.empty:
            for c_idx in range(min(4, bal.shape[1]) - 1, -1, -1):
                col_dt = bal.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                c_v = _val(bal, ["Cash Cash Equivalents And Short Term Investments", "Cash And Cash Equivalents"], c_idx)
                d_v = _val(bal, ["Total Debt"], c_idx)
                if c_v is not None or d_v is not None:
                    cb, db = round((c_v or 0.0) / 1e9, 3), round((d_v or 0.0) / 1e9, 3)
                    bal_history.append({"year": year_lbl, "cash_b": cb, "debt_b": db, "net_cash_b": round(cb - db, 3)})

        q_cash = _val(q_bal, ["Cash Cash Equivalents And Short Term Investments", "Cash And Cash Equivalents"], 0)
        q_debt = _val(q_bal, ["Total Debt"], 0)
        if q_bal_date and (not ann_bal_date or q_bal_date > ann_bal_date) and (q_cash is not None or q_debt is not None):
            cb, db = round((q_cash or 0.0) / 1e9, 3), round((q_debt or 0.0) / 1e9, 3)
            bal_history.append({"year": "Тек.", "cash_b": cb, "debt_b": db, "net_cash_b": round(cb - db, 3)})
        if bal_history:
            out["balance_history"] = bal_history

        rev_0 = _first_not_none(ttm_rev, _val(inc, ["Total Revenue", "Operating Revenue"], 0))
        rev_1 = _val(inc, ["Total Revenue", "Operating Revenue"], 1)
        gross_0 = _first_not_none(_ttm(q_inc, ["Gross Profit"]), _val(inc, ["Gross Profit"], 0))
        gross_1 = _val(inc, ["Gross Profit"], 1)
        ebit_0 = _first_not_none(ttm_op, _val(inc, ["Operating Income", "EBIT"], 0))

        ttm_da = _first_not_none(
            _ttm(q_cf, ["Depreciation And Amortization", "Depreciation Amortization Depletion", "Depreciation"]),
            _ttm(q_inc, ["Reconciled Depreciation", "Depreciation And Amortization In Income Statement"]),
        )
        ann_da = _first_not_none(
            _val(cf, ["Depreciation And Amortization", "Depreciation Amortization Depletion", "Depreciation"], 0),
            _val(inc, ["Reconciled Depreciation", "Depreciation And Amortization In Income Statement"], 0),
        )
        raw_ebitda_0 = _first_not_none(_ttm(q_inc, ["Normalized EBITDA", "EBITDA"]), _val(inc, ["Normalized EBITDA", "EBITDA"], 0))
        if ttm_op is not None and ttm_da is not None:
            ebitda_0 = ttm_op + abs(ttm_da)
        elif ttm_op is None and ebit_0 is not None and ann_da is not None:
            ebitda_0 = ebit_0 + abs(ann_da)
        else:
            ebitda_0 = raw_ebitda_0

        ni_0 = _first_not_none(ttm_ni, _val(inc, ["Net Income", "Net Income Common Stockholders"], 0))
        ni_1 = _val(inc, ["Net Income", "Net Income Common Stockholders"], 1)
        tax_0 = _first_not_none(_ttm(q_inc, ["Tax Provision"]), _val(inc, ["Tax Provision"], 0))
        pretax_0 = _first_not_none(_ttm(q_inc, ["Pretax Income"]), _val(inc, ["Pretax Income"], 0))
        rd_0 = _first_not_none(_ttm(q_inc, ["Research And Development"]), _val(inc, ["Research And Development"], 0))
        int_exp_0 = _first_not_none(
            _ttm(q_inc, ["Interest Expense", "Interest Expense Non Operating"]),
            _val(inc, ["Interest Expense", "Interest Expense Non Operating"], 0),
        )

        eq_keys = ["Stockholders Equity", "Total Equity Gross Minority Interest"]
        equity_0 = _first_not_none(_val(q_bal, eq_keys, 0), _val(bal, eq_keys, 0))
        eq_yoy_0, eq_yoy_1 = _val_yoy_pair(q_bal, eq_keys, 0, 4)
        if eq_yoy_0 is None:
            eq_yoy_0, eq_yoy_1 = _val_yoy_pair(bal, eq_keys, 0, 1)
        avg_equity = ((eq_yoy_0 + eq_yoy_1) / 2.0) if (eq_yoy_0 and eq_yoy_1) else equity_0

        debt_0 = _first_not_none(q_debt, _val(bal, ["Total Debt"], 0))
        cash_0 = _first_not_none(q_cash, _val(bal, ["Cash Cash Equivalents And Short Term Investments", "Cash And Cash Equivalents"], 0))
        curr_a_0 = _first_not_none(_val(q_bal, ["Current Assets"], 0), _val(bal, ["Current Assets"], 0))
        curr_l_0 = _first_not_none(_val(q_bal, ["Current Liabilities"], 0), _val(bal, ["Current Liabilities"], 0))
        assets_0 = _first_not_none(_val(q_bal, ["Total Assets"], 0), _val(bal, ["Total Assets"], 0))
        a_yoy_0, a_yoy_1 = _val_yoy_pair(q_bal, ["Total Assets"], 0, 4)
        if a_yoy_0 is None:
            a_yoy_0, a_yoy_1 = _val_yoy_pair(bal, ["Total Assets"], 0, 1)
        avg_assets = ((a_yoy_0 + a_yoy_1) / 2.0) if (a_yoy_0 and a_yoy_1) else assets_0

        liab_0 = _first_not_none(_val(q_bal, ["Total Liabilities Net Minority Interest"], 0), _val(bal, ["Total Liabilities Net Minority Interest"], 0))
        ret_earn_0 = _first_not_none(_val(q_bal, ["Retained Earnings"], 0), _val(bal, ["Retained Earnings"], 0))

        lt_debt_0 = _val(bal, ["Long Term Debt", "Long Term Debt And Capital Lease Obligation"], 0)
        lt_debt_1 = _val(bal, ["Long Term Debt", "Long Term Debt And Capital Lease Obligation"], 1)
        curr_a_a0, curr_l_a0 = _val(bal, ["Current Assets"], 0), _val(bal, ["Current Liabilities"], 0)
        curr_a_1, curr_l_1 = _val(bal, ["Current Assets"], 1), _val(bal, ["Current Liabilities"], 1)
        assets_a0, assets_1 = _val(bal, ["Total Assets"], 0), _val(bal, ["Total Assets"], 1)

        fcf_0 = _first_not_none(ttm_fcf, _val(cf, ["Free Cash Flow"], 0))
        div_paid_0 = _first_not_none(
            _ttm(q_cf, ["Cash Dividends Paid", "Common Stock Dividend Paid"]),
            _val(cf, ["Cash Dividends Paid", "Common Stock Dividend Paid"], 0),
        )
        out["has_fcf"] = fcf_0 is not None
        out["fcf_positive"] = bool(fcf_0 is not None and fcf_0 > 0)
        out["div_paid"] = bool(div_paid_0 and abs(div_paid_0) > 0)

        # Сырые годовые/TTM значения в валюте отчётности для точного кросс-валютного пересчёта в _compute_company
        out["_raw_stmt"] = {
            "rev_0": rev_0, "ebit_0": ebit_0, "ebitda_0": ebitda_0, "ni_0": ni_0, "fcf_0": fcf_0,
            "equity_0": equity_0, "debt_0": debt_0, "cash_0": cash_0,
            "curr_a_0": curr_a_0, "curr_l_0": curr_l_0, "assets_0": assets_0,
            "liab_0": liab_0, "ret_earn_0": ret_earn_0,
            "mcap_raw": mcap_raw,
        }

        if fcf_0 is not None and ni_0 is not None and ni_0 > 0:
            out["fcf_to_ni"] = round(fcf_0 / ni_0, 2)
        if debt_0 is not None and ebitda_0 is not None and ebitda_0 > 0:
            out["debt_to_ebitda"] = round(debt_0 / ebitda_0, 2)

        sh_0, sh_1 = _val_yoy_pair(q_inc, ["Diluted Average Shares", "Basic Average Shares"], 0, 4)
        if sh_0 is None:
            sh_0, sh_1 = _val_yoy_pair(q_bal, ["Ordinary Shares Number", "Share Issued"], 0, 4)
        if sh_0 is None:
            sh_0, sh_1 = _val_yoy_pair(inc, ["Diluted Average Shares", "Basic Average Shares"], 0, 1)
        if sh_0 is None:
            sh_0, sh_1 = _val_yoy_pair(bal, ["Ordinary Shares Number", "Share Issued"], 0, 1)

        if rev_0 and rev_0 > 0:
            if gross_0 is not None:
                out["gross_margin"] = round((gross_0 / rev_0) * 100, 1)
            if ebit_0 is not None:
                out["op_margin"] = round((ebit_0 / rev_0) * 100, 1)
            if ebitda_0 is not None:
                out["ebitda_margin"] = round((ebitda_0 / rev_0) * 100, 1)
            if ni_0 is not None:
                out["net_margin"] = round((ni_0 / rev_0) * 100, 1)
            if fcf_0 is not None:
                out["fcf_margin"] = round((fcf_0 / rev_0) * 100, 1)
            if rd_0 is not None and abs(rd_0) > 0:
                out["rd_pct"] = round((abs(rd_0) / rev_0) * 100, 1)

        ann_r0 = _val(inc, ["Total Revenue", "Operating Revenue"], 0)
        if ann_r0 is not None and rev_1 is not None and rev_1 > 0:
            out["rev_growth"] = round(((ann_r0 / rev_1) - 1) * 100, 1)

        if pretax_0 and pretax_0 > 0 and tax_0 is not None:
            tr = (tax_0 / pretax_0) * 100
            if 0 <= tr <= 60:
                out["tax_rate_pct"] = round(tr, 1)

        if avg_equity and avg_equity > 0 and ni_0 is not None:
            out["roe"] = round((ni_0 / avg_equity) * 100, 1)
        if equity_0 and equity_0 > 0 and debt_0 is not None:
            out["debt_to_equity"] = round(debt_0 / equity_0, 2)
        if avg_assets and avg_assets > 0 and ni_0 is not None:
            out["roa"] = round((ni_0 / avg_assets) * 100, 1)
        if assets_0 and curr_l_0 is not None and (assets_0 - curr_l_0) > 0 and ebit_0 is not None:
            roce_val = (ebit_0 / (assets_0 - curr_l_0)) * 100
            if -200 <= roce_val <= 300:
                out["roce"] = round(roce_val, 1)
        if curr_a_0 is not None and curr_l_0 and curr_l_0 > 0:
            out["current_ratio"] = round(curr_a_0 / curr_l_0, 2)
        if ebit_0 is not None and int_exp_0 and abs(int_exp_0) > 0:
            ic = ebit_0 / abs(int_exp_0)
            if -500 <= ic <= 500:
                out["interest_coverage"] = round(ic, 1)

        if cash_0 is not None or debt_0 is not None:
            cash_b = round(cash_0 / 1e9, 3) if cash_0 is not None else 0.0
            debt_b = round(debt_0 / 1e9, 3) if debt_0 is not None else 0.0
            net_cash_b = round(cash_b - debt_b, 3)
            out["balance_sheet"] = {
                "cash_b": cash_b,
                "debt_b": debt_b,
                "net_cash_b": net_cash_b,
                "working_capital_b": round((curr_a_0 - curr_l_0) / 1e9, 3) if (curr_a_0 is not None and curr_l_0 is not None) else None,
                "equity_b": round(equity_0 / 1e9, 3) if equity_0 is not None else None,
                "as_of": q_bal_date or ann_bal_date,
                "status": "Чистый кэш" if net_cash_b >= 0 else "Чистый долг",
            }

        if div_paid_0 and abs(div_paid_0) > 0:
            div_abs = abs(div_paid_0)
            if ni_0 and ni_0 > 0 and (div_abs / ni_0) * 100 <= 500:
                out["payout_ratio"] = round((div_abs / ni_0) * 100, 1)
            if fcf_0 and fcf_0 > 0 and (div_abs / fcf_0) * 100 <= 500:
                out["fcf_payout_ratio"] = round((div_abs / fcf_0) * 100, 1)

        if ebit_0 is not None and equity_0 is not None:
            tax_rate = float(np.clip(tax_0 / pretax_0, 0.0, 0.40)) if (pretax_0 and pretax_0 > 0 and tax_0 is not None) else 0.21
            total_cap = equity_0 + (debt_0 or 0.0)
            inv_cap = total_cap - (cash_0 or 0.0)
            # Защита от искажения ROIC у компаний с огромной подушкой кэша
            if total_cap > 0 and inv_cap < total_cap * 0.25:
                inv_cap = total_cap
            if inv_cap > 0:
                roic_val = (ebit_0 * (1.0 - tax_rate) / inv_cap) * 100
                if -200 <= roic_val <= 300:
                    out["roic"] = round(roic_val, 1)

        # Защита от искажений после сплита (изменение числа акций > 45% за год)
        if sh_0 and sh_1 and sh_1 > 0:
            sh_chg = round(((sh_0 / sh_1) - 1) * 100, 2)
            if abs(sh_chg) <= 45.0:
                if sh_chg <= -0.5:
                    sh_tag, sh_tone = "Байбэки (выкуп акций)", "good"
                elif sh_chg >= 1.5:
                    sh_tag, sh_tone = "Размытие доли (допэмиссия)", "bad"
                else:
                    sh_tag, sh_tone = "Стабильное число акций", "mid"
                out["share_change"] = {"yoy_pct": sh_chg, "tag": sh_tag, "tone": sh_tone}
                out["buyback_yield"] = round(-sh_chg, 2)

        f_checks = []
        ni_a0 = _val(inc, ["Net Income", "Net Income Common Stockholders"], 0)
        ocf_a0 = _val(cf, ["Operating Cash Flow", "Cash Flow From Continuing Operating Activities"], 0)
        gr_a0 = _val(inc, ["Gross Profit"], 0)
        if ni_a0 is not None:
            f_checks.append(1 if ni_a0 > 0 else 0)
        if ocf_a0 is not None:
            f_checks.append(1 if ocf_a0 > 0 else 0)
        if ni_a0 is not None and ni_1 is not None and assets_a0 and assets_1 and assets_a0 > 0 and assets_1 > 0:
            f_checks.append(1 if (ni_a0 / assets_a0) > (ni_1 / assets_1) else 0)
        if ocf_a0 is not None and ni_a0 is not None:
            f_checks.append(1 if ocf_a0 > ni_a0 else 0)
        if lt_debt_0 is not None and lt_debt_1 is not None and assets_a0 and assets_1 and assets_a0 > 0 and assets_1 > 0:
            f_checks.append(1 if (lt_debt_0 / assets_a0) <= (lt_debt_1 / assets_1) else 0)
        elif debt_0 is not None and debt_0 == 0 and assets_a0 and assets_a0 > 0:
            f_checks.append(1)
        if curr_a_a0 is not None and curr_l_a0 and curr_a_1 is not None and curr_l_1 and curr_l_a0 > 0 and curr_l_1 > 0:
            f_checks.append(1 if (curr_a_a0 / curr_l_a0) > (curr_a_1 / curr_l_1) else 0)

        sh_a0, sh_a1 = _val_yoy_pair(inc, ["Diluted Average Shares", "Basic Average Shares"], 0, 1)
        if sh_a0 is None:
            sh_a0, sh_a1 = _val_yoy_pair(bal, ["Ordinary Shares Number", "Share Issued"], 0, 1)
        if sh_a0 is None:
            sh_a0, sh_a1 = sh_0, sh_1
        if sh_a0 and sh_a1 and abs((sh_a0 / sh_a1) - 1.0) <= 0.45:
            f_checks.append(1 if sh_a0 <= sh_a1 * 1.005 else 0)
        if gr_a0 is not None and gross_1 is not None and ann_r0 and rev_1 and ann_r0 > 0 and rev_1 > 0:
            f_checks.append(1 if (gr_a0 / ann_r0) > (gross_1 / rev_1) else 0)
        if ann_r0 and rev_1 and assets_a0 and assets_1 and assets_a0 > 0 and assets_1 > 0:
            f_checks.append(1 if (ann_r0 / assets_a0) > (rev_1 / assets_1) else 0)

        if len(f_checks) >= 6:
            f_score, f_max = int(sum(f_checks)), len(f_checks)
            ratio_f = f_score / f_max
            out["piotroski"] = {
                "score": f_score, "max": f_max,
                "zone": "Сильное здоровье" if ratio_f >= 0.72 else ("Средний уровень" if ratio_f >= 0.45 else "Слабый профиль"),
                "tone": "good" if ratio_f >= 0.72 else ("mid" if ratio_f >= 0.45 else "bad"),
            }

        forecast_fin = {}
        if qs:
            t_mean = _safe_num(_raw_yf(fd, "targetMeanPrice"), 2)
            if t_mean and t_mean > 0:
                div_pence = 100.0 if is_gbp_pence else 1.0
                out["price_targets"] = {
                    "low": _safe_num(_raw_yf(fd, "targetLowPrice") / div_pence, 2) if _raw_yf(fd, "targetLowPrice") else None,
                    "mean": round(t_mean / div_pence, 2),
                    "median": _safe_num(_raw_yf(fd, "targetMedianPrice") / div_pence, 2) if _raw_yf(fd, "targetMedianPrice") else None,
                    "high": _safe_num(_raw_yf(fd, "targetHighPrice") / div_pence, 2) if _raw_yf(fd, "targetHighPrice") else None,
                }
            for item in (et.get("trend") or []):
                period = str(item.get("period") or "").strip().lower()
                if period not in ("0y", "+1y"):
                    continue
                rev_key = "rev_curr_y" if period == "0y" else "rev_next_y"
                eps_key = "eps_curr_y" if period == "0y" else "eps_next_y"
                r_avg = _safe_num(_raw_yf(item.get("revenueEstimate"), "avg"), 0)
                r_gr = _safe_num(_raw_yf(item.get("revenueEstimate"), "growth"), 4)
                if r_avg and r_avg > 0:
                    forecast_fin[rev_key] = {"avg_b": round(r_avg / 1e9, 3), "growth_pct": round(r_gr * 100, 1) if r_gr is not None else None}
                e_avg = _safe_num(_raw_yf(item.get("earningsEstimate"), "avg"), 2)
                e_gr = _safe_num(_raw_yf(item.get("earningsEstimate"), "growth"), 4)
                if e_avg is not None:
                    forecast_fin[eps_key] = {"avg": e_avg, "growth_pct": round(e_gr * 100, 1) if e_gr is not None else None}

            fpe_qs = _safe_num(_first_not_none(_raw_yf(sd, "forwardPE"), _raw_yf(ks, "forwardPE")), 1)
            if fpe_qs and fpe_qs > 0:
                out["info_forward_pe"] = fpe_qs
            peg_qs = _safe_num(_raw_yf(ks, "pegRatio"), 2)
            if peg_qs and peg_qs > 0:
                out["info_peg"] = peg_qs
            beta_qs = _safe_num(_first_not_none(_raw_yf(sd, "beta"), _raw_yf(ks, "beta")), 2)
            if beta_qs is not None:
                out["info_beta"] = beta_qs

            # Надёжный расчёт дивдоходности без риска 100x-ошибки
            div_rate = _raw_yf(sd, "dividendRate")
            reg_px = _raw_yf(price_mod, "regularMarketPrice")
            if div_rate is not None and reg_px and float(reg_px) > 0:
                reg_px_norm = float(reg_px) / 100.0 if is_gbp_pence else float(reg_px)
                dy_calc = (float(div_rate) / reg_px_norm) * 100.0
                if 0 <= dy_calc <= 35:
                    out["info_div_yield"] = round(dy_calc, 2)
            if "info_div_yield" not in out:
                dy_qs = _raw_yf(sd, "dividendYield")
                if dy_qs is not None:
                    dy_f = float(dy_qs)
                    if 0 <= dy_f <= 0.35:
                        out["info_div_yield"] = round(dy_f * 100, 2)
                    elif 0.35 < dy_f <= 35:
                        out["info_div_yield"] = round(dy_f, 2)

            sh_stats = {}
            ss_raw = _raw_yf(ks, "sharesShort")
            if ss_raw:
                sh_stats["short_shares_m"] = round(float(ss_raw) / 1e6, 2)
            spf_raw = _raw_yf(ks, "shortPercentOfFloat")
            if spf_raw is not None:
                spf_f = float(spf_raw)
                sh_stats["short_pct_float"] = round(spf_f * 100, 2) if spf_f <= 1.0 else round(spf_f, 2)
            sr_raw = _raw_yf(ks, "shortRatio")
            if sr_raw is not None:
                sh_stats["days_to_cover"] = _safe_num(sr_raw, 2)
            inst_raw = _raw_yf(ks, "heldPercentInstitutions")
            if inst_raw is not None:
                inst_f = float(inst_raw)
                sh_stats["inst_pct"] = round(inst_f * 100, 1) if inst_f <= 1.5 else round(inst_f, 1)
            ins_raw = _raw_yf(ks, "heldPercentInsiders")
            if ins_raw is not None:
                ins_f = float(ins_raw)
                sh_stats["insider_pct"] = round(ins_f * 100, 2) if ins_f <= 1.5 else round(ins_f, 2)
            fl_raw = _raw_yf(ks, "floatShares")
            if fl_raw:
                sh_stats["float_m"] = round(float(fl_raw) / 1e6, 2)
            if sh_stats:
                out["share_stats"] = sh_stats

            c_info = {}
            for src_k, dst_k in (("longBusinessSummary", "summary_en"), ("country", "country"), ("city", "city"), ("website", "website")):
                if ap.get(src_k):
                    c_info[dst_k] = str(ap[src_k])[:1800] if dst_k == "summary_en" else str(ap[src_k])
            emp_raw = _raw_yf(ap, "fullTimeEmployees")
            if emp_raw:
                c_info["employees"] = int(emp_raw)
            officers = ap.get("companyOfficers")
            if isinstance(officers, list) and officers:
                execs = [{"name": str(o["name"]), "title": str(o.get("title") or "Executive")} for o in officers[:5] if isinstance(o, dict) and o.get("name")]
                if execs:
                    c_info["executives"] = execs
            if c_info:
                out["company_info"] = c_info

        if not _is_yahoo_rate_limited():
            if "price_targets" not in out:
                try:
                    apt = tk.analyst_price_targets
                    if isinstance(apt, dict) and apt.get("mean"):
                        div_pence = 100.0 if is_gbp_pence else 1.0
                        out["price_targets"] = {
                            k: _safe_num(float(apt[k]) / div_pence, 2) if apt.get(k) is not None else None
                            for k in ("low", "mean", "median", "high")
                        }
                except Exception:
                    pass
            if "rev_curr_y" not in forecast_fin and "rev_next_y" not in forecast_fin:
                try:
                    rev_est = tk.revenue_estimate
                    if rev_est is not None and not rev_est.empty:
                        idx_map = {str(k).strip().lower(): k for k in rev_est.index}
                        for key_row, out_key in (("0y", "rev_curr_y"), ("+1y", "rev_next_y")):
                            if key_row in idx_map:
                                row = rev_est.loc[idx_map[key_row]]
                                avg_v, gr_v = _safe_num(row.get("avg"), 0), _safe_num(row.get("growth"), 4)
                                if avg_v and avg_v > 0:
                                    forecast_fin[out_key] = {"avg_b": round(avg_v / 1e9, 3), "growth_pct": round(gr_v * 100, 1) if gr_v is not None else None}
                except Exception:
                    pass
            if "eps_curr_y" not in forecast_fin and "eps_next_y" not in forecast_fin:
                try:
                    eps_est = tk.earnings_estimate
                    if eps_est is not None and not eps_est.empty:
                        idx_map = {str(k).strip().lower(): k for k in eps_est.index}
                        for key_row, out_key in (("0y", "eps_curr_y"), ("+1y", "eps_next_y")):
                            if key_row in idx_map:
                                row = eps_est.loc[idx_map[key_row]]
                                avg_v, gr_v = _safe_num(row.get("avg"), 2), _safe_num(row.get("growth"), 4)
                                if avg_v is not None:
                                    forecast_fin[out_key] = {"avg": avg_v, "growth_pct": round(gr_v * 100, 1) if gr_v is not None else None}
                except Exception:
                    pass

        if "rev_curr_y" in forecast_fin and "rev_next_y" in forecast_fin:
            if forecast_fin["rev_next_y"]["growth_pct"] is None and forecast_fin["rev_curr_y"]["avg_b"] > 0:
                forecast_fin["rev_next_y"]["growth_pct"] = round(((forecast_fin["rev_next_y"]["avg_b"] / forecast_fin["rev_curr_y"]["avg_b"]) - 1) * 100, 1)
        if "eps_curr_y" in forecast_fin and "eps_next_y" in forecast_fin:
            if forecast_fin["eps_next_y"]["growth_pct"] is None and forecast_fin["eps_curr_y"]["avg"] > 0:
                forecast_fin["eps_next_y"]["growth_pct"] = round(((forecast_fin["eps_next_y"]["avg"] / forecast_fin["eps_curr_y"]["avg"]) - 1) * 100, 1)
        if forecast_fin:
            out["financial_forecast"] = forecast_fin

        try:
            sp = tk.splits
            if sp is not None and not sp.empty:
                sp_list = [
                    {"date": dt_idx.strftime("%Y-%m-%d") if hasattr(dt_idx, "strftime") else str(dt_idx)[:10], "ratio": _fmt_split_ratio(float(val))}
                    for dt_idx, val in sp.tail(5).iloc[::-1].items()
                ]
                if sp_list:
                    out["splits"] = sp_list
        except Exception:
            pass

    except Exception as e:
        logger.warning("[yfinance] %s deep financials error: %s", symbol, e)

    if out:
        if is_us:
            present_blocks = sum(1 for k in ("price_targets", "financial_forecast", "share_stats", "company_info") if out.get(k))
            if present_blocks < 3:
                out["_partial"] = True
        _cache_set(cache_key, out)
    return out


def _fetch_insiders(fh_sym: str) -> dict | None:
    today = datetime.now(timezone.utc).date()
    year_ago = today - timedelta(days=365)
    resp = _finnhub_get(
        "/stock/insider-transactions",
        {"symbol": fh_sym, "from": year_ago.isoformat(), "to": today.isoformat()},
        ttl_sec=43200,
    )
    rows = resp.get("data", []) if isinstance(resp, dict) else []
    if not rows:
        return None

    buy_shares = sell_shares = buy_cnt = sell_cnt = 0
    buy_usd = sell_usd = 0.0
    for r in rows:
        code = str(r.get("transactionCode") or "").upper().strip()
        if code not in ("P", "S"):
            continue
        chg, px = abs(int(r.get("change") or 0)), float(r.get("transactionPrice") or 0.0)
        if chg <= 0:
            continue
        if code == "P":
            buy_shares += chg
            buy_usd += chg * px
            buy_cnt += 1
        else:
            sell_shares += chg
            sell_usd += chg * px
            sell_cnt += 1

    if buy_cnt == 0 and sell_cnt == 0:
        return None

    buy_m, sell_m = round(buy_usd / 1e6, 2), round(sell_usd / 1e6, 2)
    net_m = round(buy_m - sell_m, 2)
    if buy_usd > sell_usd * 1.25 and buy_m >= 0.2:
        verdict, tone = "Преобладают рыночные покупки инсайдеров", "good"
    elif sell_usd > buy_usd * 1.25 and sell_m >= 0.5:
        verdict, tone = "Преобладают рыночные продажи инсайдеров", "warn"
    else:
        verdict, tone = "Сбалансированная активность инсайдеров", "mid"

    return {
        "verdict": verdict, "tone": tone, "period_months": 12,
        "buy_cnt": buy_cnt, "sell_cnt": sell_cnt,
        "buy_shares": buy_shares, "sell_shares": sell_shares,
        "buy_usd_m": buy_m, "sell_usd_m": sell_m, "net_usd_m": net_m,
    }


def _fetch_next_earnings(fh_sym: str) -> dict | None:
    today = datetime.now(timezone.utc).date()
    future = today + timedelta(days=120)
    resp = _finnhub_get(
        "/calendar/earnings",
        {"symbol": fh_sym, "from": today.isoformat(), "to": future.isoformat()},
        ttl_sec=43200,
    )
    items = [x for x in (resp.get("earningsCalendar", []) if isinstance(resp, dict) else []) if x.get("date")]
    if not items:
        return None
    items.sort(key=lambda x: x["date"])
    nxt = items[0]
    try:
        days_left = (datetime.strptime(nxt["date"], "%Y-%m-%d").date() - today).days
    except Exception:
        days_left = None
    return {"date": nxt["date"], "days_left": days_left, "eps_estimate": _safe_num(nxt.get("epsEstimate"), 2)}


def _fetch_peers_comparison(fh_sym: str) -> list[dict]:
    if fh_sym in CURATED_PEERS:
        candidates = CURATED_PEERS[fh_sym][:3]
    else:
        peers_raw = _finnhub_get("/stock/peers", {"symbol": fh_sym}, ttl_sec=86400)
        if not isinstance(peers_raw, list):
            return []
        candidates = [p for p in peers_raw if isinstance(p, str) and p != fh_sym and "." not in p and len(p) <= 6][:3]

    if not candidates:
        return []

    def _one_peer(p: str) -> dict | None:
        m_resp = _finnhub_get("/stock/metric", {"symbol": p, "metric": "all"}, ttl_sec=43200)
        fm = m_resp.get("metric", {}) if isinstance(m_resp, dict) else {}
        if not fm:
            return None
        return {
            "ticker": p,
            "pe": _safe_num(_first_not_none(fm.get("peBasicExclExtraTTM"), fm.get("peTTM"), fm.get("forwardPE")), 1),
            "rev_growth": _safe_num(fm.get("revenueGrowthTTMYoy"), 1),
            "net_margin": _safe_num(fm.get("netProfitMarginTTM"), 1),
            "roe": _safe_num(fm.get("roeTTM"), 1),
        }

    with ThreadPoolExecutor(max_workers=len(candidates)) as pool:
        results = list(pool.map(_one_peer, candidates))
    return [r for r in results if r]


def _fetch_company_news(fh_sym: str) -> list[dict]:
    today = datetime.now(timezone.utc).date()
    two_weeks_ago = today - timedelta(days=14)
    resp = _finnhub_get(
        "/company-news",
        {"symbol": fh_sym, "from": two_weeks_ago.isoformat(), "to": today.isoformat()},
        ttl_sec=3600,
    )
    if not isinstance(resp, list):
        return []

    out = []
    for item in resp:
        headline, url = (item.get("headline") or "").strip(), (item.get("url") or "").strip()
        if not headline or not url:
            continue
        d_str = ""
        if item.get("datetime"):
            try:
                d_str = datetime.fromtimestamp(int(item["datetime"]), tz=timezone.utc).strftime("%d.%m.%Y")
            except Exception:
                pass
        out.append({"headline": headline, "source": item.get("source") or "News", "url": url, "date": d_str})
        if len(out) >= 6:
            break
    return out


# ---------------- Математика: Теханализ, Reverse DCF, Скоринг, Флаги, Супер-инвесторы ----------------

def _sample_chart(df: pd.DataFrame, tail_n: int, max_pts: int, date_fmt: str) -> dict:
    sub = df.tail(tail_n)
    if sub.empty:
        return {"dates": [], "prices": [], "sma50": [], "sma200": []}
    step = max(1, len(sub) // max_pts)
    sampled = sub.iloc[::step]
    if sampled.index[-1] != sub.index[-1]:
        sampled = pd.concat([sampled, sub.iloc[[-1]]])
    return {
        "dates": [idx.strftime(date_fmt) for idx in sampled.index],
        "prices": [round(float(v), 2) for v in sampled["price"]],
        "sma50": [round(float(v), 2) if pd.notna(v) else None for v in sampled["sma50"]],
        "sma200": [round(float(v), 2) if pd.notna(v) else None for v in sampled["sma200"]],
    }


def _calc_technicals(df: pd.DataFrame, price_scale: float = 1.0) -> dict:
    if df is None or len(df) < 30:
        return {}

    close = df["Close"].astype(float) * price_scale
    price = float(close.iloc[-1])
    prev = float(close.iloc[-2]) if len(close) >= 2 else price
    chg_pct = ((price / prev) - 1) * 100 if prev > 0 else 0.0

    last_252 = df.tail(252)
    high_52w = (float(last_252["High"].max()) if "High" in last_252 else float(last_252["Close"].max())) * price_scale
    low_52w = (float(last_252["Low"].min()) if "Low" in last_252 else float(last_252["Close"].min())) * price_scale
    pos_52w = ((price - low_52w) / (high_52w - low_52w) * 100) if high_52w > low_52w else 50.0
    first_52w = float(last_252["Close"].iloc[0]) * price_scale
    change_52w_pct = round(((price / first_52w) - 1) * 100, 1) if first_52w > 0 else None
    avg_vol_20d = round(float(df["Volume"].tail(20).mean()) / 1e6, 2) if ("Volume" in df.columns and len(df) >= 20) else None

    sma50_s, sma200_s = close.rolling(50).mean(), close.rolling(200).mean()
    sma50 = float(sma50_s.iloc[-1]) if len(close) >= 50 and pd.notna(sma50_s.iloc[-1]) else None
    sma200 = float(sma200_s.iloc[-1]) if len(close) >= 200 and pd.notna(sma200_s.iloc[-1]) else None

    # Wilder RSI (14) с корректной обработкой безоткатного роста (loss == 0 -> 100)
    delta = close.diff()
    gain = delta.clip(lower=0).ewm(alpha=1 / 14, min_periods=14, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1 / 14, min_periods=14, adjust=False).mean()
    last_g = float(gain.iloc[-1]) if pd.notna(gain.iloc[-1]) else 0.0
    last_l = float(loss.iloc[-1]) if pd.notna(loss.iloc[-1]) else 0.0
    if last_l == 0.0 and last_g > 0.0:
        rsi14 = 100.0
    elif last_g == 0.0 and last_l == 0.0:
        rsi14 = 50.0
    else:
        rsi14 = 100.0 - (100.0 / (1.0 + (last_g / last_l)))

    macd_line = close.ewm(span=12, adjust=False).mean() - close.ewm(span=26, adjust=False).mean()
    signal_line = macd_line.ewm(span=9, adjust=False).mean()

    if sma50 and sma200:
        if price > sma50 > sma200:
            trend = "Уверенный восходящий"
        elif price < sma50 < sma200:
            trend = "Нисходящий"
        elif price > sma200:
            trend = "Умеренно восходящий (откат)"
        else:
            trend = "Боковик / попытка разворота"
    else:
        trend = "Недостаточно истории для SMA 200"

    rsi_tag = "Перекуплена (риск отката)" if rsi14 >= 70 else ("Перепродана (зона отскока)" if rsi14 <= 30 else "Нейтральная зона")
    macd_tag = "Бычий импульс" if float(macd_line.iloc[-1]) > float(signal_line.iloc[-1]) else "Медвежий импульс"

    full_chart_df = pd.DataFrame({"price": close, "sma50": sma50_s, "sma200": sma200_s})
    price_charts = {
        "1m": _sample_chart(full_chart_df, 22, 22, "%d.%m"),
        "6m": _sample_chart(full_chart_df, 126, 65, "%d.%m.%y"),
        "1y": _sample_chart(full_chart_df, 252, 80, "%d.%m.%y"),
        "5y": _sample_chart(full_chart_df, 1260, 95, "%m.%y"),
    }

    tail_6m = close.tail(126)
    s6 = tail_6m.iloc[::max(1, len(tail_6m) // 24)]
    if s6.index[-1] != tail_6m.index[-1]:
        s6 = pd.concat([s6, tail_6m.iloc[[-1]]])

    return {
        "price": round(price, 2), "change_pct": round(chg_pct, 2),
        "high_52w": round(high_52w, 2), "low_52w": round(low_52w, 2),
        "pos_52w_pct": round(float(np.clip(pos_52w, 0, 100)), 1),
        "change_52w_pct": change_52w_pct, "avg_vol_20d_m": avg_vol_20d,
        "sma50": round(sma50, 2) if sma50 else None, "sma200": round(sma200, 2) if sma200 else None,
        "rsi14": round(rsi14, 1), "rsi_tag": rsi_tag, "trend": trend, "macd_tag": macd_tag,
        "price_charts": price_charts,
        "short_6m": {"dates": [idx.strftime("%b %y") for idx in s6.index], "prices": [round(float(v), 2) for v in s6.values]},
    }


def _calc_reverse_dcf(
    pe_ratio: float | None,
    forward_pe: float | None = None,
    op_margin: float | None = None,
    net_margin: float | None = None,
    currency: str = "USD",
) -> dict | None:
    if currency.upper() == "KZT":
        discount_rate, terminal_g = 0.18, 0.06
        rate_note = "ставка 18% (KZT)"
    else:
        discount_rate, terminal_g = 0.10, 0.03
        rate_note = "ставка 10%"

    basis, target_pe = "P/E (TTM)", pe_ratio
    has_valid_fpe = bool(forward_pe and 0 < forward_pe <= 200)
    non_op_gain_distorted = bool(op_margin is not None and net_margin is not None and op_margin > 0 and net_margin > op_margin * 1.05)
    one_off_dip_distorted = bool(target_pe and target_pe > 0 and has_valid_fpe and target_pe > forward_pe * 2.5)

    if non_op_gain_distorted and has_valid_fpe:
        target_pe, basis = forward_pe, "Forward P/E (в TTM есть разовые доходы)"
    elif one_off_dip_distorted:
        target_pe, basis = forward_pe, "Forward P/E (прогнозная прибыль)"
    elif not target_pe or target_pe <= 0 or target_pe > 200:
        if has_valid_fpe:
            target_pe, basis = forward_pe, "Forward P/E (прогнозная прибыль)"
        else:
            return None

    def implied_pe(g: float) -> float:
        pv, cf = 0.0, 1.0
        for t in range(1, 6):
            cf *= (1 + g)
            pv += cf / ((1 + discount_rate) ** t)
        return pv + ((cf * (1 + terminal_g)) / (discount_rate - terminal_g)) / ((1 + discount_rate) ** 5)

    lo, hi = -0.35, 0.90
    for _ in range(45):
        mid = (lo + hi) / 2
        if implied_pe(mid) < target_pe:
            lo = mid
        else:
            hi = mid

    implied_g_pct = round(((lo + hi) / 2) * 100, 1)
    if implied_g_pct >= 22:
        comment = "Рынок закладывает очень агрессивный рост. Любое замедление способно вызвать резкую коррекцию."
    elif implied_g_pct >= 12:
        comment = "Ожидания рынка повышенные: компании нужно стабильно расти быстрее рынка."
    elif implied_g_pct >= 5:
        comment = "Умеренные и реалистичные ожидания роста, заложенные в цену."
    else:
        comment = "Рынок оценивает компанию осторожно и почти не закладывает бурный рост."

    return {
        "implied_growth_5y_pct": implied_g_pct,
        "comment": comment,
        "basis": f"{basis} · {rate_note}",
    }


def _score_company(m: dict, sector: str, fin_fc: dict | None = None, health_scores: dict | None = None, bal_sheet: dict | None = None) -> dict:
    bench_pe = SECTOR_PE_BENCHMARK.get(sector, 18.0)
    hs = health_scores or {}

    v_pts = []
    eff_pe = m.get("forward_pe") if (m.get("forward_pe") and m["forward_pe"] > 0) else m.get("pe")
    if eff_pe and eff_pe > 0:
        ratio = eff_pe / bench_pe
        v_pts.append(9.2 if ratio <= 0.70 else 7.8 if ratio <= 0.95 else 6.2 if ratio <= 1.25 else 4.2 if ratio <= 1.65 else 2.5)
    if m.get("peg") and m["peg"] > 0:
        peg = m["peg"]
        v_pts.append(9.5 if peg <= 0.8 else 8.0 if peg <= 1.2 else 6.0 if peg <= 1.8 else 4.0 if peg <= 2.5 else 2.5)
    if m.get("ev_ebitda") and m["ev_ebitda"] > 0:
        eve = m["ev_ebitda"]
        v_pts.append(9.0 if eve <= 10 else 7.5 if eve <= 16 else 5.8 if eve <= 24 else 3.8 if eve <= 35 else 2.5)
    if m.get("fcf_yield") is not None:
        fy = m["fcf_yield"]
        v_pts.append(9.0 if fy >= 6.0 else 7.5 if fy >= 3.5 else 5.5 if fy >= 1.8 else 3.5)

    if v_pts:
        val_score = round(float(np.mean(v_pts)), 1)
    else:
        unprofitable = (m.get("net_margin") is not None and m["net_margin"] < 0) or (m.get("fcf_margin") is not None and m["fcf_margin"] < 0)
        val_score = 3.0 if unprofitable else 5.0

    g_pts = []
    rg = m.get("rev_growth")
    if rg is not None:
        g_pts.append(9.5 if rg >= 25 else 8.2 if rg >= 15 else 6.5 if rg >= 8 else 5.0 if rg >= 2 else 2.8)
    fc_rev_g = ((fin_fc or {}).get("rev_next_y") or {}).get("growth_pct")
    if fc_rev_g is not None:
        g_pts.append(9.5 if fc_rev_g >= 22 else 8.0 if fc_rev_g >= 12 else 6.3 if fc_rev_g >= 6 else 4.5 if fc_rev_g >= 1 else 2.5)
    fc_eps_g = ((fin_fc or {}).get("eps_next_y") or {}).get("growth_pct")
    if fc_eps_g is not None:
        g_pts.append(9.5 if fc_eps_g >= 25 else 8.0 if fc_eps_g >= 14 else 6.2 if fc_eps_g >= 7 else 4.5 if fc_eps_g >= 0 else 2.5)
    gr_score = round(float(np.mean(g_pts)), 1) if g_pts else 5.0

    q_pts = []
    if m.get("roic") is not None:
        roic = m["roic"]
        q_pts.append(9.5 if roic >= 20 else 8.0 if roic >= 12 else 6.0 if roic >= 6 else 3.0)
    elif m.get("roe") is not None:
        roe = m["roe"]
        q_pts.append(9.2 if roe >= 25 else 7.8 if roe >= 15 else 6.0 if roe >= 8 else 3.0)
    if m.get("gross_margin") is not None:
        gm = m["gross_margin"]
        q_pts.append(9.2 if gm >= 60 else 7.8 if gm >= 40 else 5.8 if gm >= 25 else 3.5)
    if m.get("fcf_margin") is not None:
        fm = m["fcf_margin"]
        q_pts.append(9.5 if fm >= 25 else 8.0 if fm >= 14 else 6.0 if fm >= 6 else 3.0)
    elif m.get("net_margin") is not None:
        nm = m["net_margin"]
        q_pts.append(9.2 if nm >= 22 else 7.5 if nm >= 12 else 5.5 if nm >= 5 else 2.5)
    pio = hs.get("piotroski")
    if pio and pio.get("max"):
        q_pts.append(round((pio["score"] / pio["max"]) * 10, 1))
    qual_score = round(float(np.mean(q_pts)), 1) if q_pts else 5.5

    h_pts = []
    if bal_sheet and bal_sheet.get("net_cash_b", 0) > 0:
        h_pts.append(9.5)
    elif m.get("debt_to_equity") is not None:
        de = m["debt_to_equity"]
        h_pts.append(8.5 if de <= 0.4 else 7.2 if de <= 1.0 else 5.0 if de <= 2.0 else 2.5)
    if m.get("interest_coverage") is not None:
        ic = m["interest_coverage"]
        h_pts.append(9.5 if ic >= 15 else 8.0 if ic >= 6 else 5.5 if ic >= 2.5 else 2.5)
    if m.get("current_ratio") is not None:
        cr = m["current_ratio"]
        h_pts.append(9.0 if cr >= 1.8 else 7.2 if cr >= 1.2 else 4.2)
    az = hs.get("altman_z")
    if az:
        zs = az["score"]
        h_pts.append(9.2 if zs >= 4.0 else 7.8 if zs >= 2.99 else 5.5 if zs >= 1.81 else 2.5)
    health_score = round(float(np.mean(h_pts)), 1) if h_pts else 6.0

    return {
        "valuation": val_score, "growth": gr_score, "quality": qual_score, "health": health_score,
        "total": round((val_score + gr_score + qual_score + health_score) / 4, 1),
        "sector_pe_benchmark": bench_pe,
    }


def _calc_superinvestor_screens(
    m: dict,
    mcap_b: float | None,
    mcap_usd_b: float | None,
    annual_history: list,
    cashflow_history: list,
    bal_sheet: dict | None,
    share_chg: dict | None,
    is_financial: bool,
    sign: str = "$",
) -> dict:
    """
    Чек-листы 4 супер-инвесторов: Билл Акман, Уоррен Баффетт, Питер Линч, Бенджамин Грэм.
    Неприменимо к банкам/страховщикам из-за специфики баланса и FCF.
    """
    if is_financial:
        return {
            "applicable": False,
            "note": "Чек-листы супер-инвесторов не применяются к банкам и финансовому сектору из-за специфики их отчётности (отсутствует классический FCF, EBITDA и Current Ratio).",
            "screens": [],
        }

    def _chk(label: str, target: str, actual: str | None, passed: bool | None) -> dict:
        return {"label": label, "target": target, "actual": actual or "нет данных", "passed": passed}

    def _pack(sid: str, name: str, subtitle: str, desc: str, checks: list[dict]) -> dict:
        evaluated = [c for c in checks if c["passed"] is not None]
        score = sum(1 for c in evaluated if c["passed"])
        mx = len(evaluated)
        ratio = (score / mx) if mx > 0 else 0.0
        if mx == 0:
            tone, verdict = "mid", "Нет данных"
        elif ratio >= 0.78:
            tone, verdict = "good", "Сильное совпадение"
        elif ratio >= 0.50:
            tone, verdict = "mid", "Частично проходит"
        else:
            tone, verdict = "bad", "Не проходит"
        return {
            "id": sid, "name": name, "subtitle": subtitle, "desc": desc,
            "score": score, "max": mx, "tone": tone, "verdict": verdict, "checks": checks,
        }

    fy_rows = [r for r in (annual_history or []) if r.get("year") != "TTM"]
    cf_fy_rows = [r for r in (cashflow_history or []) if r.get("year") != "TTM"]

    ni_vals = [r["net_income_b"] for r in fy_rows if r.get("net_income_b") is not None]
    all_profitable = (len(ni_vals) >= 3 and all(v > 0 for v in ni_vals)) if len(ni_vals) >= 3 else None
    prof_actual = f"{sum(1 for v in ni_vals if v > 0)} из {len(ni_vals)} лет" if len(ni_vals) >= 3 else None

    fcf_vals = [r["fcf_b"] for r in cf_fy_rows if r.get("fcf_b") is not None]
    rev_g_vals = [r["rev_growth_pct"] for r in fy_rows if r.get("rev_growth_pct") is not None]
    if len(ni_vals) >= 3 and len(fcf_vals) >= 3:
        ni_ok = all(v > 0 for v in ni_vals)
        fcf_ok = all(v > 0 for v in fcf_vals)
        rev_ok = all(g >= -5.0 for g in rev_g_vals) if rev_g_vals else True
        predictable = ni_ok and fcf_ok and rev_ok
        if predictable:
            pred_actual = f"Стабильна ({len(ni_vals)} г. в плюсе)"
        elif not fcf_ok:
            pred_actual = "Были годы с отриц. FCF"
        elif not ni_ok:
            pred_actual = "Были убыточные годы"
        else:
            pred_actual = "Был спад выручки > 5%"
    else:
        predictable, pred_actual = None, None

    pe, fpe, pb = m.get("pe"), m.get("forward_pe"), m.get("pb")
    pfcf, fcf_y, fcf_ni = m.get("p_fcf"), m.get("fcf_yield"), m.get("fcf_to_ni")
    peg, rg = m.get("peg"), m.get("rev_growth")
    gm, om, nm, fm = m.get("gross_margin"), m.get("op_margin"), m.get("net_margin"), m.get("fcf_margin")
    roe, roic = m.get("roe"), m.get("roic")
    de, d_ebitda, cr, ic = m.get("debt_to_equity"), m.get("debt_to_ebitda"), m.get("current_ratio"), m.get("interest_coverage")
    div_y = m.get("div_yield")
    has_net_cash = bool(bal_sheet and bal_sheet.get("net_cash_b", 0) > 0)

    # Порог масштаба всегда проверяется в эквиваленте USD (> $2 млрд)
    cap_for_check = _first_not_none(mcap_usd_b, mcap_b)
    if mcap_usd_b is not None and sign != "$":
        cap_actual = f"~${mcap_usd_b:.2f} млрд"
    elif mcap_b is not None:
        cap_actual = f"{sign}{mcap_b:.2f} млрд"
    else:
        cap_actual = None
    cap_passed = (cap_for_check >= 2.0) if cap_for_check is not None else None

    # 1. Билл Акман (Pershing Square — Quality & FCF)
    if fcf_y is not None:
        ack_val_pass = fcf_y >= 5.0
        ack_val_act = f"{fcf_y:.2f}% (P/FCF {pfcf:.1f}x)" if pfcf else f"{fcf_y:.2f}%"
    elif pfcf is not None and pfcf > 0:
        ack_val_pass = pfcf <= 20.0
        ack_val_act = f"P/FCF {pfcf:.1f}x"
    elif fm is not None and fm <= 0:
        ack_val_pass = False
        ack_val_act = "Отриц. FCF"
    else:
        ack_val_pass, ack_val_act = None, None

    if fcf_ni is not None:
        fcf_ni_pass, fcf_ni_act = (fcf_ni >= 0.8), f"{fcf_ni:.2f}x"
    elif (nm is not None and nm <= 0) or (fm is not None and fm <= 0):
        fcf_ni_pass, fcf_ni_act = False, "Убыток / отриц. FCF"
    else:
        fcf_ni_pass, fcf_ni_act = None, None

    ackman_checks = [
        _chk("Капитализация", "> $2 млрд", cap_actual, cap_passed),
        _chk("FCF Yield / P/FCF", "> 5% (P/FCF < 20x)", ack_val_act, ack_val_pass),
        _chk("Конверсия FCF / Прибыль", "> 0.80", fcf_ni_act, fcf_ni_pass),
        _chk("Операционная маржа", "> 15%", f"{om:.1f}%" if om is not None else None, (om >= 15.0) if om is not None else None),
        _chk("Отдача на капитал (ROIC)", "> 15%", f"{roic:.1f}%" if roic is not None else None, (roic >= 15.0) if roic is not None else None),
        _chk("Долг / EBITDA", "< 4.0x", f"{d_ebitda:.2f}x" if d_ebitda is not None else ("Чистый кэш" if has_net_cash else None), (d_ebitda < 4.0) if d_ebitda is not None else (True if has_net_cash else None)),
        _chk("Предсказуемость бизнеса", "Прибыль и FCF > 0 все годы", pred_actual, predictable),
    ]

    # 2. Уоррен Баффетт (Berkshire — Moat & Compounder)
    buf_debt_pass = True if has_net_cash else ((de < 0.8) if de is not None else None)
    buf_debt_act = f"Чистый кэш (D/E {de:.2f}x)" if (has_net_cash and de is not None) else ("Чистый кэш" if has_net_cash else (f"{de:.2f}x" if de is not None else None))
    buf_sh_pass = (share_chg["yoy_pct"] <= 1.0) if (share_chg and share_chg.get("yoy_pct") is not None) else None
    buf_sh_act = f"{share_chg['yoy_pct']:+.2f}% г/г" if (share_chg and share_chg.get("yoy_pct") is not None) else None

    buffett_checks = [
        _chk("Рентабельность ROE", "> 15%", f"{roe:.1f}%" if roe is not None else None, (roe >= 15.0) if roe is not None else None),
        _chk("Отдача на капитал (ROIC)", "> 15%", f"{roic:.1f}%" if roic is not None else None, (roic >= 15.0) if roic is not None else None),
        _chk("Валовая маржа (Moat)", "> 40%", f"{gm:.1f}%" if gm is not None else None, (gm >= 40.0) if gm is not None else None),
        _chk("Чистая маржа", "> 15%", f"{nm:.1f}%" if nm is not None else None, (nm >= 15.0) if nm is not None else None),
        _chk("Консервативный долг", "D/E < 0.8x или Чистый кэш", buf_debt_act, buf_debt_pass),
        _chk("Покрытие процентов", "> 10x", f"{ic:.1f}x" if ic is not None else None, (ic >= 10.0) if ic is not None else None),
        _chk("Нет размытия акций", "≤ +1% в год", buf_sh_act, buf_sh_pass),
    ]

    # 3. Питер Линч (Fidelity — GARP: рост по разумной цене)
    lynch_pe = fpe if (fpe and fpe > 0) else pe
    lynch_pe_lbl = f"F.P/E {fpe:.1f}x" if (fpe and fpe > 0) else (f"P/E {pe:.1f}x" if pe else None)
    fcf_pos_pass = (fm > 0) if fm is not None else ((fcf_y > 0) if fcf_y is not None else None)
    fcf_pos_act = f"FCF Margin {fm:.1f}%" if fm is not None else (f"FCF Yield {fcf_y:.2f}%" if fcf_y is not None else None)

    lynch_checks = [
        _chk("PEG Ratio", "< 1.20", f"{peg:.2f}" if peg is not None else None, (0 < peg <= 1.2) if peg is not None else None),
        _chk("Рост выручки (YoY)", "> 12%", f"{rg:+.1f}%" if rg is not None else None, (rg >= 12.0) if rg is not None else None),
        _chk("Оценка (Forward P/E)", "< 30x", lynch_pe_lbl, (0 < lynch_pe <= 30.0) if lynch_pe is not None else None),
        _chk("Долг / Капитал (D/E)", "< 0.8x", f"{de:.2f}x" if de is not None else None, (de < 0.8) if de is not None else None),
        _chk("Ликвидность (Current Ratio)", "> 1.2x", f"{cr:.2f}x" if cr is not None else None, (cr >= 1.2) if cr is not None else None),
        _chk("Положительный FCF", "> 0%", fcf_pos_act, fcf_pos_pass),
    ]

    # 4. Бенджамин Грэм (Defensive Value — классическая стоимость)
    if pe and pe > 0 and pb and pb > 0:
        graham_num = round(pe * pb, 1)
        graham_pb_pass = (pb <= 1.5) or (graham_num <= 22.5)
        graham_pb_act = f"P/B {pb:.2f}x (P/E×P/B = {graham_num})"
    elif pb is not None:
        graham_pb_pass = pb <= 1.5
        graham_pb_act = f"P/B {pb:.2f}x"
    else:
        graham_pb_pass, graham_pb_act = None, None

    graham_checks = [
        _chk("Крупный масштаб", "> $2 млрд", cap_actual, cap_passed),
        _chk("Низкий P/E (TTM)", "< 15x", f"{pe:.1f}x" if pe is not None else None, (0 < pe <= 15.0) if pe is not None else None),
        _chk("P/B или число Грэма", "P/B < 1.5x или P/E×P/B < 22.5", graham_pb_act, graham_pb_pass),
        _chk("Ликвидность (Current Ratio)", "> 1.5x", f"{cr:.2f}x" if cr is not None else None, (cr >= 1.5) if cr is not None else None),
        _chk("Стабильная прибыль", "В плюсе все 3-4 года", prof_actual, all_profitable),
        _chk("Выплата дивидендов", "> 0%", f"{div_y:.2f}%" if div_y is not None else None, (div_y > 0) if div_y is not None else None),
    ]

    screens = [
        _pack("ackman", "Билл Акман", "Quality & FCF", "Концентрированный отбор зрелых бизнесов-монополистов с высоким свободным денежным потоком и предсказуемой прибылью.", ackman_checks),
        _pack("buffett", "Уоррен Баффетт", "Moat & Compounder", "Поиск компаний с сильным экономическим рвом (Moat), высокой рентабельностью капитала и консервативным балансом.", buffett_checks),
        _pack("lynch", "Питер Линч", "GARP · Рост по цене", "Стратегия «рост по разумной цене»: быстрорастущие компании с низким PEG и здоровым балансом.", lynch_checks),
        _pack("graham", "Бенджамин Грэм", "Defensive Value", "Классический защитный отбор недооценённых акций с запасом прочности по мультипликаторам и дивидендам.", graham_checks),
    ]
    return {"applicable": True, "note": None, "screens": screens}


def _build_flags(m: dict, scores: dict, earnings: list, tech: dict | None, bal_sheet: dict | None, share_chg: dict | None) -> list[dict]:
    pros: list[dict] = []
    cons: list[dict] = []

    rg, gm, fcf_m = m.get("rev_growth"), m.get("gross_margin"), m.get("fcf_margin")
    roic, roe = m.get("roic"), m.get("roe")
    de, cr, peg, beta = m.get("debt_to_equity"), m.get("current_ratio"), m.get("peg"), m.get("beta")
    bench_pe = scores.get("sector_pe_benchmark", 18.0)
    eff_pe = m.get("forward_pe") if (m.get("forward_pe") and m["forward_pe"] > 0) else m.get("pe")

    if rg is not None and rg >= 20:
        extra = f" при валовой марже {gm}%" if gm and gm >= 45 else ""
        pros.append({"type": "green", "text": f"Сильный рост выручки (+{rg}% YoY){extra}: бизнес активно расширяется."})
    elif rg is not None and rg >= 10:
        extra = f" при валовой марже {gm}%" if gm and gm >= 40 else ""
        pros.append({"type": "green", "text": f"Уверенный рост выручки (+{rg}% YoY){extra}: устойчивый спрос на продукты."})
    elif rg is not None and rg < 0:
        cons.append({"type": "red", "text": f"Выручка сокращается ({rg}% YoY). Важно проверить причины спада продаж."})

    if roic is not None and roic >= 18:
        pros.append({"type": "green", "text": f"Высокая отдача на капитал (ROIC {roic}%): компания эффективно реинвестирует прибыль."})
    elif roe is not None and roe < 0:
        cons.append({"type": "red", "text": f"Отрицательная рентабельность капитала (ROE {roe}%): бизнес убыточен по итогам последних 12 месяцев."})

    if fcf_m is not None and fcf_m >= 18:
        pros.append({"type": "green", "text": f"Высокая генерация живых денег (FCF Margin {fcf_m}%): бизнес стабильно конвертирует выручку в кэш."})

    if bal_sheet and bal_sheet.get("net_cash_b", 0) > 0:
        pros.append({"type": "green", "text": f"Чистый кэш на балансе: денежная подушка ({bal_sheet['cash_b']} млрд) полностью покрывает весь долг ({bal_sheet['debt_b']} млрд)."})
    elif de is not None and de >= 2.0:
        cons.append({"type": "red", "text": f"Высокая долговая нагрузка (Debt/Equity {de}x): повышенный риск при дорогих кредитах."})
    elif bal_sheet and bal_sheet.get("net_cash_b", 0) < -5 and de is not None and de >= 0.5:
        cons.append({"type": "yellow", "text": f"На балансе есть чистый долг ({abs(bal_sheet['net_cash_b'])} млрд, Debt/Equity {de}x): часть кэша уходит на обслуживание обязательств."})

    if cr is not None and cr < 1.1:
        cons.append({"type": "yellow", "text": f"Низкая краткосрочная ликвидность (Current Ratio {cr}x): оборотные активы впритык покрывают годовые обязательства."})

    if share_chg and share_chg.get("tone") == "good":
        pros.append({"type": "green", "text": f"Компания выкупает собственные акции ({share_chg['yoy_pct']}% за год), увеличивая вашу долю в бизнесе."})
    elif share_chg and share_chg.get("tone") == "bad":
        cons.append({"type": "yellow", "text": f"Размытие акционеров: число акций выросло на +{share_chg['yoy_pct']}% за год."})

    if eff_pe and eff_pe > bench_pe * 1.55:
        cons.append({"type": "yellow", "text": f"Дорогая оценка ({eff_pe}x против ориентира сектора ~{bench_pe}x): рынок ждёт безупречных отчётов."})
    elif eff_pe and eff_pe > bench_pe * 1.25:
        cons.append({"type": "yellow", "text": f"Торгуется с премией к сектору ({eff_pe}x против ~{bench_pe}x): потенциал расширения мультипликатора ограничен."})
    elif eff_pe and eff_pe <= bench_pe * 0.75:
        pros.append({"type": "green", "text": f"Торгуется с дисконтом к сектору ({eff_pe}x против ~{bench_pe}x)."})

    if peg is not None and peg >= 2.2:
        cons.append({"type": "yellow", "text": f"Высокий PEG ({peg}): оценка акции заметно опережает темпы роста прибыли."})

    if len(earnings) >= 3:
        beats = sum(1 for e in earnings if e.get("surprise_pct") is not None and e["surprise_pct"] > 0)
        if beats == len(earnings):
            pros.append({"type": "green", "text": f"Компания побила прогнозы аналитиков по прибыли в {beats} последних кварталах подряд."})
        elif len(earnings) >= 4 and beats >= len(earnings) - 1:
            pros.append({"type": "green", "text": f"Стабильные отчёты: компания превзошла прогнозы Уолл-стрит по прибыли в {beats} из {len(earnings)} кварталов."})
        elif beats <= 1:
            cons.append({"type": "red", "text": "Компания регулярно не дотягивает до прогнозов Уолл-стрит по прибыли."})

    if beta is not None and beta >= 1.6:
        cons.append({"type": "yellow", "text": f"Высокая волатильность (Бета {beta}): акция реагирует на рынок значительно резче индекса."})

    if tech:
        rsi, trend = tech.get("rsi14"), tech.get("trend", "")
        if "Нисходящий" in trend:
            cons.append({"type": "red", "text": "Технически в нисходящем тренде (ниже SMA 50 и SMA 200): сохраняется риск давления на цену."})
        elif rsi is not None and rsi >= 72:
            cons.append({"type": "yellow", "text": f"Акция локально перекуплена (RSI {rsi}): повышен риск краткосрочного отката."})
        elif rsi is not None and rsi <= 30:
            cons.append({"type": "yellow", "text": f"Акция в зоне перепроданности (RSI {rsi}): возможен технический отскок."})

    selected = pros[:3] + cons[:3]
    if len(selected) < 6:
        selected.extend((pros[3:] + cons[3:])[: 6 - len(selected)])
    return selected[:6]


def _gemini_post(payload: dict) -> str | None:
    api_key = os.getenv("GEMINI_API_KEY", "").strip()
    if not api_key:
        return None
    model = os.getenv("GEMINI_MODEL", "gemini-2.5-flash-lite").strip() or "gemini-2.5-flash-lite"
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

    for attempt in range(2):
        try:
            resp = _get_http_session().post(
                url,
                headers={"Content-Type": "application/json", "x-goog-api-key": api_key},
                json=payload,
                timeout=10,
            )
            if resp.ok:
                text = resp.json().get("candidates", [{}])[0].get("content", {}).get("parts", [{}])[0].get("text", "").strip()
                return text or None
            logger.warning("[gemini] model=%s HTTP %s: %s", model, resp.status_code, (resp.text or "")[:200])
            if resp.status_code in (429, 500, 502, 503, 504) and attempt == 0:
                time.sleep(1.2)
                continue
            return None
        except Exception as e:
            logger.warning("[gemini] model=%s request error: %s", model, e)
            if attempt == 0:
                time.sleep(1.0)
                continue
            return None
    return None


def _generate_ai_profile(symbol: str, name: str, sector: str, summary_en: str | None = None) -> dict | None:
    if not os.getenv("GEMINI_API_KEY", "").strip():
        return None
    cache_key = f"ai_profile_v3:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=30 * 86400)
    if cached is not None:
        return cached

    context = f"Исходное описание компании (EN): {summary_en[:1600]}" if summary_en else ""
    prompt = (
        f"Ты финансовый аналитик. Составь карточку на русском языке для компании "
        f"{name} (тикер: {symbol}, сектор: {sector}). {context}\n"
        "Правило стиля: не используй длинное тире (em dash), пиши простым деловым языком с точками и двоеточиями.\n"
        "Верни строго JSON с четырьмя строковыми полями (без воды и без инвестиционных рекомендаций):\n"
        '{"business": "Суть бизнеса и главные источники выручки (1-2 предложения)", '
        '"moat": "Главное конкурентное преимущество / экономический ров (1-2 предложения)", '
        '"risks": "Ключевые риски для бизнеса (1-2 предложения)", '
        '"summary_ru": "Подробное, связное описание бизнеса, сегментов и географии на русском языке (4-6 законченных предложений)"}'
    )
    text = _gemini_post({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"temperature": 0.3, "maxOutputTokens": 1200, "responseMimeType": "application/json"},
    })
    if not text:
        return None
    try:
        parsed = json.loads(re.sub(r"^```(?:json)?\s*|\s*```$", "", text, flags=re.IGNORECASE).strip())
        if all(isinstance(parsed.get(k), str) and parsed[k].strip() for k in ("business", "moat", "risks")):
            profile = {
                "business": _clean_text(parsed["business"]),
                "moat": _clean_text(parsed["moat"]),
                "risks": _clean_text(parsed["risks"]),
                "summary_ru": _clean_text(parsed.get("summary_ru")) or None,
            }
            _cache_set(cache_key, profile)
            return profile
    except Exception as e:
        logger.warning("[gemini] JSON parse error for %s: %s", symbol, e)
    return None


def _translate_summary_ru(symbol: str, name: str, summary_en: str | None) -> str | None:
    if not os.getenv("GEMINI_API_KEY", "").strip() or not summary_en:
        return None
    cache_key = f"ai_desc_ru_v2:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=30 * 86400)
    if cached is not None:
        return cached

    prompt = (
        f"Переведи и адаптируй на грамотный деловой русский язык описание компании {name} ({symbol}). "
        "Сохрани все ключевые сегменты, продукты и географию. Не используй длинное тире. "
        "Верни только готовый текст из 4-6 законченных предложений без заголовков и вводных фраз:\n\n"
        f"{summary_en[:1600]}"
    )
    text = _gemini_post({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"temperature": 0.2, "maxOutputTokens": 900},
    })
    if text:
        cleaned = _clean_text(text)
        _cache_set(cache_key, cleaned)
        return cleaned
    return None


# ---------------- Главная функция анализа ----------------

def _compute_company(display_ticker: str) -> dict:
    t, market_notes = display_ticker, []
    if t.endswith("_KZ"):
        base = t[:-3]
        market_notes.append(f"Тикер {t} (KASE Global) проанализирован по базовому активу {base} в США.")
        t = base

    if t in KASE_LOCAL_DB:
        loc = KASE_LOCAL_DB[t]
        metrics = {
            "pe": loc["pe"], "forward_pe": None, "pb": loc["pb"], "p_fcf": None, "ps": None, "peg": None,
            "ev_b": None, "ev_ebitda": None, "ev_sales": None, "ev_fcf": None,
            "earnings_yield": round(100 / loc["pe"], 2) if loc["pe"] else None, "fcf_yield": None,
            "fcf_to_ni": None, "debt_to_ebitda": None,
            "roe": loc["roe"], "roic": None, "roa": None, "roce": None,
            "gross_margin": loc["gross_margin"], "op_margin": None, "ebitda_margin": None,
            "net_margin": loc["net_margin"], "fcf_margin": None, "rd_pct": None, "tax_rate_pct": None,
            "rev_growth": loc["rev_growth"], "debt_to_equity": loc["debt_to_equity"],
            "current_ratio": None, "interest_coverage": None, "div_yield": loc["div_yield"],
            "payout_ratio": 0.0 if loc["div_yield"] == 0 else None,
            "fcf_payout_ratio": 0.0 if loc["div_yield"] == 0 else None,
            "buyback_yield": None, "shareholder_yield": loc["div_yield"], "beta": loc["beta"],
        }
        scores = _score_company(metrics, loc["sector"])
        as_of_lbl = loc.get("as_of") or "Отчётность KASE"
        return {
            "ticker": t, "name": loc["name"], "market": "KASE (Локальный рынок РК)",
            "sector": loc["sector"], "currency": "KZT", "currency_sign": "₸",
            "market_cap_b": None, "price": None, "change_pct": None,
            "market_note": f"Показаны базовые фундаментальные ориентиры ({as_of_lbl}). Котировки KASE в реальном времени не транслируются.",
            "report_period": as_of_lbl,
            "profile": {"business": loc["business"], "moat": loc["moat"], "risks": loc["risks"]},
            "company_profile": {
                "country": "Казахстан", "exchange": "KASE", "website": loc.get("website"),
                "ipo": None, "employees": None, "city": "Алматы / Астана", "executives": [], "summary_ru": None,
            },
            "splits": [], "share_stats": None, "news": [],
            "flags": _build_flags(metrics, scores, [], None, None, None),
            "scores": scores, "health_scores": {}, "super_investors": None, "fair_value": None, "metrics": metrics,
            "annual_history": [], "cashflow_history": [], "balance_history": [],
            "balance_sheet": None, "share_change": None,
            "reverse_dcf": _calc_reverse_dcf(loc["pe"], currency="KZT"),
            "analyst": None, "price_targets": None, "financial_forecast": None,
            "earnings": [], "next_earnings": None, "insiders": None, "peers": [], "technicals": None,
            "updated_at": as_of_lbl,
        }

    override_name = override_sector = fin_curr_hint = None
    if t in KASE_DUAL_MAP:
        mapped_t, override_name, override_sector, fin_curr_hint = KASE_DUAL_MAP[t]
        if mapped_t != t:
            market_notes.append(f"Бумага {t} (KASE) проанализирована через международный листинг {mapped_t} в USD.")
        t = mapped_t

    is_foreign = _is_foreign_ticker(t)
    yf_sym, fh_sym, fv_sym, sa_sym = _provider_symbols(t, is_foreign)
    market_label = "Международный рынок" if is_foreign else "США (NYSE / NASDAQ)"
    trade_curr_hint = next((curr for sfx, curr in EXCHANGE_CURRENCY.items() if yf_sym.endswith(sfx)), "USD")

    # Фаза 1: параллельная загрузка всех независимых источников
    profile_fh, quote, fh_metrics, fv, sa = {}, {}, {}, {}, {}
    e_resp = rec_resp = None
    insiders = next_earnings = None
    peers, news = [], []

    with ThreadPoolExecutor(max_workers=8) as pool:
        f_hist = pool.submit(_fetch_yf_history, yf_sym)
        f_deep = pool.submit(_fetch_yf_deep_financials, yf_sym, is_foreign, trade_curr_hint, fin_curr_hint)

        if not is_foreign:
            f_fv = pool.submit(_fetch_finviz_snapshot, fv_sym)
            f_quote = pool.submit(_finnhub_get, "/quote", {"symbol": fh_sym}, 300)
            f_prof = pool.submit(_finnhub_get, "/stock/profile2", {"symbol": fh_sym}, 86400)
            f_metr = pool.submit(_finnhub_get, "/stock/metric", {"symbol": fh_sym, "metric": "all"}, 43200)
            f_earn = pool.submit(_finnhub_get, "/stock/earnings", {"symbol": fh_sym}, 43200)
            f_rec = pool.submit(_finnhub_get, "/stock/recommendation", {"symbol": fh_sym}, 43200)
            f_ins = pool.submit(_fetch_insiders, fh_sym)
            f_ne = pool.submit(_fetch_next_earnings, fh_sym)
            f_peers = pool.submit(_fetch_peers_comparison, fh_sym)
            f_news = pool.submit(_fetch_company_news, fh_sym)

            fv = f_fv.result() or {}
            quote = f_quote.result() or {}
            profile_fh = f_prof.result() or {}
            m_resp = f_metr.result() or {}
            fh_metrics = m_resp.get("metric", {}) if isinstance(m_resp, dict) else {}
            e_resp = f_earn.result()
            rec_resp = f_rec.result()
            insiders = f_ins.result()
            next_earnings = f_ne.result()
            peers = f_peers.result() or []
            news = f_news.result() or []

        hist_df = f_hist.result()
        deep = f_deep.result() or {}

    # Фаза 2: резервный StockAnalysis только если не хватило блоков для US-бумаг
    if not is_foreign:
        need_sa = (
            not deep.get("price_targets")
            or not deep.get("financial_forecast")
            or not (deep.get("company_info") or {}).get("executives")
            or (len(deep.get("share_stats") or {}) < 2 and len(fv.get("share_stats") or {}) < 2)
        )
        if need_sa:
            sa = _fetch_stockanalysis_extra(sa_sym, last_fy=deep.get("last_fy")) or {}

    price_scale = 0.01 if deep.get("price_in_pence") else 1.0
    tech = _calc_technicals(hist_df, price_scale=price_scale)

    earnings = []
    if isinstance(e_resp, list):
        sorted_e = sorted([it for it in e_resp if isinstance(it, dict)], key=lambda x: str(x.get("period") or ""), reverse=True)
        earnings = [
            {
                "period": it.get("period"),
                "actual": _safe_num(it.get("actual"), 2),
                "estimate": _safe_num(it.get("estimate"), 2),
                "surprise_pct": _safe_num(it.get("surprisePercent"), 1),
            }
            for it in sorted_e[:4]
        ]

    analyst = None
    if isinstance(rec_resp, list) and rec_resp:
        lr = rec_resp[0]
        sb, b, h, s, ss = int(lr.get("strongBuy", 0)), int(lr.get("buy", 0)), int(lr.get("hold", 0)), int(lr.get("sell", 0)), int(lr.get("strongSell", 0))
        tot_r = sb + b + h + s + ss
        rating_lbl = "Нейтрально"
        if tot_r > 0:
            sr_val = (sb * 5 + b * 4 + h * 3 + s * 2 + ss) / tot_r
            rating_lbl = "Strong Buy" if sr_val >= 4.3 else ("Buy" if sr_val >= 3.6 else ("Hold" if sr_val >= 2.6 else "Sell"))
        analyst = {"buy": sb + b, "hold": h, "sell": s + ss, "rating": rating_lbl, "period": lr.get("period")}

    price = _safe_num(quote.get("c"), 2) if (quote.get("c") and float(quote.get("c")) > 0) else tech.get("price")
    change_pct = _safe_num(quote.get("dp"), 2) if quote.get("dp") is not None else tech.get("change_pct")
    if price is None:
        raise ValueError(f"Не удалось найти котировки для тикера «{display_ticker}». Проверьте написание (для Европы нужен суффикс, например ASML.AS или SAP.DE).")

    # Валюта торгов (всегда для цены, капитализации и таргетов) vs валюта отчётности
    trade_curr = "USD" if not is_foreign else str(deep.get("trade_currency") or trade_curr_hint or "USD").upper()
    fin_curr = str(
        fin_curr_hint
        or deep.get("financial_currency")
        or (profile_fh.get("currency") if profile_fh.get("currency") else None)
        or trade_curr
    ).upper()
    if fin_curr == "RMB":
        fin_curr = "CNY"

    sign = CURRENCY_SIGN.get(trade_curr, trade_curr + " ")
    sector = override_sector or profile_fh.get("finnhubIndustry") or deep.get("yf_sector") or "Other"
    name = override_name or profile_fh.get("name") or deep.get("yf_name") or t
    is_financial = any(k in sector.lower() for k in ("bank", "financ", "insur"))

    mcap_b = round(float(profile_fh["marketCapitalization"]) / 1000, 2) if profile_fh.get("marketCapitalization") else deep.get("market_cap_b")

    # Кросс-валютная конвертация отчётности в валюту торгов (ADR / GDR fix)
    fx_fin_to_trade = 1.0
    fx_ok = True
    if fin_curr != trade_curr:
        fx_rate = _get_fx_rate(fin_curr, trade_curr)
        if fx_rate and fx_rate > 0:
            fx_fin_to_trade = fx_rate
            inv_r = round(1.0 / fx_rate, 2) if fx_rate < 1 else round(fx_rate, 3)
            rate_str = f"1 {trade_curr} ≈ {inv_r} {fin_curr}" if fx_rate < 1 else f"1 {fin_curr} ≈ {inv_r} {trade_curr}"
            market_notes.append(f"Отчётность компании ({fin_curr}) пересчитана в {trade_curr} ({rate_str}) для точного сравнения с ценой акций.")
        else:
            fx_ok = False
            market_notes.append(f"Отчётность компании публикуется в {fin_curr}, торги идут в {trade_curr}: часть рыночных мультипликаторов взята напрямую у провайдера.")

    # Конвертируем абсолютные суммы в trade_curr, чтобы все таблицы и графики совпадали со знаком валюты
    def _scale_b(val):
        return round(float(val) * fx_fin_to_trade, 2) if val is not None else None

    annual_history = []
    for row in deep.get("annual_history", []):
        r = dict(row)
        if fx_ok:
            r["revenue_b"] = _scale_b(r.get("revenue_b"))
            r["op_income_b"] = _scale_b(r.get("op_income_b"))
            r["net_income_b"] = _scale_b(r.get("net_income_b"))
        else:
            for k in ("revenue_b", "op_income_b", "net_income_b"):
                if r.get(k) is not None:
                    r[k] = round(float(r[k]), 2)
        annual_history.append(r)

    cf_hist = []
    for row in deep.get("cashflow_history", []):
        r = dict(row)
        for k in ("ocf_b", "capex_b", "fcf_b"):
            r[k] = _scale_b(r.get(k)) if fx_ok else (round(float(r[k]), 2) if r.get(k) is not None else None)
        cf_hist.append(r)

    bal_hist = []
    for row in deep.get("balance_history", []):
        r = dict(row)
        for k in ("cash_b", "debt_b", "net_cash_b"):
            r[k] = _scale_b(r.get(k)) if fx_ok else (round(float(r[k]), 2) if r.get(k) is not None else None)
        bal_hist.append(r)

    bal_sheet = None
    if deep.get("balance_sheet"):
        bs = dict(deep["balance_sheet"])
        for k in ("cash_b", "debt_b", "net_cash_b", "working_capital_b", "equity_b"):
            bs[k] = _scale_b(bs.get(k)) if fx_ok else (round(float(bs[k]), 2) if bs.get(k) is not None else None)
        bal_sheet = bs

    # Кросс-валютный расчёт рыночных мультипликаторов и Altman Z
    raw_s = deep.get("_raw_stmt") or {}
    mcap_raw = (mcap_b * 1e9) if (mcap_b and mcap_b > 0) else raw_s.get("mcap_raw")
    calc_m: dict = {}
    altman_z = None

    if fx_ok and mcap_raw and mcap_raw > 0:
        s_rev = raw_s["rev_0"] * fx_fin_to_trade if raw_s.get("rev_0") is not None else None
        s_ebit = raw_s["ebit_0"] * fx_fin_to_trade if raw_s.get("ebit_0") is not None else None
        s_ebitda = raw_s["ebitda_0"] * fx_fin_to_trade if raw_s.get("ebitda_0") is not None else None
        s_ni = raw_s["ni_0"] * fx_fin_to_trade if raw_s.get("ni_0") is not None else None
        s_fcf = raw_s["fcf_0"] * fx_fin_to_trade if raw_s.get("fcf_0") is not None else None
        s_eq = raw_s["equity_0"] * fx_fin_to_trade if raw_s.get("equity_0") is not None else None
        s_debt = raw_s["debt_0"] * fx_fin_to_trade if raw_s.get("debt_0") is not None else None
        s_cash = raw_s["cash_0"] * fx_fin_to_trade if raw_s.get("cash_0") is not None else None
        s_ca = raw_s["curr_a_0"] * fx_fin_to_trade if raw_s.get("curr_a_0") is not None else None
        s_cl = raw_s["curr_l_0"] * fx_fin_to_trade if raw_s.get("curr_l_0") is not None else None
        s_assets = raw_s["assets_0"] * fx_fin_to_trade if raw_s.get("assets_0") is not None else None
        s_liab = raw_s["liab_0"] * fx_fin_to_trade if raw_s.get("liab_0") is not None else None
        s_ret = raw_s["ret_earn_0"] * fx_fin_to_trade if raw_s.get("ret_earn_0") is not None else None

        ev_raw = mcap_raw + (s_debt or 0.0) - (s_cash or 0.0)
        calc_m["ev_b"] = round(ev_raw / 1e9, 2)
        if s_ni and s_ni > 0:
            calc_m["pe"] = round(mcap_raw / s_ni, 1)
            calc_m["earnings_yield"] = round((s_ni / mcap_raw) * 100, 2)
        if s_fcf and s_fcf > 0:
            calc_m["p_fcf"] = round(mcap_raw / s_fcf, 1)
            calc_m["fcf_yield"] = round((s_fcf / mcap_raw) * 100, 2)
            if ev_raw > 0:
                calc_m["ev_fcf"] = round(ev_raw / s_fcf, 1)
        if s_rev and s_rev > 0:
            calc_m["ps"] = round(mcap_raw / s_rev, 2)
            if ev_raw > 0:
                calc_m["ev_sales"] = round(ev_raw / s_rev, 2)
        if s_ebitda and s_ebitda > 0 and ev_raw > 0:
            calc_m["ev_ebitda"] = round(ev_raw / s_ebitda, 1)
        if s_eq and s_eq > 0:
            calc_m["pb"] = round(mcap_raw / s_eq, 2)

        if (
            not is_financial and s_assets and s_assets > 0 and s_liab and s_liab > 0
            and s_ca is not None and s_cl is not None and s_ret is not None
            and s_ebit is not None and s_rev is not None
        ):
            z = (
                1.2 * ((s_ca - s_cl) / s_assets) + 1.4 * (s_ret / s_assets)
                + 3.3 * (s_ebit / s_assets) + 0.6 * (mcap_raw / s_liab) + 1.0 * (s_rev / s_assets)
            )
            if -20 <= z <= 100:
                z_r = round(z, 2)
                altman_z = {
                    "score": z_r,
                    "zone": "Безопасная зона" if z_r >= 2.99 else ("Серая зона" if z_r >= 1.81 else "Зона риска"),
                    "tone": "good" if z_r >= 2.99 else ("mid" if z_r >= 1.81 else "bad"),
                }

    # Прогнозы выручки и EPS
    fin_fc = {}
    for k, v in (deep.get("financial_forecast") or {}).items():
        if not v:
            continue
        item = dict(v)
        # Выручка из Yahoo earningsTrend приходит в валюте отчётности
        if k.startswith("rev_") and fx_ok and fin_curr != trade_curr and item.get("avg_b") is not None:
            item["avg_b"] = _scale_b(item["avg_b"])
        elif item.get("avg_b") is not None:
            item["avg_b"] = round(float(item["avg_b"]), 2)
        fin_fc[k] = item

    for k, v in (sa.get("financial_forecast") or {}).items():
        if k not in fin_fc and v:
            fin_fc[k] = v
    if "eps_next_y" not in fin_fc and fv.get("eps_next_y"):
        fin_fc["eps_next_y"] = fv["eps_next_y"]
    if "eps_curr_y" not in fin_fc and fin_fc.get("eps_next_y"):
        nxt_e = fin_fc["eps_next_y"]
        nxt_avg, nxt_gr = nxt_e.get("avg"), nxt_e.get("growth_pct")
        if nxt_avg and nxt_gr is not None and (1 + nxt_gr / 100.0) > 0.2:
            fin_fc["eps_curr_y"] = {"avg": round(nxt_avg / (1 + nxt_gr / 100.0), 2), "growth_pct": fv.get("eps_this_y_growth")}

    pt_raw = deep.get("price_targets") or sa.get("price_targets")
    if not pt_raw and fv.get("target_price"):
        pt_raw = {"low": None, "mean": fv["target_price"], "median": fv["target_price"], "high": None}

    # Собираем метрики без ложного затирания нулей (через _first_not_none)
    pe_val = _safe_num(_first_not_none(calc_m.get("pe"), fv.get("pe"), fh_metrics.get("peBasicExclExtraTTM"), fh_metrics.get("peTTM")), 1)
    eps_next = (fin_fc.get("eps_next_y") or {}).get("avg")
    fpe_calc = round(price / eps_next, 1) if (fin_curr == trade_curr and price > 0 and eps_next and eps_next > 0) else None
    fpe_val = _safe_num(_first_not_none(fv.get("forward_pe"), deep.get("info_forward_pe"), fh_metrics.get("forwardPE"), fpe_calc), 1)

    eps_gr_5y = _safe_num(_first_not_none(fh_metrics.get("epsGrowth5Y"), fh_metrics.get("epsGrowth3Y")), 1)
    eps_gr_next = (fin_fc.get("eps_next_y") or {}).get("growth_pct")
    peg_calc = None
    if fpe_val and fpe_val > 0:
        if eps_gr_5y and 2 < eps_gr_5y <= 120:
            peg_calc = round(fpe_val / eps_gr_5y, 2)
        elif eps_gr_next and 2 < eps_gr_next <= 120:
            peg_calc = round(fpe_val / eps_gr_next, 2)
    peg_val = _safe_num(_first_not_none(fv.get("peg"), deep.get("info_peg"), fh_metrics.get("forwardPEG"), peg_calc, fh_metrics.get("pegTTM")), 2)

    if deep.get("has_fcf") and not deep.get("fcf_positive"):
        pfcf_val = fcf_yield = ev_fcf_val = None
    else:
        pfcf_val = _safe_num(_first_not_none(calc_m.get("p_fcf"), fv.get("p_fcf"), fh_metrics.get("pfcfShareTTM")), 1)
        fcf_yield = _first_not_none(calc_m.get("fcf_yield"), round(100 / pfcf_val, 2) if pfcf_val and pfcf_val > 0 else None)
        ev_fcf_val = _safe_num(_first_not_none(calc_m.get("ev_fcf"), fh_metrics.get("currentEv/freeCashFlowTTM")), 1)

    earn_yield = _first_not_none(calc_m.get("earnings_yield"), round(100 / pe_val, 2) if pe_val and pe_val > 0 else None)

    div_yield = _first_not_none(
        fv.get("div_yield"),
        deep.get("info_div_yield"),
        _safe_num(fh_metrics.get("currentDividendYieldTTM"), 2),
        _safe_num(fh_metrics.get("dividendYieldIndicatedAnnual"), 2),
    )
    if div_yield is None and not deep.get("div_paid"):
        div_yield = 0.0

    payout_ratio, fcf_payout_ratio = deep.get("payout_ratio"), deep.get("fcf_payout_ratio")
    if div_yield == 0.0:
        payout_ratio = 0.0 if payout_ratio is None else payout_ratio
        fcf_payout_ratio = 0.0 if fcf_payout_ratio is None else fcf_payout_ratio

    buyback_yield = deep.get("buyback_yield")
    shareholder_yield = round((div_yield or 0.0) + buyback_yield, 2) if buyback_yield is not None else div_yield

    share_stats = dict(deep.get("share_stats") or {})
    for src in (fv.get("share_stats") or {}, sa.get("share_stats") or {}):
        for k, v in src.items():
            if k not in share_stats or share_stats[k] is None:
                share_stats[k] = v
    if not share_stats.get("float_m") and profile_fh.get("floatingShare"):
        fl_fh = _safe_num(profile_fh.get("floatingShare"), 2)
        if fl_fh and fl_fh > 0:
            share_stats["float_m"] = fl_fh

    ttm_rev_yoy = _safe_num(_first_not_none(deep.get("ttm_rev_growth_yoy"), fh_metrics.get("revenueGrowthTTMYoy"), deep.get("q_rev_growth_yoy")), 1)
    rev_growth_val = _first_not_none(ttm_rev_yoy, _safe_num(deep.get("rev_growth"), 1))
    for row in annual_history:
        if row.get("year") == "TTM":
            row["rev_growth_pct"] = ttm_rev_yoy

    ev_b_val = _first_not_none(
        calc_m.get("ev_b"),
        round(float(fh_metrics["enterpriseValue"]) / 1000, 2) if (fin_curr == trade_curr and fh_metrics.get("enterpriseValue")) else None,
    )

    metrics = {
        "pe": pe_val,
        "forward_pe": fpe_val,
        "pb": _safe_num(_first_not_none(calc_m.get("pb"), fh_metrics.get("pb"), fh_metrics.get("pbQuarterly"), fh_metrics.get("pbAnnual")), 2),
        "p_fcf": pfcf_val,
        "ps": _safe_num(_first_not_none(calc_m.get("ps"), fh_metrics.get("psTTM")), 2),
        "peg": peg_val,
        "ev_b": ev_b_val,
        "ev_ebitda": _safe_num(_first_not_none(calc_m.get("ev_ebitda"), fh_metrics.get("evEbitdaTTM")), 1),
        "ev_sales": _safe_num(_first_not_none(calc_m.get("ev_sales"), fh_metrics.get("evRevenueTTM")), 2),
        "ev_fcf": ev_fcf_val,
        "earnings_yield": earn_yield,
        "fcf_yield": fcf_yield,
        "fcf_to_ni": deep.get("fcf_to_ni"),
        "debt_to_ebitda": deep.get("debt_to_ebitda"),
        "roe": _safe_num(_first_not_none(deep.get("roe"), fh_metrics.get("roeTTM")), 1),
        "roic": _safe_num(_first_not_none(deep.get("roic"), fh_metrics.get("roiTTM")), 1),
        "roa": _safe_num(_first_not_none(deep.get("roa"), fh_metrics.get("roaTTM")), 1),
        "roce": deep.get("roce"),
        "gross_margin": _safe_num(_first_not_none(deep.get("gross_margin"), fh_metrics.get("grossMarginTTM")), 1),
        "op_margin": _safe_num(_first_not_none(deep.get("op_margin"), fh_metrics.get("operatingMarginTTM")), 1),
        "ebitda_margin": deep.get("ebitda_margin"),
        "net_margin": _safe_num(_first_not_none(deep.get("net_margin"), fh_metrics.get("netProfitMarginTTM")), 1),
        "fcf_margin": _safe_num(deep.get("fcf_margin"), 1),
        "rd_pct": deep.get("rd_pct"),
        "tax_rate_pct": deep.get("tax_rate_pct"),
        "rev_growth": rev_growth_val,
        "debt_to_equity": _safe_num(_first_not_none(deep.get("debt_to_equity"), fh_metrics.get("totalDebt/totalEquityQuarterly")), 2),
        "current_ratio": _safe_num(_first_not_none(deep.get("current_ratio"), fh_metrics.get("currentRatioQuarterly")), 2),
        "interest_coverage": deep.get("interest_coverage"),
        "div_yield": div_yield,
        "payout_ratio": payout_ratio,
        "fcf_payout_ratio": fcf_payout_ratio,
        "buyback_yield": buyback_yield,
        "shareholder_yield": shareholder_yield,
        "beta": _safe_num(_first_not_none(fv.get("beta"), fh_metrics.get("beta"), deep.get("info_beta")), 2),
    }

    health_scores = {}
    if deep.get("piotroski") and not is_financial:
        health_scores["piotroski"] = deep["piotroski"]
    if altman_z and not is_financial:
        health_scores["altman_z"] = altman_z
    if metrics.get("interest_coverage") is not None and not is_financial:
        health_scores["interest_coverage"] = metrics["interest_coverage"]

    pt = None
    if pt_raw and pt_raw.get("mean") and price > 0:
        pt = {
            **pt_raw,
            "upside_mean_pct": round(((pt_raw["mean"] / price) - 1) * 100, 1),
            "upside_low_pct": round(((pt_raw["low"] / price) - 1) * 100, 1) if pt_raw.get("low") else None,
            "upside_high_pct": round(((pt_raw["high"] / price) - 1) * 100, 1) if pt_raw.get("high") else None,
        }

    yf_info = dict(deep.get("company_info") or {})
    for k, v in (sa.get("company_info") or {}).items():
        if not yf_info.get(k) and v:
            yf_info[k] = v
    if not yf_info.get("employees") and fv.get("employees"):
        yf_info["employees"] = fv["employees"]

    # Эквивалент капитализации в USD для критерия масштаба (> $2 млрд) у супер-инвесторов
    mcap_usd_b = mcap_b
    if mcap_b is not None and trade_curr != "USD":
        fx_to_usd = _get_fx_rate(trade_curr, "USD")
        mcap_usd_b = round(mcap_b * fx_to_usd, 2) if fx_to_usd else None

    share_chg = deep.get("share_change")
    scores = _score_company(metrics, sector, fin_fc if fin_fc else None, health_scores, bal_sheet)
    super_investors = _calc_superinvestor_screens(
        metrics, mcap_b, mcap_usd_b, annual_history, cf_hist, bal_sheet, share_chg, is_financial, sign=sign
    )
    rev_dcf = _calc_reverse_dcf(
        metrics.get("pe"), metrics.get("forward_pe"),
        op_margin=metrics.get("op_margin"), net_margin=metrics.get("net_margin"),
        currency=trade_curr,
    )
    flags = _build_flags(metrics, scores, earnings, tech if tech else None, bal_sheet, share_chg)

    curated_profile = COMPANY_PROFILES.get(t) or COMPANY_PROFILES.get(display_ticker)
    summary_ru = None
    if not curated_profile:
        ai_prof = _generate_ai_profile(t, name, sector, yf_info.get("summary_en"))
        if ai_prof:
            summary_ru = ai_prof.get("summary_ru")
            curated_profile = {"business": ai_prof["business"], "moat": ai_prof["moat"], "risks": ai_prof["risks"]}
    if not summary_ru and yf_info.get("summary_en"):
        summary_ru = _translate_summary_ru(t, name, yf_info.get("summary_en"))

    company_profile = {
        "country": yf_info.get("country") or profile_fh.get("country"),
        "city": yf_info.get("city"),
        "exchange": profile_fh.get("exchange") or deep.get("yf_exchange") or market_label,
        "ipo": profile_fh.get("ipo"),
        "website": yf_info.get("website") or profile_fh.get("weburl"),
        "employees": yf_info.get("employees"),
        "executives": yf_info.get("executives", []),
        "summary_ru": summary_ru,
    }

    return {
        "ticker": display_ticker, "resolved_ticker": t, "name": name, "market": market_label,
        "sector": sector, "currency": trade_curr, "financial_currency": fin_curr, "currency_sign": sign,
        "market_cap_b": mcap_b, "price": price, "change_pct": change_pct,
        "market_note": " ".join(market_notes) if market_notes else None,
        "report_period": deep.get("report_period", "TTM"), "profile": curated_profile,
        "company_profile": company_profile, "splits": deep.get("splits", []),
        "share_stats": share_stats if share_stats else None, "news": news, "flags": flags,
        "scores": scores, "health_scores": health_scores, "super_investors": super_investors,
        "fair_value": None, "metrics": metrics,
        "annual_history": annual_history, "cashflow_history": cf_hist,
        "balance_history": bal_hist, "balance_sheet": bal_sheet,
        "share_change": share_chg, "reverse_dcf": rev_dcf, "analyst": analyst, "price_targets": pt,
        "financial_forecast": fin_fc if fin_fc else None, "earnings": earnings,
        "next_earnings": next_earnings, "insiders": insiders, "peers": peers,
        "technicals": tech if tech else None,
        "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
    }


def _is_partial_result(res: dict) -> bool:
    if not isinstance(res, dict) or res.get("market") != "США (NYSE / NASDAQ)":
        return False
    return not (res.get("price_targets") and len(res.get("share_stats") or {}) >= 2)


def analyze_company(raw_ticker: str) -> dict:
    display_ticker = raw_ticker.strip().upper()
    if not display_ticker:
        raise ValueError("Введите тикер компании.")

    _maybe_cleanup_cache()

    full_key = f"full_res_v12:{display_ticker}"
    cached = _cache_get(full_key, FULL_RESULT_TTL_SEC)
    if cached is not None and not (_is_partial_result(cached) and _cache_age(full_key) > PARTIAL_FULL_TTL_SEC):
        return cached

    with _HEAVY_SEM:
        cached = _cache_get(full_key, FULL_RESULT_TTL_SEC)
        if cached is not None and not (_is_partial_result(cached) and _cache_age(full_key) > PARTIAL_FULL_TTL_SEC):
            return cached
        try:
            result = _compute_company(display_ticker)
            _cache_set(full_key, result)
            return result
        finally:
            gc.collect()


if __name__ == "__main__":
    for sym in ("AAPL", "KSPI"):
        res = analyze_company(sym)
        print(
            "OK:", sym, "|", res["name"], "|", res["currency_sign"], res["price"],
            "| PE:", res["metrics"]["pe"], "| Cap:", res["market_cap_b"],
            "| Note:", res["market_note"],
        )
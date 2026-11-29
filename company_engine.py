from datetime import datetime, timezone
import json
import os
from pathlib import Path
import sqlite3
import time
import warnings

import numpy as np
import pandas as pd
import requests
import yfinance as yf

warnings.filterwarnings("ignore")

DB_PATH = Path(__file__).resolve().parent / "cache.db"

# Валюта по суффиксу биржи
EXCHANGE_CURRENCY = {
    ".L": "GBP",
    ".IL": "USD",
    ".DE": "EUR",
    ".PA": "EUR",
    ".AS": "EUR",
    ".MI": "EUR",
    ".MC": "EUR",
    ".SW": "CHF",
    ".HK": "HKD",
    ".T": "JPY",
}

CURRENCY_SIGN = {
    "USD": "$",
    "EUR": "€",
    "GBP": "£",
    "CHF": "CHF ",
    "KZT": "₸",
    "HKD": "HK$",
}

# Средний ориентир P/E по секторам для адекватной оценки «дёшево / дорого»
SECTOR_PE_BENCHMARK = {
    "Technology": 28.0,
    "Communication Services": 22.0,
    "Consumer Cyclical": 22.0,
    "Consumer Defensive": 21.0,
    "Healthcare": 22.0,
    "Financial Services": 14.0,
    "Energy": 12.0,
    "Industrials": 20.0,
    "Utilities": 18.0,
    "Basic Materials": 16.0,
    "Real Estate": 24.0,
}

# Автоматический маппинг бумаг РК с двойным листингом
KASE_DUAL_MAP = {
    "HSBK": ("HSBK.IL", "Halyk Bank (GDR / KASE)", "Financial Services"),
    "KZAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy"),
    "KAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy"),
    "AIRA": ("AIRA.IL", "Air Astana (GDR / AIX)", "Industrials"),
    "KSPI": ("KSPI", "Kaspi.kz (NASDAQ / KASE)", "Financial Services"),
}

# База фундаментала для локальных голубых фишек KASE (без зарубежного листинга)
KASE_LOCAL_DB = {
    "KMGZ": {
        "name": "КазМунайГаз (KASE)",
        "sector": "Energy",
        "currency": "KZT",
        "pe": 8.2,
        "pb": 0.85,
        "roe": 11.4,
        "net_margin": 12.8,
        "gross_margin": 29.5,
        "rev_growth": 7.5,
        "debt_to_equity": 0.42,
        "div_yield": 3.8,
        "beta": 0.85,
        "desc": "Национальная нефтегазовая компания Казахстана (добыча, транспортировка, переработка).",
    },
    "CCBN": {
        "name": "Банк ЦентрКредит (KASE)",
        "sector": "Financial Services",
        "currency": "KZT",
        "pe": 4.1,
        "pb": 1.15,
        "roe": 31.0,
        "net_margin": 28.5,
        "gross_margin": None,
        "rev_growth": 24.0,
        "debt_to_equity": None,
        "div_yield": 0.0,
        "beta": 1.10,
        "desc": "Один из крупнейших универсальных банков Казахстана с фокусом на МСБ и розницу.",
    },
    "KCEL": {
        "name": "Kcell (KASE)",
        "sector": "Communication Services",
        "currency": "KZT",
        "pe": 14.5,
        "pb": 3.2,
        "roe": 21.5,
        "net_margin": 14.2,
        "gross_margin": 42.0,
        "rev_growth": 8.8,
        "debt_to_equity": 0.95,
        "div_yield": 0.0,
        "beta": 0.90,
        "desc": "Один из ведущих мобильных операторов РК, активно инвестирующий в инфраструктуру 5G.",
    },
    "KZTK": {
        "name": "Казахтелеком (KASE)",
        "sector": "Communication Services",
        "currency": "KZT",
        "pe": 6.8,
        "pb": 0.95,
        "roe": 15.2,
        "net_margin": 16.5,
        "gross_margin": 45.0,
        "rev_growth": 6.4,
        "debt_to_equity": 0.58,
        "div_yield": 7.5,
        "beta": 0.80,
        "desc": "Крупнейший телеком-оператор Казахстана (фиксированная связь, интернет, облачные сервисы).",
    },
    "KEGC": {
        "name": "KEGOC (KASE)",
        "sector": "Utilities",
        "currency": "KZT",
        "pe": 8.9,
        "pb": 0.72,
        "roe": 8.5,
        "net_margin": 18.0,
        "gross_margin": 31.0,
        "rev_growth": 11.2,
        "debt_to_equity": 0.35,
        "div_yield": 9.2,
        "beta": 0.65,
        "desc": "Системный оператор единой электроэнергетической системы РК, стабильный дивидендный профиль.",
    },
    "KZTO": {
        "name": "КазТрансОйл (KASE)",
        "sector": "Energy",
        "currency": "KZT",
        "pe": 7.4,
        "pb": 0.48,
        "roe": 6.4,
        "net_margin": 12.0,
        "gross_margin": 22.0,
        "rev_growth": 5.5,
        "debt_to_equity": 0.12,
        "div_yield": 8.4,
        "beta": 0.75,
        "desc": "Национальный оператор магистральных нефтепроводов Казахстана с минимальным долгом.",
    },
}


# ---------------- SQLite кэш с гибким TTL ----------------

def _get_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.execute("PRAGMA journal_mode=WAL;")
    return conn


def init_db() -> None:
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


def _cache_get(key: str, ttl_sec: int):
    with _get_conn() as conn:
        row = conn.execute(
            "SELECT updated_ts, payload FROM kv_cache WHERE cache_key = ?",
            (key,),
        ).fetchone()
    if not row:
        return None
    ts, payload = row
    if (time.time() - ts) <= ttl_sec:
        return json.loads(payload)
    return None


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


# ---------------- Внешние источники данных ----------------

def _finnhub_get(endpoint: str, params: dict, ttl_sec: int) -> dict | list | None:
    api_key = os.getenv("FINNHUB_API_KEY", "").strip()
    if not api_key:
        return None

    cache_key = f"fh:{endpoint}:{json.dumps(params, sort_keys=True)}"
    cached = _cache_get(cache_key, ttl_sec)
    if cached is not None:
        return cached

    try:
        full_params = {**params, "token": api_key}
        resp = requests.get(f"https://finnhub.io/api/v1{endpoint}", params=full_params, timeout=6)
        if resp.ok:
            data = resp.json()
            if data:
                _cache_set(cache_key, data)
            return data
    except Exception:
        pass
    return None


def _fetch_yf_history(symbol: str) -> pd.DataFrame:
    cache_key = f"yf_hist:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=7200)  # 2 часа
    if cached is not None:
        df = pd.DataFrame(cached)
        df.index = pd.to_datetime(df.index)
        return df

    raw = yf.download(symbol, period="2y", auto_adjust=True, progress=False, threads=False)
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


def _fetch_yf_statements_metrics(symbol: str) -> dict:
    """Резервный расчёт фундаментала напрямую из фин. отчётов (для Европы и без ключа Finnhub)."""
    cache_key = f"yf_stmt:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=43200)  # 12 часов
    if cached is not None:
        return cached

    out = {}
    try:
        tk = yf.Ticker(symbol)
        # Пробуем аккуратно прочитать fast_info (он почти не ловит 401)
        try:
            fi = tk.fast_info
            if fi:
                if fi.get("marketCap"):
                    out["market_cap_b"] = round(float(fi["marketCap"]) / 1e9, 2)
                if fi.get("currency"):
                    out["currency"] = str(fi["currency"]).upper()
        except Exception:
            pass

        # Прямые таблицы отчётности
        inc = tk.income_stmt
        bal = tk.balance_sheet
        cf = tk.cashflow

        def _val(df, keys, col=0):
            if df is None or df.empty or col >= df.shape[1]:
                return None
            for k in keys:
                if k in df.index:
                    v = df.loc[k].iloc[col]
                    if pd.notna(v):
                        return float(v)
            return None

        rev_0 = _val(inc, ["Total Revenue", "Operating Revenue"], 0)
        rev_1 = _val(inc, ["Total Revenue", "Operating Revenue"], 1)
        gross_0 = _val(inc, ["Gross Profit"], 0)
        ebit_0 = _val(inc, ["Operating Income", "EBIT"], 0)
        ni_0 = _val(inc, ["Net Income", "Net Income Common Stockholders"], 0)

        if rev_0 and rev_0 > 0:
            if gross_0 is not None:
                out["gross_margin"] = round((gross_0 / rev_0) * 100, 1)
            if ebit_0 is not None:
                out["op_margin"] = round((ebit_0 / rev_0) * 100, 1)
            if ni_0 is not None:
                out["net_margin"] = round((ni_0 / rev_0) * 100, 1)
            if rev_1 and rev_1 > 0:
                out["rev_growth"] = round(((rev_0 / rev_1) - 1) * 100, 1)

        equity = _val(bal, ["Stockholders Equity", "Total Equity Gross Minority Interest"], 0)
        debt = _val(bal, ["Total Debt"], 0)
        cash = _val(bal, ["Cash And Cash Equivalents", "Cash Cash Equivalents And Short Term Investments"], 0)
        curr_a = _val(bal, ["Current Assets"], 0)
        curr_l = _val(bal, ["Current Liabilities"], 0)

        if equity and equity > 0:
            if ni_0 is not None:
                out["roe"] = round((ni_0 / equity) * 100, 1)
            if debt is not None:
                out["debt_to_equity"] = round(debt / equity, 2)
        if curr_a and curr_l and curr_l > 0:
            out["current_ratio"] = round(curr_a / curr_l, 2)
        if cash is not None:
            out["cash_b"] = round(cash / 1e9, 2)
        if debt is not None:
            out["debt_b"] = round(debt / 1e9, 2)

        fcf = _val(cf, ["Free Cash Flow"], 0)
        if fcf is not None and rev_0 and rev_0 > 0:
            out["fcf_margin"] = round((fcf / rev_0) * 100, 1)
        if out.get("market_cap_b") and ni_0 and ni_0 > 0:
            out["pe"] = round((out["market_cap_b"] * 1e9) / ni_0, 1)
        if out.get("market_cap_b") and fcf and fcf > 0:
            out["p_fcf"] = round((out["market_cap_b"] * 1e9) / fcf, 1)
    except Exception:
        pass

    if out:
        _cache_set(cache_key, out)
    return out


# ---------------- Математика: Теханализ, Reverse DCF, Скоринг ----------------

def _calc_technicals(df: pd.DataFrame) -> dict:
    if df is None or len(df) < 30:
        return {}

    close = df["Close"].astype(float)
    price = float(close.iloc[-1])
    prev = float(close.iloc[-2]) if len(close) >= 2 else price
    chg_pct = ((price / prev) - 1) * 100 if prev > 0 else 0.0

    last_252 = df.tail(252)
    high_52w = float(last_252["High"].max()) if "High" in last_252 else float(last_252["Close"].max())
    low_52w = float(last_252["Low"].min()) if "Low" in last_252 else float(last_252["Close"].min())
    pos_52w = ((price - low_52w) / (high_52w - low_52w) * 100) if high_52w > low_52w else 50.0

    sma50 = float(close.rolling(50).mean().iloc[-1]) if len(close) >= 50 else None
    sma200 = float(close.rolling(200).mean().iloc[-1]) if len(close) >= 200 else None

    # RSI (14)
    delta = close.diff()
    gain = delta.clip(lower=0).rolling(14).mean()
    loss = (-delta.clip(upper=0)).rolling(14).mean()
    rs = gain / loss.replace(0, np.nan)
    rsi_series = 100 - (100 / (1 + rs))
    rsi14 = float(rsi_series.iloc[-1]) if pd.notna(rsi_series.iloc[-1]) else 50.0

    # MACD (12, 26, 9)
    ema12 = close.ewm(span=12, adjust=False).mean()
    ema26 = close.ewm(span=26, adjust=False).mean()
    macd_line = ema12 - ema26
    signal_line = macd_line.ewm(span=9, adjust=False).mean()
    macd_val = float(macd_line.iloc[-1])
    sig_val = float(signal_line.iloc[-1])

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

    if rsi14 >= 70:
        rsi_tag = "Перекуплена (риск отката)"
    elif rsi14 <= 30:
        rsi_tag = "Перепродана (зона отскока)"
    else:
        rsi_tag = "Нейтральная зона"

    macd_tag = "Бычий импульс" if macd_val > sig_val else "Медвежий импульс"

    return {
        "price": round(price, 2),
        "change_pct": round(chg_pct, 2),
        "high_52w": round(high_52w, 2),
        "low_52w": round(low_52w, 2),
        "pos_52w_pct": round(float(np.clip(pos_52w, 0, 100)), 1),
        "sma50": round(sma50, 2) if sma50 else None,
        "sma200": round(sma200, 2) if sma200 else None,
        "rsi14": round(rsi14, 1),
        "rsi_tag": rsi_tag,
        "trend": trend,
        "macd_tag": macd_tag,
    }


def _calc_reverse_dcf(pe_ratio: float | None, discount_rate: float = 0.10, terminal_g: float = 0.03) -> dict | None:
    """Вычисляет, какой среднегодовой рост прибыли на 5 лет рынок уже заложил в текущий P/E."""
    if not pe_ratio or pe_ratio <= 0 or pe_ratio > 200:
        return None

    def implied_pe(g: float) -> float:
        pv = 0.0
        cf = 1.0
        for t in range(1, 6):
            cf *= (1 + g)
            pv += cf / ((1 + discount_rate) ** t)
        terminal_val = (cf * (1 + terminal_g)) / (discount_rate - terminal_g)
        pv += terminal_val / ((1 + discount_rate) ** 5)
        return pv

    lo, hi = -0.15, 0.60
    for _ in range(40):
        mid = (lo + hi) / 2
        if implied_pe(mid) < pe_ratio:
            lo = mid
        else:
            hi = mid

    implied_g_pct = round(((lo + hi) / 2) * 100, 1)
    if implied_g_pct >= 22:
        comment = "Рынок закладывает очень агрессивный рост — любое замедление может вызвать резкую коррекцию."
    elif implied_g_pct >= 12:
        comment = "Ожидания рынка повышенные: компании нужно стабильно расти быстрее рынка."
    elif implied_g_pct >= 5:
        comment = "Умеренные и реалистичные ожидания роста, заложенные в цену."
    else:
        comment = "Рынок оценивает компанию осторожно и почти не закладывает бурный рост."

    return {"implied_growth_5y_pct": implied_g_pct, "comment": comment}


def _safe_num(val, digits=1):
    if val is None or (isinstance(val, float) and (np.isnan(val) or np.isinf(val))):
        return None
    return round(float(val), digits)


def _score_company(m: dict, sector: str) -> dict:
    bench_pe = SECTOR_PE_BENCHMARK.get(sector, 20.0)

    # 1. Оценка (Valuation)
    val_score = 5.5
    pe = m.get("pe")
    if pe and pe > 0:
        ratio = pe / bench_pe
        if ratio <= 0.70:
            val_score = 9.0
        elif ratio <= 0.95:
            val_score = 7.5
        elif ratio <= 1.25:
            val_score = 6.0
        elif ratio <= 1.70:
            val_score = 4.0
        else:
            val_score = 2.5

    # 2. Рост (Growth)
    gr_score = 5.0
    rg = m.get("rev_growth")
    if rg is not None:
        if rg >= 25:
            gr_score = 9.5
        elif rg >= 15:
            gr_score = 8.0
        elif rg >= 8:
            gr_score = 6.5
        elif rg >= 2:
            gr_score = 5.0
        else:
            gr_score = 3.0

    # 3. Качество (Quality / Margins + ROE)
    q_pts = []
    if m.get("roe") is not None:
        roe = m["roe"]
        q_pts.append(9.5 if roe >= 25 else 8.0 if roe >= 15 else 6.0 if roe >= 8 else 3.5)
    if m.get("net_margin") is not None:
        nm = m["net_margin"]
        q_pts.append(9.5 if nm >= 22 else 7.5 if nm >= 12 else 5.5 if nm >= 5 else 3.0)
    qual_score = round(float(np.mean(q_pts)), 1) if q_pts else 5.5

    # 4. Финансовое здоровье (Health)
    h_pts = []
    if m.get("debt_to_equity") is not None:
        de = m["debt_to_equity"]
        h_pts.append(9.0 if de <= 0.4 else 7.5 if de <= 1.0 else 5.0 if de <= 2.0 else 2.5)
    if m.get("current_ratio") is not None:
        cr = m["current_ratio"]
        h_pts.append(9.0 if cr >= 1.8 else 7.0 if cr >= 1.2 else 4.0)
    health_score = round(float(np.mean(h_pts)), 1) if h_pts else 6.0

    total = round((val_score + gr_score + qual_score + health_score) / 4, 1)
    return {
        "valuation": round(val_score, 1),
        "growth": round(gr_score, 1),
        "quality": round(qual_score, 1),
        "health": round(health_score, 1),
        "total": total,
        "sector_pe_benchmark": bench_pe,
    }


# ---------------- Главная функция анализа ----------------

def analyze_company(raw_ticker: str) -> dict:
    t = raw_ticker.strip().upper()
    if not t:
        raise ValueError("Введите тикер компании.")

    market_note = None
    display_ticker = t

    # 1. KASE Global (например NVDA_KZ -> NVDA)
    if t.endswith("_KZ"):
        base = t[:-3]
        market_note = f"Тикер {t} (KASE Global) проанализирован по базовому активу {base} в США."
        t = base

    # 2. Локальные бумаги KASE без зарубежного листинга
    if t in KASE_LOCAL_DB:
        loc = KASE_LOCAL_DB[t]
        metrics = {
            "pe": loc["pe"],
            "forward_pe": None,
            "pb": loc["pb"],
            "p_fcf": None,
            "roe": loc["roe"],
            "gross_margin": loc["gross_margin"],
            "op_margin": None,
            "net_margin": loc["net_margin"],
            "fcf_margin": None,
            "rev_growth": loc["rev_growth"],
            "debt_to_equity": loc["debt_to_equity"],
            "current_ratio": None,
            "div_yield": loc["div_yield"],
            "beta": loc["beta"],
        }
        scores = _score_company(metrics, loc["sector"])
        return {
            "ticker": t,
            "name": loc["name"],
            "market": "KASE (Локальный рынок РК)",
            "sector": loc["sector"],
            "currency": "KZT",
            "currency_sign": "₸",
            "market_cap_b": None,
            "price": None,
            "change_pct": None,
            "market_note": loc["desc"] + " Показаны актуальные базовые мультипликаторы отчётности KASE.",
            "scores": scores,
            "metrics": metrics,
            "reverse_dcf": _calc_reverse_dcf(loc["pe"]),
            "analyst": None,
            "earnings": [],
            "technicals": None,
            "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        }

    # 3. Двойной листинг РК (HSBK -> HSBK.IL, KZAP -> KAP.IL и т.д.)
    override_name = None
    override_sector = None
    if t in KASE_DUAL_MAP:
        mapped_t, override_name, override_sector = KASE_DUAL_MAP[t]
        if mapped_t != t:
            market_note = f"Бумага {t} (KASE) проанализирована через международный листинг {mapped_t} в USD."
        t = mapped_t

    is_europe = any(t.endswith(sfx) for sfx in EXCHANGE_CURRENCY)
    market_label = "Европа / Глобальный рынок" if is_europe else "США (NYSE / NASDAQ)"
    currency = next((curr for sfx, curr in EXCHANGE_CURRENCY.items() if t.endswith(sfx)), "USD")

    # 4. Скачиваем историю для теханализа и 52W (работает для США, Европы и GDR)
    hist_df = _fetch_yf_history(t)
    tech = _calc_technicals(hist_df)

    # 5. Загружаем актуальные данные: Finnhub (для США) + резерв из отчётности
    profile = {}
    quote = {}
    fh_metrics = {}
    earnings = []
    analyst = None

    if not is_europe:
        quote = _finnhub_get("/quote", {"symbol": t}, ttl_sec=60) or {}
        profile = _finnhub_get("/stock/profile2", {"symbol": t}, ttl_sec=86400) or {}
        m_resp = _finnhub_get("/stock/metric", {"symbol": t, "metric": "all"}, ttl_sec=43200) or {}
        fh_metrics = m_resp.get("metric", {}) if isinstance(m_resp, dict) else {}

        # Отчёты (последние 4 квартала)
        e_resp = _finnhub_get("/stock/earnings", {"symbol": t}, ttl_sec=43200)
        if isinstance(e_resp, list):
            for item in e_resp[:4]:
                earnings.append({
                    "period": item.get("period"),
                    "actual": _safe_num(item.get("actual"), 2),
                    "estimate": _safe_num(item.get("estimate"), 2),
                    "surprise_pct": _safe_num(item.get("surprisePercent"), 1),
                })

        # Консенсус аналитиков
        rec_resp = _finnhub_get("/stock/recommendation", {"symbol": t}, ttl_sec=43200)
        if isinstance(rec_resp, list) and rec_resp:
            latest_rec = rec_resp[0]
            analyst = {
                "buy": int(latest_rec.get("strongBuy", 0)) + int(latest_rec.get("buy", 0)),
                "hold": int(latest_rec.get("hold", 0)),
                "sell": int(latest_rec.get("sell", 0)) + int(latest_rec.get("strongSell", 0)),
                "period": latest_rec.get("period"),
            }

    # Если это Европа или Finnhub ключ ещё не задан — подтягиваем фундамент напрямую из фин. отчётов
    stmt = _fetch_yf_statements_metrics(t) if (is_europe or not fh_metrics) else {}

    price = _safe_num(quote.get("c"), 2) if quote.get("c") else tech.get("price")
    change_pct = _safe_num(quote.get("dp"), 2) if quote.get("dp") is not None else tech.get("change_pct")

    if price is None:
        raise ValueError(f"Не удалось найти котировки для тикера «{display_ticker}». Проверьте написание (для Европы нужен суффикс, например ASML.AS или SAP.DE).")

    currency = str(profile.get("currency") or stmt.get("currency") or currency).upper()
    sector = override_sector or profile.get("finnhubIndustry") or "Technology"
    name = override_name or profile.get("name") or t
    mcap_b = (
        round(float(profile["marketCapitalization"]) / 1000, 2)
        if profile.get("marketCapitalization")
        else stmt.get("market_cap_b")
    )

    metrics = {
        "pe": _safe_num(fh_metrics.get("peBasicExclExtraTTM") or fh_metrics.get("peTTM") or stmt.get("pe"), 1),
        "forward_pe": _safe_num(fh_metrics.get("forwardPE"), 1),
        "pb": _safe_num(fh_metrics.get("pbAnnual") or fh_metrics.get("pbQuarterly"), 2),
        "p_fcf": _safe_num(fh_metrics.get("pfcfShareTTM") or stmt.get("p_fcf"), 1),
        "roe": _safe_num(fh_metrics.get("roeTTM") or stmt.get("roe"), 1),
        "gross_margin": _safe_num(fh_metrics.get("grossMarginTTM") or stmt.get("gross_margin"), 1),
        "op_margin": _safe_num(fh_metrics.get("operatingMarginTTM") or stmt.get("op_margin"), 1),
        "net_margin": _safe_num(fh_metrics.get("netProfitMarginTTM") or stmt.get("net_margin"), 1),
        "fcf_margin": _safe_num(stmt.get("fcf_margin"), 1),
        "rev_growth": _safe_num(fh_metrics.get("revenueGrowthTTMYoy") or stmt.get("rev_growth"), 1),
        "debt_to_equity": _safe_num(fh_metrics.get("totalDebt/totalEquityQuarterly") or stmt.get("debt_to_equity"), 2),
        "current_ratio": _safe_num(fh_metrics.get("currentRatioQuarterly") or stmt.get("current_ratio"), 2),
        "div_yield": _safe_num(fh_metrics.get("dividendYieldIndicatedAnnual"), 2),
        "beta": _safe_num(fh_metrics.get("beta"), 2),
    }

    scores = _score_company(metrics, sector)
    rev_dcf = _calc_reverse_dcf(metrics.get("pe"))

    return {
        "ticker": display_ticker,
        "resolved_ticker": t,
        "name": name,
        "market": market_label,
        "sector": sector,
        "currency": currency,
        "currency_sign": CURRENCY_SIGN.get(currency, currency + " "),
        "market_cap_b": mcap_b,
        "price": price,
        "change_pct": change_pct,
        "market_note": market_note,
        "scores": scores,
        "metrics": metrics,
        "reverse_dcf": rev_dcf,
        "analyst": analyst,
        "earnings": earnings,
        "technicals": tech if tech else None,
        "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
    }


if __name__ == "__main__":
    # Тест сразу по всем трём рынкам: США, Европа и KASE
    for test_ticker in ["NVDA", "ASML.AS", "KMGZ"]:
        print(f"\n================ {test_ticker} ================")
        try:
            res = analyze_company(test_ticker)
            print(f"{res['name']} | Рынок: {res['market']} | Цена: {res['currency_sign']}{res['price']}")
            print("Скоринг (1-10):", res["scores"])
            print("Метрики:", res["metrics"])
            if res["reverse_dcf"]:
                print("Reverse DCF:", res["reverse_dcf"])
            if res["technicals"]:
                print("Теханализ:", res["technicals"]["trend"], "| RSI:", res["technicals"]["rsi14"])
        except Exception as e:
            print("Ошибка:", e)
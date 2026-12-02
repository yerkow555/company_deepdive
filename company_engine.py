from datetime import datetime, timedelta, timezone
import gc
import json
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

warnings.filterwarnings("ignore")

DB_PATH = Path(__file__).resolve().parent / "cache.db"

# Ограничитель одновременных тяжёлых расчётов (защита от 502 / Out of Memory на 512 МБ)
_HEAVY_SEM = threading.Semaphore(2)
FULL_RESULT_TTL_SEC = 300  # 5 минут кэш готового ответа по тикеру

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
    ".TO": "CAD",
    ".AX": "AUD",
    ".KS": "KRW",
    ".TW": "TWD",
}

CURRENCY_SIGN = {
    "USD": "$",
    "EUR": "€",
    "GBP": "£",
    "CHF": "CHF ",
    "KZT": "₸",
    "HKD": "HK$",
    "CAD": "C$",
    "AUD": "A$",
    "JPY": "¥",
}

SECTOR_PE_BENCHMARK = {
    "Technology": 28.0,
    "Semiconductors": 30.0,
    "Software": 32.0,
    "Communication Services": 22.0,
    "Media": 20.0,
    "Telecommunication": 15.0,
    "Consumer Cyclical": 22.0,
    "Retail": 22.0,
    "Automobiles": 18.0,
    "Consumer Defensive": 21.0,
    "Consumer Products": 21.0,
    "Food Products": 20.0,
    "Beverages": 22.0,
    "Healthcare": 22.0,
    "Health Care": 22.0,
    "Pharmaceuticals": 19.0,
    "Biotechnology": 25.0,
    "Financial Services": 14.0,
    "Banking": 12.0,
    "Insurance": 13.0,
    "Energy": 12.0,
    "Oil & Gas": 12.0,
    "Industrials": 20.0,
    "Aerospace & Defense": 22.0,
    "Utilities": 18.0,
    "Basic Materials": 16.0,
    "Metals & Mining": 14.0,
    "Real Estate": 24.0,
}

KASE_DUAL_MAP = {
    "HSBK": ("HSBK.IL", "Halyk Bank (GDR / KASE)", "Banking"),
    "KZAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy"),
    "KAP": ("KAP.IL", "Казатомпром (GDR / KASE)", "Energy"),
    "AIRA": ("AIRA.IL", "Air Astana (GDR / AIX)", "Industrials"),
    "KSPI": ("KSPI", "Kaspi.kz (NASDAQ / KASE)", "Financial Services"),
}

COMPANY_PROFILES = {
    "NVDA": {
        "business": "Мировой лидер в разработке графических процессоров (GPU) и сетевой инфраструктуры для дата-центров, ИИ-кластеров и игр. Главный драйвер прибыли — сегмент Data Center.",
        "moat": "Программная экосистема CUDA и связка «железо + софт». Миллионы разработчиков и облачных платформ завязаны на стандарты NVIDIA, что делает переход на аналоги дорогим и долгим.",
        "risks": "Высокая зависимость от капзатрат 4–5 техгигантов (Microsoft, Meta, Google, Amazon), разработка ими собственных ИИ-чипов и геополитическая концентрация производства на тайваньской TSMC.",
    },
    "AAPL": {
        "business": "Создаёт смартфоны iPhone, компьютеры Mac, носимую электронику и высокомаржинальную экосистему сервисов (App Store, iCloud, Apple Pay, подписки).",
        "moat": "Закрытая экосистема с огромными издержками переключения и премиальным брендом: более 2 млрд активных устройств генерируют стабильный поток сервисной выручки.",
        "risks": "Замедление цикла обновления смартфонов, антимонопольное давление регуляторов на App Store в США/ЕС и производственная зависимость от Китая.",
    },
    "MSFT": {
        "business": "Корпоративный софт (Windows, Office 365, LinkedIn), облачная платформа Azure и ИИ-решения Copilot для бизнеса по всему миру.",
        "moat": "Глубокая интеграция в рабочие процессы корпораций (высочайшие издержки переключения) + дуополия/олигополия в глобальных облачных вычислениях.",
        "risks": "Огромные капитальные затраты на ИИ-инфраструктуру (давление на свободный денежный поток) и жёсткая конкуренция в облаке с AWS и Google Cloud.",
    },
    "AMZN": {
        "business": "Крупнейший e-commerce в США и Европе, облачный лидер AWS (главный источник операционной прибыли) и быстрорастущий рекламный бизнес.",
        "moat": "Непревзойдённая логистическая сеть (доставка Prime), эффект масштаба и доминирование AWS в корпоративной облачной инфраструктуре.",
        "risks": "Низкая маржинальность розничной доставки, рост конкуренции со стороны китайских маркетплейсов и капиталоёмкая гонка в ИИ-дата-центрах.",
    },
    "GOOGL": {
        "business": "Поисковая система Google, видеохостинг YouTube, ОС Android, облако Google Cloud и проекты в области ИИ и беспилотников (Waymo).",
        "moat": "Фактическая монополия в мировом поиске и цифровой рекламе, сетевой эффект YouTube и собственные ИИ-чипы (TPU).",
        "risks": "Антимонопольные иски Минюста США и потенциальная трансформация привычного поиска под влиянием генеративных ИИ-ассистентов.",
    },
    "META": {
        "business": "Владеет соцсетями и мессенджерами Facebook, Instagram, WhatsApp и Threads; более 95% выручки получает от таргетированной рекламы.",
        "moat": "Глобальный сетевой эффект (более 3 млрд ежедневных пользователей) и мощные ИИ-алгоритмы таргетинга рекламы с высокой окупаемостью для бизнеса.",
        "risks": "Высокие убытки подразделения Reality Labs (VR/AR), огромные расходы на ИИ-серверы и регуляторные ограничения по приватности данных.",
    },
    "TSLA": {
        "business": "Производитель электромобилей, систем хранения энергии (Megapack) и разработчик программного обеспечения для автопилота (FSD) и робототехники.",
        "moat": "Сильный бренд, собственная сеть зарядок Supercharger, вертикальная интеграция производства и крупный массив дорожных данных для обучения FSD.",
        "risks": "Ценовые войны на рынке электромобилей (особенно против BYD), сжатие автомобильной маржи и высокая оценка, завязанная на будущий успех роботакси.",
    },
    "AVGO": {
        "business": "Проектирует специализированные чипы (кастомные ИИ-ускорители ASIC, сетевые контроллеры) и владеет крупным сегментом корпоративного софта (VMware).",
        "moat": "Ключевой партнёр техгигантов по созданию кастомных ИИ-чипов + высокая маржинальность и «липкость» корпоративного ПО VMware.",
        "risks": "Повышенный долг после крупных поглощений (M&A) и концентрация полупроводникового бизнеса на ограниченном круге гиперскейлеров.",
    },
    "AMD": {
        "business": "Разрабатывает серверные и потребительские процессоры (EPYC, Ryzen) и графические ускорители для дата-центров (линейка Instinct).",
        "moat": "Чиплетная архитектура процессоров, позволяющая отбирать долю серверного рынка у Intel, и статус главного альтернативного поставщика ИИ-GPU после NVIDIA.",
        "risks": "Жёсткое технологическое и программное отставание от экосистемы NVIDIA CUDA и цикличность рынка ПК и игровых консолей.",
    },
    "TSM": {
        "business": "Крупнейший в мире контрактный производитель полупроводников (Foundry): выпускает передовые чипы для Apple, NVIDIA, AMD, Broadcom и Qualcomm.",
        "moat": "Технологическая монополия на самые тонкие техпроцессы (3 нм / 2 нм) и колоссальные барьеры входа (стоимость одной фабрики превышает $20 млрд).",
        "risks": "Геополитический риск вокруг Тайваня и огромные постоянные капзатраты (CapEx) на строительство новых заводов в США, Японии и Европе.",
    },
    "PLTR": {
        "business": "Разработчик платформ анализа больших данных и корпоративного ИИ (Gotham для госструктур и обороны, Foundry/AIP для частного бизнеса).",
        "moat": "Долгосрочные контракты с оборонными ведомствами США и НАТО, высокий уровень допуска к секретным данным и глубокая интеграция в бизнес-процессы клиентов.",
        "risks": "Очень высокие рыночные мультипликаторы (заложен агрессивный рост) и зависимость от темпов коммерческого внедрения платформы AIP.",
    },
    "BRK-B": {
        "business": "Диверсифицированный конгломерат Уоррена Баффета: страхование (GEICO), железные дороги (BNSF), энергетика, промышленность и огромный портфель акций США.",
        "moat": "Дешёвый страховой «флоат» как источник капитала, репутация «покупателя последней инстанции» и гигантская денежная подушка в казначейских облигациях США.",
        "risks": "Огромный размер затрудняет поиск сделок, способных существенно ускорить рост, а также переходный период управления в эпоху после Баффета.",
    },
    "JPM": {
        "business": "Крупнейший банк США по активам: розничный банкинг, кредитные карты, корпоративное и инвестиционное банковское обслуживание, управление капиталом.",
        "moat": "Эффект масштаба, самая дешёвая депозитная база, статус системно значимого «тихого убежища» в кризисы и передовые инвестиции в финтех.",
        "risks": "Чувствительность к циклам снижения ставок ФРС (давление на чистую процентную маржу) и рост резервов при возможной рецессии в США.",
    },
    "LLY": {
        "business": "Фармацевтический гигант, мировой лидер в препаратах нового поколения против диабета и ожирения (Mounjaro, Zepbound), а также в онкологии и иммунологии.",
        "moat": "Сильнейшая патентная защита блокбастеров класса GLP-1, доказанная клиническая эффективность и масштабные производственные мощности.",
        "risks": "Высокая оценка акций, конкуренция с Novo Nordisk и новыми молекулами на рынке похудения, а также политическое давление на цены лекарств в США.",
    },
    "KO": {
        "business": "Крупнейший мировой производитель безалкогольных напитков (Coca-Cola, Sprite, Fanta, Costa Coffee и др.) по модели продажи концентратов ботлерам.",
        "moat": "Один из самых узнаваемых брендов планеты, глобальная дистрибуция в 200+ странах и способность перекладывать инфляцию на потребителя (pricing power).",
        "risks": "Ограниченный органический рост объёмов, тренд на здоровое питание (и влияние препаратов GLP-1) и валютные колебания за пределами США.",
    },
    "BABA": {
        "business": "Китайский гигант электронной коммерции (Taobao, Tmall, AliExpress), облачных вычислений (Alibaba Cloud) и логистики (Cainiao).",
        "moat": "Крупнейшая торговая инфраструктура Китая, сильный баланс с огромным объёмом кэша и лидерство в китайском облачном сегменте.",
        "risks": "Жёсткая ценовая конкуренция с PDD Holdings (Pinduoduo) и JD.com, замедление потребления в Китае и геополитические/регуляторные риски ADR.",
    },
    "NVO": {
        "business": "Датская фармацевтическая компания, пионер и один из двух мировых лидеров в лечении диабета и ожирения (бренды Ozempic и Wegovy).",
        "moat": "Многолетнее лидерство в эндокринологии, мощная патентная база и высокий глобальный спрос, превышающий текущее предложение.",
        "risks": "Обострение конкуренции с Eli Lilly, истечение части патентов в начале 2030-х и риск ценового регулирования в США.",
    },
    "ASML.AS": {
        "business": "Нидерландский производитель литографического оборудования, без которого невозможно выпускать современные микрочипы.",
        "moat": "100% мировая монополия на станки EUV-литографии: ни одна компания на планете не способна воспроизвести эту цепочку из тысяч оптических и лазерных компонентов.",
        "risks": "Экспортные ограничения США и Нидерландов на поставки и обслуживание оборудования в Китае, а также цикличность заказов от TSMC, Intel и Samsung.",
    },
    "SAP.DE": {
        "business": "Крупнейший европейский разработчик корпоративного ПО (ERP-системы для управления финансами, логистикой и персоналом крупных компаний).",
        "moat": "Чрезвычайно высокие издержки переключения: замена ERP-системы SAP в крупной корпорации стоит десятки миллионов и несёт операционные риски.",
        "risks": "Конкуренция в облачных решениях с Oracle, Workday и Salesforce и зависимость IT-бюджетов клиентов от состояния экономики Европы.",
    },
    "MC.PA": {
        "business": "Крупнейший мировой конгломерат индустрии роскоши (Louis Vuitton, Dior, Tiffany & Co., Moët & Chandon, Sephora — более 75 домов).",
        "moat": "Вековое наследие брендов, невозможное к копированию, контроль собственной розницы и высокая ценовая власть над состоятельной аудиторией.",
        "risks": "Зависимость от спроса потребителей в Китае и Европе и цикличность трат на предметы роскоши при замедлении мировой экономики.",
    },
    "KSPI": {
        "business": "Флагманская суперапп-экосистема Казахстана, объединяющая платежи, маркетплейс, финтех-кредитование и сервисы (e-Grocery, Travel, авто) + экспансия в Турцию (Hepsiburada).",
        "moat": "Фактический стандарт повседневной коммерции и платежей в РК: мощный сетевой эффект между миллионами покупателей и сотнями тысяч продавцов.",
        "risks": "Насыщение домашнего рынка Казахстана, валютный риск (выручка в тенге, листинг в USD), регуляторные изменения и риски интеграции бизнеса в Турции.",
    },
    "HSBK.IL": {
        "business": "Крупнейший универсальный коммерческий банк Казахстана (Народный Банк) с лидирующими позициями в корпоративном, розничном кредитовании и страховании.",
        "moat": "Крупнейшая и самая дешёвая база фондирования в стране, статус главного системно значимого банка РК и стабильно высокая рентабельность капитала (ROE).",
        "risks": "Валютный риск тенге для держателей GDR в USD, макроэкономическая зависимость от экономики РК и налоговые/регуляторные инициативы в банковском секторе.",
    },
    "KAP.IL": {
        "business": "Крупнейший в мире производитель природного урана (доля ~20%+ мирового первичного производства), работающий методом подземного скважинного выщелачивания.",
        "moat": "Самая низкая себестоимость добычи урана в мире и крупнейшая ресурсная база, дающие преимущество на любом этапе сырьевого цикла.",
        "risks": "Зависимость от спотовых и контрактных цен на уран, сложности с поставками серной кислоты, логистика экспорта и повышение ставок НДПИ в РК.",
    },
    "AIRA.IL": {
        "business": "Крупнейшая авиагруппа Центральной Азии (флагман Air Astana и лоукостер FlyArystan), обслуживающая внутренние и международные маршруты.",
        "moat": "Лидирующая доля на авиарынке Казахстана, выгодное географическое положение между Европой и Азией и высокий уровень сервиса.",
        "risks": "Высокая чувствительность к ценам на авиатопливо, валютные расходы (лизинг в USD при части выручки в KZT) и простои самолётов из-за обслуживания двигателей Pratt & Whitney.",
    },
}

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
        "website": "https://www.kmg.kz",
        "business": "Национальная вертикально интегрированная нефтегазовая компания РК: добыча (включая доли в ТШО, Кашагане, Карачаганаке), транспортировка и переработка.",
        "moat": "Эксклюзивный доступ к крупнейшим нефтегазовым проектам страны и контроль ключевых НПЗ и магистральной инфраструктуры.",
        "risks": "Зависимость от мировых цен на нефть Brent, стабильности экспортного маршрута КТК и социальных обязательств на внутреннем рынке ГСМ.",
    },
    "CCBN": {
        "name": "Банк ЦентрКредит (KASE)",
        "sector": "Banking",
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
        "website": "https://www.bcc.kz",
        "business": "Один из крупнейших универсальных частных банков Казахстана с сильным фокусом на МСБ, ипотеку, автокредитование и розничные сервисы.",
        "moat": "Высокая операционная эффективность, сильные позиции в сегменте МСБ и быстрый рост доли рынка за последние годы.",
        "risks": "Отсутствие регулярных дивидендов на простые акции в пользу капитализации прибыли и чувствительность к циклу базовой ставки НБ РК.",
    },
    "KCEL": {
        "name": "Kcell (KASE)",
        "sector": "Telecommunication",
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
        "website": "https://www.kcell.kz",
        "business": "Один из ведущих мобильных операторов Казахстана (бренды Kcell и activ), предоставляющий голосовую связь и мобильный интернет.",
        "moat": "Олигопольный рынок мобильной связи с высокими барьерами входа и крупной абонентской базой.",
        "risks": "Высокие капитальные затраты на развёртывание сети 5G (давление на долг и отсутствие дивидендов) и регулирование тарифов.",
    },
    "KZTK": {
        "name": "Казахтелеком (KASE)",
        "sector": "Telecommunication",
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
        "website": "https://telecom.kz",
        "business": "Крупнейший телеком-оператор РК: фиксированный широкополосный интернет, корпоративные каналы связи, дата-центры и мобильные активы.",
        "moat": "Монопольная магистральная волоконно-оптическая инфраструктура по всей территории Казахстана.",
        "risks": "Необходимость модернизации сетей, реструктуризация мобильного сегмента и зависимость дивидендной политики от решений мажоритария.",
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
        "website": "https://www.kegoc.kz",
        "business": "Системный оператор единой электроэнергетической системы Казахстана, отвечающий за передачу электроэнергии по высоковольтным сетям.",
        "moat": "Естественная государственная монополия на магистральные электросети с предсказуемой тарифной выручкой и регулярными дивидендами.",
        "risks": "Государственное регулирование тарифов и масштабные инвестпрограммы по обновлению и расширению энергосетей.",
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


# ---------------- Вспомогательные функции ----------------

def _safe_num(val, digits=1):
    if val is None or (isinstance(val, float) and (np.isnan(val) or np.isinf(val))):
        return None
    try:
        v = float(val)
        if math.isnan(v) or math.isinf(v):
            return None
        return round(v, digits)
    except Exception:
        return None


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


def _parse_abbrev_billions(s: str | None) -> float | None:
    if not s:
        return None
    txt = str(s).strip().upper().replace(",", "").replace("$", "")
    m = re.match(r"^(-?[\d.]+)\s*([TBMK])?$", txt)
    if not m:
        return None
    num = float(m.group(1))
    unit = m.group(2) or ""
    if unit == "T":
        return round(num * 1000.0, 2)
    if unit == "B":
        return round(num, 2)
    if unit == "M":
        return round(num / 1000.0, 2)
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


def _parse_stockanalysis_forecast(html: str) -> dict:
    """Извлекает целевые цены (Low/Avg/Median/High) и прогноз выручки/EPS со StockAnalysis."""
    res = {}

    # 1. Целевые цены из встроенного JS-объекта targets:{...}
    pt = {}
    m_obj = re.search(r'["\']?targets["\']?\s*:\s*\{([^}]{1,350})\}', html)
    if m_obj:
        blob = m_obj.group(1)
        for key_out, pat in [
            ("low", r'["\']?low["\']?\s*:\s*([\d.]+)'),
            ("mean", r'["\']?(?:average|mean)["\']?\s*:\s*([\d.]+)'),
            ("median", r'["\']?median["\']?\s*:\s*([\d.]+)'),
            ("high", r'["\']?high["\']?\s*:\s*([\d.]+)'),
        ]:
            mm = re.search(pat, blob)
            if mm:
                val = _parse_float_str(mm.group(1))
                if val and val > 0:
                    pt[key_out] = round(val, 2)

    # Запасной парсинг целевых цен из HTML-таблицы
    if not pt.get("mean"):
        for key_out, label in [
            ("low", "Low"),
            ("mean", "Average"),
            ("median", "Median"),
            ("high", "High"),
        ]:
            mm = re.search(
                rf'>\s*{label}\s*</t[dh]>\s*<td[^>]*>(?:<[^>]+>)*\s*\$?([\d,.]+)',
                html,
                re.IGNORECASE,
            )
            if mm:
                val = _parse_float_str(mm.group(1))
                if val and val > 0:
                    pt[key_out] = round(val, 2)

    if pt.get("mean"):
        res["price_targets"] = {
            "low": pt.get("low"),
            "mean": pt.get("mean"),
            "median": pt.get("median") or pt.get("mean"),
            "high": pt.get("high"),
        }

    # 2. Прогноз выручки и EPS из HTML-таблицы Financial Forecast
    curr_y = datetime.now(timezone.utc).year
    fin_fc = {}
    for tbl_html in re.findall(r"<table[^>]*>(.*?)</table>", html, re.DOTALL | re.IGNORECASE):
        rows_raw = re.findall(r"<tr[^>]*>(.*?)</tr>", tbl_html, re.DOTALL | re.IGNORECASE)
        if len(rows_raw) < 3:
            continue
        parsed_rows = []
        for r_html in rows_raw:
            cells = re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", r_html, re.DOTALL | re.IGNORECASE)
            clean_cells = [re.sub(r"<[^>]+>", "", c).strip() for c in cells]
            if clean_cells:
                parsed_rows.append(clean_cells)
        if not parsed_rows:
            continue

        header = parsed_rows[0]
        idx_curr = None
        idx_next = None
        for i, h in enumerate(header):
            if str(curr_y) in h and idx_curr is None:
                idx_curr = i
            elif str(curr_y + 1) in h and idx_next is None:
                idx_next = i

        if idx_curr is None:
            for i, h in enumerate(header):
                hl = h.lower()
                if "this year" in hl and idx_curr is None:
                    idx_curr = i
                elif "next year" in hl and idx_next is None:
                    idx_next = i

        if idx_curr is None:
            continue

        row_map = {}
        for r in parsed_rows[1:]:
            row_map[r[0].lower()] = r

        def _cell(row_name_keys, col_i):
            if col_i is None:
                return None
            for k in row_name_keys:
                for rk, rv in row_map.items():
                    if rk == k or rk.startswith(k):
                        if col_i < len(rv):
                            return rv[col_i]
            return None

        rev_c = _parse_abbrev_billions(_cell(["revenue"], idx_curr))
        rev_c_g = _parse_float_str(_cell(["revenue growth"], idx_curr))
        rev_n = _parse_abbrev_billions(_cell(["revenue"], idx_next))
        rev_n_g = _parse_float_str(_cell(["revenue growth"], idx_next))

        eps_c = _parse_float_str(_cell(["eps"], idx_curr))
        eps_c_g = _parse_float_str(_cell(["eps growth"], idx_curr))
        eps_n = _parse_float_str(_cell(["eps"], idx_next))
        eps_n_g = _parse_float_str(_cell(["eps growth"], idx_next))

        if rev_c is not None:
            fin_fc["rev_curr_y"] = {"avg_b": rev_c, "growth_pct": round(rev_c_g, 1) if rev_c_g is not None else None}
        if rev_n is not None:
            fin_fc["rev_next_y"] = {"avg_b": rev_n, "growth_pct": round(rev_n_g, 1) if rev_n_g is not None else None}
        if eps_c is not None:
            fin_fc["eps_curr_y"] = {"avg": round(eps_c, 2), "growth_pct": round(eps_c_g, 1) if eps_c_g is not None else None}
        if eps_n is not None:
            fin_fc["eps_next_y"] = {"avg": round(eps_n, 2), "growth_pct": round(eps_n_g, 1) if eps_n_g is not None else None}

        if fin_fc:
            res["financial_forecast"] = fin_fc
            break

    return res


def _fetch_forecast_fallback(symbol: str) -> dict:
    """Резервный источник для вкладки «Прогноз» (StockAnalysis + Finviz), кэш 24 часа."""
    cache_key = f"fc_fallback_v1:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=86400)
    if cached is not None:
        return cached

    out = {}
    # 1. StockAnalysis (целевые цены Low/Avg/Median/High + прогноз Revenue/EPS)
    try:
        sa_sym = symbol.lower().replace("-", ".")
        resp = requests.get(
            f"https://stockanalysis.com/stocks/{sa_sym}/forecast/",
            headers=_BROWSER_HEADERS,
            timeout=6,
        )
        if resp.ok and resp.text:
            parsed = _parse_stockanalysis_forecast(resp.text)
            out.update(parsed)
    except Exception:
        pass

    # 2. Finviz (страховка по средней целевой цене, Forward P/E и PEG)
    if not out.get("price_targets"):
        try:
            fv_sym = symbol.upper().replace(".", "-")
            resp = requests.get(
                f"https://finviz.com/quote.ashx?t={fv_sym}",
                headers=_BROWSER_HEADERS,
                timeout=6,
            )
            if resp.ok and resp.text:
                html = resp.text
                m_tp = re.search(
                    r"Target Price</td>\s*<td[^>]*>(?:<[^>]+>)*\s*([\d,.]+)",
                    html,
                    re.IGNORECASE,
                )
                if m_tp:
                    tp_val = _parse_float_str(m_tp.group(1))
                    if tp_val and tp_val > 0:
                        out["price_targets"] = {
                            "low": None,
                            "mean": round(tp_val, 2),
                            "median": round(tp_val, 2),
                            "high": None,
                        }
                m_fpe = re.search(
                    r"Forward P/E</td>\s*<td[^>]*>(?:<[^>]+>)*\s*([\d,.]+)",
                    html,
                    re.IGNORECASE,
                )
                if m_fpe:
                    fpe_v = _parse_float_str(m_fpe.group(1))
                    if fpe_v and fpe_v > 0:
                        out["forward_pe"] = round(fpe_v, 1)
                m_peg = re.search(
                    r">PEG</td>\s*<td[^>]*>(?:<[^>]+>)*\s*([\d,.]+)",
                    html,
                    re.IGNORECASE,
                )
                if m_peg:
                    peg_v = _parse_float_str(m_peg.group(1))
                    if peg_v and peg_v > 0:
                        out["peg"] = round(peg_v, 2)
        except Exception:
            pass

    if out:
        _cache_set(cache_key, out)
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


def _fetch_yf_deep_financials(symbol: str) -> dict:
    cache_key = f"yf_deep_v6:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=43200)  # 12 часов
    if cached is not None:
        return cached

    out = {}
    try:
        tk = yf.Ticker(symbol)
        mcap_raw = None
        try:
            fi = tk.fast_info
            if fi:
                if fi.get("marketCap"):
                    mcap_raw = float(fi["marketCap"])
                    out["market_cap_b"] = round(mcap_raw / 1e9, 2)
                if fi.get("currency"):
                    out["currency"] = str(fi["currency"]).upper()
        except Exception:
            pass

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

        # 1. История выручки, операционной и чистой прибыли за 4 года
        annual_history = []
        if inc is not None and not inc.empty:
            cols_count = min(4, inc.shape[1])
            for c_idx in range(cols_count - 1, -1, -1):
                col_dt = inc.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                rev = _val(inc, ["Total Revenue", "Operating Revenue"], c_idx)
                prev_rev = _val(inc, ["Total Revenue", "Operating Revenue"], c_idx + 1)
                op_inc = _val(inc, ["Operating Income", "EBIT"], c_idx)
                ni = _val(inc, ["Net Income", "Net Income Common Stockholders"], c_idx)
                eps_y = _val(inc, ["Diluted EPS", "Basic EPS"], c_idx)
                rev_g = round(((rev / prev_rev) - 1) * 100, 1) if (rev and prev_rev and prev_rev > 0) else None
                if rev is not None or ni is not None:
                    annual_history.append({
                        "year": year_lbl,
                        "revenue_b": round(rev / 1e9, 2) if rev is not None else None,
                        "rev_growth_pct": rev_g,
                        "op_income_b": round(op_inc / 1e9, 2) if op_inc is not None else None,
                        "net_income_b": round(ni / 1e9, 2) if ni is not None else None,
                        "eps": round(eps_y, 2) if eps_y is not None else None,
                    })
        if annual_history:
            out["annual_history"] = annual_history

        # 2. История Cash Flow & CapEx за 4 года
        cf_history = []
        if cf is not None and not cf.empty:
            cols_cf = min(4, cf.shape[1])
            for c_idx in range(cols_cf - 1, -1, -1):
                col_dt = cf.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                ocf = _val(cf, ["Operating Cash Flow", "Cash Flow From Continuing Operating Activities"], c_idx)
                capex = _val(cf, ["Capital Expenditure", "Purchase Of PPE"], c_idx)
                fcf = _val(cf, ["Free Cash Flow"], c_idx)
                if fcf is None and ocf is not None and capex is not None:
                    fcf = ocf - abs(capex)
                if ocf is not None or fcf is not None:
                    capex_neg = -abs(capex) if capex is not None else 0.0
                    cf_history.append({
                        "year": year_lbl,
                        "ocf_b": round(ocf / 1e9, 2) if ocf is not None else 0.0,
                        "capex_b": round(capex_neg / 1e9, 2),
                        "fcf_b": round(fcf / 1e9, 2) if fcf is not None else 0.0,
                    })
        if cf_history:
            out["cashflow_history"] = cf_history

        # 3. История Кэш vs Долг за 4 года
        bal_history = []
        if bal is not None and not bal.empty:
            cols_b = min(4, bal.shape[1])
            for c_idx in range(cols_b - 1, -1, -1):
                col_dt = bal.columns[c_idx]
                year_lbl = str(col_dt.year) if hasattr(col_dt, "year") else str(col_dt)[:4]
                c_v = _val(bal, ["Cash Cash Equivalents And Short Term Investments", "Cash And Cash Equivalents"], c_idx)
                d_v = _val(bal, ["Total Debt"], c_idx)
                if c_v is not None or d_v is not None:
                    cb = round((c_v or 0.0) / 1e9, 2)
                    db = round((d_v or 0.0) / 1e9, 2)
                    bal_history.append({
                        "year": year_lbl,
                        "cash_b": cb,
                        "debt_b": db,
                        "net_cash_b": round(cb - db, 2),
                    })
        if bal_history:
            out["balance_history"] = bal_history

        # 4. Базовые статьи за текущий (0) и прошлый (1) год
        rev_0 = _val(inc, ["Total Revenue", "Operating Revenue"], 0)
        rev_1 = _val(inc, ["Total Revenue", "Operating Revenue"], 1)
        gross_0 = _val(inc, ["Gross Profit"], 0)
        gross_1 = _val(inc, ["Gross Profit"], 1)
        ebit_0 = _val(inc, ["Operating Income", "EBIT"], 0)
        ebitda_0 = _val(inc, ["EBITDA", "Normalized EBITDA"], 0)
        ni_0 = _val(inc, ["Net Income", "Net Income Common Stockholders"], 0)
        ni_1 = _val(inc, ["Net Income", "Net Income Common Stockholders"], 1)
        tax_0 = _val(inc, ["Tax Provision"], 0)
        pretax_0 = _val(inc, ["Pretax Income"], 0)
        rd_0 = _val(inc, ["Research And Development"], 0)
        int_exp_0 = _val(inc, ["Interest Expense", "Interest Expense Non Operating"], 0)

        equity_0 = _val(bal, ["Stockholders Equity", "Total Equity Gross Minority Interest"], 0)
        debt_0 = _val(bal, ["Total Debt"], 0)
        lt_debt_0 = _val(bal, ["Long Term Debt", "Long Term Debt And Capital Lease Obligation"], 0)
        lt_debt_1 = _val(bal, ["Long Term Debt", "Long Term Debt And Capital Lease Obligation"], 1)
        cash_0 = _val(bal, ["Cash Cash Equivalents And Short Term Investments", "Cash And Cash Equivalents"], 0)
        curr_a_0 = _val(bal, ["Current Assets"], 0)
        curr_l_0 = _val(bal, ["Current Liabilities"], 0)
        curr_a_1 = _val(bal, ["Current Assets"], 1)
        curr_l_1 = _val(bal, ["Current Liabilities"], 1)
        assets_0 = _val(bal, ["Total Assets"], 0)
        assets_1 = _val(bal, ["Total Assets"], 1)
        liab_0 = _val(bal, ["Total Liabilities Net Minority Interest"], 0)
        ret_earn_0 = _val(bal, ["Retained Earnings"], 0)

        ocf_0 = _val(cf, ["Operating Cash Flow", "Cash Flow From Continuing Operating Activities"], 0)
        fcf_0 = _val(cf, ["Free Cash Flow"], 0)
        div_paid_0 = _val(cf, ["Cash Dividends Paid", "Common Stock Dividend Paid"], 0)

        sh_0 = _val(inc, ["Diluted Average Shares", "Basic Average Shares"], 0) or _val(
            bal, ["Ordinary Shares Number", "Share Issued"], 0
        )
        sh_1 = _val(inc, ["Diluted Average Shares", "Basic Average Shares"], 1) or _val(
            bal, ["Ordinary Shares Number", "Share Issued"], 1
        )

        # Маржинальность, R&D%, налог и рост
        if rev_0 and rev_0 > 0:
            if gross_0 is not None:
                out["gross_margin"] = round((gross_0 / rev_0) * 100, 1)
            if ebit_0 is not None:
                out["op_margin"] = round((ebit_0 / rev_0) * 100, 1)
            if ebitda_0 is not None:
                out["ebitda_margin"] = round((ebitda_0 / rev_0) * 100, 1)
            if ni_0 is not None:
                out["net_margin"] = round((ni_0 / rev_0) * 100, 1)
            if rev_1 and rev_1 > 0:
                out["rev_growth"] = round(((rev_0 / rev_1) - 1) * 100, 1)
            if fcf_0 is not None:
                out["fcf_margin"] = round((fcf_0 / rev_0) * 100, 1)
            if rd_0 is not None and abs(rd_0) > 0:
                out["rd_pct"] = round((abs(rd_0) / rev_0) * 100, 1)

        if pretax_0 and pretax_0 > 0 and tax_0 is not None:
            tr = (tax_0 / pretax_0) * 100
            if 0 <= tr <= 60:
                out["tax_rate_pct"] = round(tr, 1)

        if equity_0 and equity_0 > 0:
            if ni_0 is not None:
                out["roe"] = round((ni_0 / equity_0) * 100, 1)
            if debt_0 is not None:
                out["debt_to_equity"] = round(debt_0 / equity_0, 2)
        if assets_0 and assets_0 > 0 and ni_0 is not None:
            out["roa"] = round((ni_0 / assets_0) * 100, 1)
        if assets_0 and curr_l_0 is not None and (assets_0 - curr_l_0) > 0 and ebit_0 is not None:
            roce_val = (ebit_0 / (assets_0 - curr_l_0)) * 100
            if -200 <= roce_val <= 300:
                out["roce"] = round(roce_val, 1)
        if curr_a_0 and curr_l_0 and curr_l_0 > 0:
            out["current_ratio"] = round(curr_a_0 / curr_l_0, 2)

        if ebit_0 is not None and int_exp_0 and abs(int_exp_0) > 0:
            ic = ebit_0 / abs(int_exp_0)
            if -500 <= ic <= 500:
                out["interest_coverage"] = round(ic, 1)

        if cash_0 is not None or debt_0 is not None:
            cash_b = round(cash_0 / 1e9, 2) if cash_0 is not None else 0.0
            debt_b = round(debt_0 / 1e9, 2) if debt_0 is not None else 0.0
            net_cash_b = round(cash_b - debt_b, 2)
            wc_b = round((curr_a_0 - curr_l_0) / 1e9, 2) if (curr_a_0 is not None and curr_l_0 is not None) else None
            eq_b = round(equity_0 / 1e9, 2) if equity_0 is not None else None
            out["balance_sheet"] = {
                "cash_b": cash_b,
                "debt_b": debt_b,
                "net_cash_b": net_cash_b,
                "working_capital_b": wc_b,
                "equity_b": eq_b,
                "status": "Чистый кэш" if net_cash_b >= 0 else "Чистый долг",
            }

        if div_paid_0 and abs(div_paid_0) > 0:
            div_abs = abs(div_paid_0)
            if ni_0 and ni_0 > 0:
                pr = (div_abs / ni_0) * 100
                if pr <= 500:
                    out["payout_ratio"] = round(pr, 1)
            if fcf_0 and fcf_0 > 0:
                fpr = (div_abs / fcf_0) * 100
                if fpr <= 500:
                    out["fcf_payout_ratio"] = round(fpr, 1)

        if ebit_0 is not None and equity_0 is not None:
            if pretax_0 and pretax_0 > 0 and tax_0 is not None:
                tax_rate = float(np.clip(tax_0 / pretax_0, 0.0, 0.40))
            else:
                tax_rate = 0.21
            nopat = ebit_0 * (1.0 - tax_rate)
            inv_cap = equity_0 + (debt_0 or 0.0) - (cash_0 or 0.0)
            if inv_cap > 0:
                roic_val = (nopat / inv_cap) * 100
                if -200 <= roic_val <= 300:
                    out["roic"] = round(roic_val, 1)

        if mcap_raw and mcap_raw > 0:
            ev_raw = mcap_raw + (debt_0 or 0.0) - (cash_0 or 0.0)
            out["ev_b"] = round(ev_raw / 1e9, 2)
            if ni_0 and ni_0 > 0:
                out["pe"] = round(mcap_raw / ni_0, 1)
                out["earnings_yield"] = round((ni_0 / mcap_raw) * 100, 2)
            if fcf_0 and fcf_0 > 0:
                out["p_fcf"] = round(mcap_raw / fcf_0, 1)
                out["fcf_yield"] = round((fcf_0 / mcap_raw) * 100, 2)
                if ev_raw > 0:
                    out["ev_fcf"] = round(ev_raw / fcf_0, 1)
            if rev_0 and rev_0 > 0:
                out["ps"] = round(mcap_raw / rev_0, 2)
                if ev_raw > 0:
                    out["ev_sales"] = round(ev_raw / rev_0, 2)
            if ebitda_0 and ebitda_0 > 0 and ev_raw > 0:
                out["ev_ebitda"] = round(ev_raw / ebitda_0, 1)

        if sh_0 and sh_1 and sh_1 > 0:
            sh_chg = round(((sh_0 / sh_1) - 1) * 100, 2)
            if sh_chg <= -0.5:
                sh_tag, sh_tone = "Байбэки (выкуп акций)", "good"
            elif sh_chg >= 1.5:
                sh_tag, sh_tone = "Размытие доли (допэмиссия)", "bad"
            else:
                sh_tag, sh_tone = "Стабильное число акций", "mid"
            out["share_change"] = {"yoy_pct": sh_chg, "tag": sh_tag, "tone": sh_tone}
            out["buyback_yield"] = round(-sh_chg, 2)

        f_checks = []
        if ni_0 is not None:
            f_checks.append(1 if ni_0 > 0 else 0)
        if ocf_0 is not None:
            f_checks.append(1 if ocf_0 > 0 else 0)
        if ni_0 is not None and ni_1 is not None and assets_0 and assets_1 and assets_0 > 0 and assets_1 > 0:
            f_checks.append(1 if (ni_0 / assets_0) > (ni_1 / assets_1) else 0)
        if ocf_0 is not None and ni_0 is not None:
            f_checks.append(1 if ocf_0 > ni_0 else 0)
        if lt_debt_0 is not None and lt_debt_1 is not None and assets_0 and assets_1 and assets_0 > 0 and assets_1 > 0:
            f_checks.append(1 if (lt_debt_0 / assets_0) <= (lt_debt_1 / assets_1) else 0)
        if curr_a_0 and curr_l_0 and curr_a_1 and curr_l_1 and curr_l_0 > 0 and curr_l_1 > 0:
            f_checks.append(1 if (curr_a_0 / curr_l_0) > (curr_a_1 / curr_l_1) else 0)
        if sh_0 and sh_1:
            f_checks.append(1 if sh_0 <= sh_1 * 1.005 else 0)
        if gross_0 is not None and gross_1 is not None and rev_0 and rev_1 and rev_0 > 0 and rev_1 > 0:
            f_checks.append(1 if (gross_0 / rev_0) > (gross_1 / rev_1) else 0)
        if rev_0 and rev_1 and assets_0 and assets_1 and assets_0 > 0 and assets_1 > 0:
            f_checks.append(1 if (rev_0 / assets_0) > (rev_1 / assets_1) else 0)

        if len(f_checks) >= 6:
            f_score = int(sum(f_checks))
            f_max = len(f_checks)
            ratio_f = f_score / f_max
            f_zone = "Сильное здоровье" if ratio_f >= 0.72 else ("Средний уровень" if ratio_f >= 0.45 else "Слабый профиль")
            f_tone = "good" if ratio_f >= 0.72 else ("mid" if ratio_f >= 0.45 else "bad")
            out["piotroski"] = {"score": f_score, "max": f_max, "zone": f_zone, "tone": f_tone}

        if (
            assets_0 and assets_0 > 0
            and liab_0 and liab_0 > 0
            and mcap_raw and mcap_raw > 0
            and curr_a_0 is not None and curr_l_0 is not None
            and ret_earn_0 is not None and ebit_0 is not None and rev_0 is not None
        ):
            wc = curr_a_0 - curr_l_0
            z = (
                1.2 * (wc / assets_0)
                + 1.4 * (ret_earn_0 / assets_0)
                + 3.3 * (ebit_0 / assets_0)
                + 0.6 * (mcap_raw / liab_0)
                + 1.0 * (rev_0 / assets_0)
            )
            if -20 <= z <= 100:
                z_r = round(z, 2)
                z_zone = "Безопасная зона" if z_r >= 2.99 else ("Серая зона" if z_r >= 1.81 else "Зона риска")
                z_tone = "good" if z_r >= 2.99 else ("mid" if z_r >= 1.81 else "bad")
                out["altman_z"] = {"score": z_r, "zone": z_zone, "tone": z_tone}

        try:
            apt = tk.analyst_price_targets
            if isinstance(apt, dict) and apt.get("mean"):
                out["price_targets"] = {
                    "low": _safe_num(apt.get("low"), 2),
                    "mean": _safe_num(apt.get("mean"), 2),
                    "median": _safe_num(apt.get("median"), 2),
                    "high": _safe_num(apt.get("high"), 2),
                }
        except Exception:
            pass

        forecast_fin = {}
        try:
            rev_est = tk.revenue_estimate
            if rev_est is not None and not rev_est.empty:
                for key_row, out_key in [("0y", "rev_curr_y"), ("+1y", "rev_next_y")]:
                    if key_row in rev_est.index:
                        row = rev_est.loc[key_row]
                        avg_v = _safe_num(row.get("avg"), 0)
                        gr_v = _safe_num(row.get("growth"), 4)
                        if avg_v:
                            forecast_fin[out_key] = {
                                "avg_b": round(avg_v / 1e9, 2),
                                "growth_pct": round(gr_v * 100, 1) if gr_v is not None else None,
                            }
        except Exception:
            pass

        try:
            eps_est = tk.earnings_estimate
            if eps_est is not None and not eps_est.empty:
                for key_row, out_key in [("0y", "eps_curr_y"), ("+1y", "eps_next_y")]:
                    if key_row in eps_est.index:
                        row = eps_est.loc[key_row]
                        avg_v = _safe_num(row.get("avg"), 2)
                        gr_v = _safe_num(row.get("growth"), 4)
                        if avg_v is not None:
                            forecast_fin[out_key] = {
                                "avg": avg_v,
                                "growth_pct": round(gr_v * 100, 1) if gr_v is not None else None,
                            }
        except Exception:
            pass

        if forecast_fin:
            out["financial_forecast"] = forecast_fin

        try:
            sp = tk.splits
            if sp is not None and not sp.empty:
                sp_list = []
                for dt_idx, val in sp.tail(5).iloc[::-1].items():
                    d_str = dt_idx.strftime("%Y-%m-%d") if hasattr(dt_idx, "strftime") else str(dt_idx)[:10]
                    sp_list.append({"date": d_str, "ratio": _fmt_split_ratio(float(val))})
                if sp_list:
                    out["splits"] = sp_list
        except Exception:
            pass

        try:
            info = tk.info or {}
            if isinstance(info, dict) and info:
                if "price_targets" not in out and info.get("targetMeanPrice"):
                    out["price_targets"] = {
                        "low": _safe_num(info.get("targetLowPrice"), 2),
                        "mean": _safe_num(info.get("targetMeanPrice"), 2),
                        "median": _safe_num(info.get("targetMedianPrice"), 2),
                        "high": _safe_num(info.get("targetHighPrice"), 2),
                    }

                sh_stats = {}
                if info.get("sharesShort"):
                    sh_stats["short_shares_m"] = round(float(info["sharesShort"]) / 1e6, 2)
                if info.get("shortPercentOfFloat") is not None:
                    sh_stats["short_pct_float"] = round(float(info["shortPercentOfFloat"]) * 100, 2)
                if info.get("shortRatio") is not None:
                    sh_stats["days_to_cover"] = _safe_num(info.get("shortRatio"), 2)
                if info.get("heldPercentInstitutions") is not None:
                    sh_stats["inst_pct"] = round(float(info["heldPercentInstitutions"]) * 100, 1)
                if info.get("heldPercentInsiders") is not None:
                    sh_stats["insider_pct"] = round(float(info["heldPercentInsiders"]) * 100, 2)
                if info.get("floatShares"):
                    sh_stats["float_m"] = round(float(info["floatShares"]) / 1e6, 2)
                if sh_stats:
                    out["share_stats"] = sh_stats

                c_info = {}
                if info.get("longBusinessSummary"):
                    c_info["summary_en"] = str(info["longBusinessSummary"])[:1800]
                if info.get("country"):
                    c_info["country"] = str(info["country"])
                if info.get("city"):
                    c_info["city"] = str(info["city"])
                if info.get("website"):
                    c_info["website"] = str(info["website"])
                if info.get("fullTimeEmployees"):
                    c_info["employees"] = int(info["fullTimeEmployees"])
                officers = info.get("companyOfficers")
                if isinstance(officers, list) and officers:
                    execs = []
                    for o in officers[:5]:
                        if isinstance(o, dict) and o.get("name"):
                            execs.append({
                                "name": str(o["name"]),
                                "title": str(o.get("title") or "Executive"),
                            })
                    if execs:
                        c_info["executives"] = execs
                if c_info:
                    out["company_info"] = c_info
        except Exception:
            pass

    except Exception:
        pass

    if out:
        _cache_set(cache_key, out)
    return out


def _fetch_insiders(symbol: str) -> dict | None:
    today = datetime.now(timezone.utc).date()
    six_months_ago = today - timedelta(days=180)
    resp = _finnhub_get(
        "/stock/insider-sentiment",
        {"symbol": symbol, "from": six_months_ago.isoformat(), "to": today.isoformat()},
        ttl_sec=43200,
    )
    rows = resp.get("data", []) if isinstance(resp, dict) else []
    if not rows:
        return None

    recent = rows[-6:]
    net_change = sum(int(r.get("change", 0) or 0) for r in recent)
    mspr_vals = [float(r["mspr"]) for r in recent if r.get("mspr") is not None]
    avg_mspr = round(float(np.mean(mspr_vals)), 1) if mspr_vals else 0.0

    if avg_mspr >= 15 or net_change > 50000:
        verdict, tone = "Преобладают покупки инсайдеров", "good"
    elif avg_mspr <= -20 or net_change < -50000:
        verdict, tone = "Преобладают продажи инсайдеров", "warn"
    else:
        verdict, tone = "Смешанная / нейтральная активность", "mid"

    return {
        "verdict": verdict,
        "tone": tone,
        "net_shares": net_change,
        "avg_mspr": avg_mspr,
        "months": len(recent),
    }


def _fetch_next_earnings(symbol: str) -> dict | None:
    today = datetime.now(timezone.utc).date()
    future = today + timedelta(days=120)
    resp = _finnhub_get(
        "/calendar/earnings",
        {"symbol": symbol, "from": today.isoformat(), "to": future.isoformat()},
        ttl_sec=43200,
    )
    items = resp.get("earningsCalendar", []) if isinstance(resp, dict) else []
    if not items:
        return None

    valid = [x for x in items if x.get("date")]
    if not valid:
        return None
    valid.sort(key=lambda x: x["date"])
    nxt = valid[0]
    try:
        dt = datetime.strptime(nxt["date"], "%Y-%m-%d").date()
        days_left = (dt - today).days
    except Exception:
        days_left = None

    return {
        "date": nxt["date"],
        "days_left": days_left,
        "eps_estimate": _safe_num(nxt.get("epsEstimate"), 2),
    }


def _fetch_peers_comparison(symbol: str) -> list[dict]:
    peers_raw = _finnhub_get("/stock/peers", {"symbol": symbol}, ttl_sec=86400)
    if not isinstance(peers_raw, list):
        return []

    candidates = [
        p for p in peers_raw
        if isinstance(p, str) and p != symbol and "." not in p and len(p) <= 6
    ][:3]

    out = []
    for p in candidates:
        m_resp = _finnhub_get("/stock/metric", {"symbol": p, "metric": "all"}, ttl_sec=43200)
        fm = m_resp.get("metric", {}) if isinstance(m_resp, dict) else {}
        if not fm:
            continue
        out.append({
            "ticker": p,
            "pe": _safe_num(fm.get("peBasicExclExtraTTM") or fm.get("peTTM") or fm.get("forwardPE"), 1),
            "rev_growth": _safe_num(fm.get("revenueGrowthTTMYoy"), 1),
            "net_margin": _safe_num(fm.get("netProfitMarginTTM"), 1),
            "roe": _safe_num(fm.get("roeTTM"), 1),
        })
    return out


def _fetch_company_news(symbol: str) -> list[dict]:
    today = datetime.now(timezone.utc).date()
    two_weeks_ago = today - timedelta(days=14)
    resp = _finnhub_get(
        "/company-news",
        {"symbol": symbol, "from": two_weeks_ago.isoformat(), "to": today.isoformat()},
        ttl_sec=3600,
    )
    if not isinstance(resp, list):
        return []

    out = []
    for item in resp:
        headline = (item.get("headline") or "").strip()
        url = (item.get("url") or "").strip()
        if not headline or not url:
            continue
        ts = item.get("datetime")
        d_str = ""
        if ts:
            try:
                d_str = datetime.fromtimestamp(int(ts), tz=timezone.utc).strftime("%d.%m.%Y")
            except Exception:
                pass
        out.append({
            "headline": headline,
            "source": item.get("source") or "News",
            "url": url,
            "date": d_str,
        })
        if len(out) >= 6:
            break
    return out


# ---------------- Математика: Теханализ, Reverse DCF, Скоринг, Флаги ----------------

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

    first_52w = float(last_252["Close"].iloc[0])
    change_52w_pct = round(((price / first_52w) - 1) * 100, 1) if first_52w > 0 else None
    avg_vol_20d = (
        round(float(df["Volume"].tail(20).mean()) / 1e6, 2)
        if "Volume" in df.columns and len(df) >= 20
        else None
    )

    sma50_s = close.rolling(50).mean()
    sma200_s = close.rolling(200).mean()
    sma50 = float(sma50_s.iloc[-1]) if len(close) >= 50 and pd.notna(sma50_s.iloc[-1]) else None
    sma200 = float(sma200_s.iloc[-1]) if len(close) >= 200 and pd.notna(sma200_s.iloc[-1]) else None

    delta = close.diff()
    gain = delta.clip(lower=0).rolling(14).mean()
    loss = (-delta.clip(upper=0)).rolling(14).mean()
    rs = gain / loss.replace(0, np.nan)
    rsi_series = 100 - (100 / (1 + rs))
    rsi14 = float(rsi_series.iloc[-1]) if pd.notna(rsi_series.iloc[-1]) else 50.0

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

    full_chart_df = pd.DataFrame({
        "price": close,
        "sma50": sma50_s,
        "sma200": sma200_s,
    })

    price_charts = {
        "1m": _sample_chart(full_chart_df, 22, 22, "%d.%m"),
        "6m": _sample_chart(full_chart_df, 126, 65, "%d.%m.%y"),
        "1y": _sample_chart(full_chart_df, 252, 80, "%d.%m.%y"),
        "5y": _sample_chart(full_chart_df, 1260, 95, "%m.%y"),
    }

    tail_6m = close.tail(126)
    step_6m = max(1, len(tail_6m) // 24)
    s6 = tail_6m.iloc[::step_6m]
    if s6.index[-1] != tail_6m.index[-1]:
        s6 = pd.concat([s6, tail_6m.iloc[[-1]]])

    short_6m = {
        "dates": [idx.strftime("%b %y") for idx in s6.index],
        "prices": [round(float(v), 2) for v in s6.values],
    }

    return {
        "price": round(price, 2),
        "change_pct": round(chg_pct, 2),
        "high_52w": round(high_52w, 2),
        "low_52w": round(low_52w, 2),
        "pos_52w_pct": round(float(np.clip(pos_52w, 0, 100)), 1),
        "change_52w_pct": change_52w_pct,
        "avg_vol_20d_m": avg_vol_20d,
        "sma50": round(sma50, 2) if sma50 else None,
        "sma200": round(sma200, 2) if sma200 else None,
        "rsi14": round(rsi14, 1),
        "rsi_tag": rsi_tag,
        "trend": trend,
        "macd_tag": macd_tag,
        "price_charts": price_charts,
        "short_6m": short_6m,
    }


def _calc_reverse_dcf(
    pe_ratio: float | None,
    forward_pe: float | None = None,
    discount_rate: float = 0.10,
    terminal_g: float = 0.03,
) -> dict | None:
    basis = "P/E (TTM)"
    target_pe = pe_ratio
    if not target_pe or target_pe <= 0 or target_pe > 200:
        if forward_pe and 0 < forward_pe <= 200:
            target_pe = forward_pe
            basis = "Forward P/E (прогнозная прибыль)"
        else:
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
        if implied_pe(mid) < target_pe:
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

    return {
        "implied_growth_5y_pct": implied_g_pct,
        "comment": comment,
        "basis": basis,
    }


def _score_company(m: dict, sector: str) -> dict:
    bench_pe = SECTOR_PE_BENCHMARK.get(sector, 20.0)

    val_score = 5.0
    eff_pe = m.get("pe") if (m.get("pe") and m["pe"] > 0) else m.get("forward_pe")
    if eff_pe and eff_pe > 0:
        ratio = eff_pe / bench_pe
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
    elif m.get("p_fcf") and m["p_fcf"] > 0:
        pf = m["p_fcf"]
        val_score = 8.0 if pf <= 15 else 6.0 if pf <= 25 else 4.0 if pf <= 40 else 2.5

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

    q_pts = []
    if m.get("roic") is not None:
        roic = m["roic"]
        q_pts.append(9.5 if roic >= 20 else 8.0 if roic >= 12 else 6.0 if roic >= 6 else 3.0)
    if m.get("roe") is not None:
        roe = m["roe"]
        q_pts.append(9.5 if roe >= 25 else 8.0 if roe >= 15 else 6.0 if roe >= 8 else 3.0)
    if m.get("net_margin") is not None:
        nm = m["net_margin"]
        q_pts.append(9.5 if nm >= 22 else 7.5 if nm >= 12 else 5.5 if nm >= 5 else 2.5)
    qual_score = round(float(np.mean(q_pts)), 1) if q_pts else 5.5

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


def _build_flags(
    m: dict,
    scores: dict,
    earnings: list,
    tech: dict | None,
    bal_sheet: dict | None,
    share_chg: dict | None,
) -> list[dict]:
    flags = []

    rg = m.get("rev_growth")
    gm = m.get("gross_margin")
    roic = m.get("roic")
    roe = m.get("roe")
    de = m.get("debt_to_equity")
    beta = m.get("beta")
    bench_pe = scores.get("sector_pe_benchmark", 20.0)
    eff_pe = m.get("pe") if (m.get("pe") and m["pe"] > 0) else m.get("forward_pe")

    if rg is not None and rg >= 20:
        extra = f" при валовой марже {gm}%" if gm and gm >= 45 else ""
        flags.append({"type": "green", "text": f"Сильный рост выручки (+{rg}% YoY){extra} — бизнес активно расширяется."})
    elif rg is not None and rg < 0:
        flags.append({"type": "red", "text": f"Выручка сокращается ({rg}% YoY) — важно проверить причины спада продаж."})

    if roic is not None and roic >= 18:
        flags.append({"type": "green", "text": f"Выдающаяся отдача на капитал (ROIC {roic}%) — компания крайне эффективно реинвестирует прибыль."})
    elif roe is not None and roe < 0:
        flags.append({"type": "red", "text": f"Отрицательная рентабельность капитала (ROE {roe}%) — бизнес убыточен по итогам года."})

    if bal_sheet and bal_sheet.get("net_cash_b", 0) > 0:
        flags.append({"type": "green", "text": f"Чистый кэш на балансе: денежная подушка ({bal_sheet['cash_b']} млрд) полностью покрывает весь долг ({bal_sheet['debt_b']} млрд)."})
    elif de is not None and de >= 2.0:
        flags.append({"type": "red", "text": f"Высокая долговая нагрузка (Debt/Equity {de}x) — повышенный риск при дорогих кредитах."})

    if share_chg and share_chg.get("tone") == "good":
        flags.append({"type": "green", "text": f"Компания выкупает собственные акции ({share_chg['yoy_pct']}% за год), увеличивая вашу долю в бизнесе."})
    elif share_chg and share_chg.get("tone") == "bad":
        flags.append({"type": "yellow", "text": f"Размытие акционеров: число акций выросло на +{share_chg['yoy_pct']}% за год."})

    if eff_pe and eff_pe > bench_pe * 1.55:
        flags.append({"type": "yellow", "text": f"Дорогая оценка ({eff_pe}x против ориентира сектора ~{bench_pe}x) — рынок ждёт безупречных отчётов."})
    elif eff_pe and eff_pe <= bench_pe * 0.75:
        flags.append({"type": "green", "text": f"Торгуется с дисконтом к сектору ({eff_pe}x против ~{bench_pe}x)."})

    if len(earnings) >= 3:
        beats = sum(1 for e in earnings if e.get("surprise_pct") is not None and e["surprise_pct"] >= 0)
        if beats == len(earnings):
            flags.append({"type": "green", "text": f"Компания побила прогнозы аналитиков по прибыли в {beats} последних кварталах подряд."})
        elif beats <= 1:
            flags.append({"type": "red", "text": "Компания регулярно не дотягивает до прогнозов Уолл-стрит по прибыли."})

    if beta is not None and beta >= 1.6:
        flags.append({"type": "yellow", "text": f"Высокая волатильность (Бета {beta}) — акция реагирует на рынок значительно резче индекса."})

    if tech:
        rsi = tech.get("rsi14")
        trend = tech.get("trend", "")
        if "Нисходящий" in trend:
            flags.append({"type": "red", "text": "Технически в нисходящем тренде (ниже SMA 50 и SMA 200) — риск продолжения давления на цену."})
        elif rsi is not None and rsi >= 72:
            flags.append({"type": "yellow", "text": f"Акция локально перекуплена (RSI {rsi}) — повышен риск краткосрочного отката."})
        elif rsi is not None and rsi <= 30:
            flags.append({"type": "yellow", "text": f"Акция в зоне перепроданности (RSI {rsi}) — возможен технический отскок."})

    return flags[:6]


def _generate_ai_profile(
    symbol: str,
    name: str,
    sector: str,
    summary_en: str | None = None,
) -> dict | None:
    """Генерирует блок «О бизнесе и Moat» + подробное описание на русском через Gemini API (кэш 30 дней)."""
    api_key = os.getenv("GEMINI_API_KEY", "").strip()
    if not api_key:
        return None

    cache_key = f"ai_profile_v2:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=30 * 86400)
    if cached is not None:
        return cached

    context = f"Исходное описание компании (EN): {summary_en[:1600]}" if summary_en else ""
    prompt = (
        f"Ты финансовый аналитик. Составь карточку на русском языке для компании "
        f"{name} (тикер: {symbol}, сектор: {sector}). {context}\n"
        "Верни строго JSON с четырьмя строковыми полями (без воды и без инвестиционных рекомендаций):\n"
        '{"business": "Суть бизнеса и главные источники выручки (1–2 предложения)", '
        '"moat": "Главное конкурентное преимущество / экономический ров (1–2 предложения)", '
        '"risks": "Ключевые риски для бизнеса (1–2 предложения)", '
        '"summary_ru": "Подробное, связное описание бизнеса, сегментов и географии на русском языке (4–6 законченных предложений)"}'
    )

    model = os.getenv("GEMINI_MODEL", "gemini-2.5-flash").strip() or "gemini-2.5-flash"
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {
            "temperature": 0.3,
            "maxOutputTokens": 1200,
            "responseMimeType": "application/json",
        },
    }

    try:
        resp = requests.post(
            url,
            headers={"Content-Type": "application/json", "x-goog-api-key": api_key},
            json=payload,
            timeout=10,
        )
        if not resp.ok:
            return None
        data = resp.json()
        text = (
            data.get("candidates", [{}])[0]
            .get("content", {})
            .get("parts", [{}])[0]
            .get("text", "")
            .strip()
        )
        if not text:
            return None
        text = re.sub(r"^```(?:json)?\s*|\s*```$", "", text, flags=re.IGNORECASE).strip()
        parsed = json.loads(text)
        if all(isinstance(parsed.get(k), str) and parsed[k].strip() for k in ("business", "moat", "risks")):
            profile = {
                "business": parsed["business"].strip(),
                "moat": parsed["moat"].strip(),
                "risks": parsed["risks"].strip(),
                "summary_ru": (parsed.get("summary_ru") or "").strip() or None,
            }
            _cache_set(cache_key, profile)
            return profile
    except Exception:
        pass
    return None


def _translate_summary_ru(symbol: str, name: str, summary_en: str | None) -> str | None:
    """Переводит описание компании с Yahoo Finance на русский для базовых 25 тикеров (кэш 30 дней)."""
    api_key = os.getenv("GEMINI_API_KEY", "").strip()
    if not api_key or not summary_en:
        return None

    cache_key = f"ai_desc_ru_v1:{symbol}"
    cached = _cache_get(cache_key, ttl_sec=30 * 86400)
    if cached is not None:
        return cached

    prompt = (
        f"Переведи и адаптируй на грамотный деловой русский язык описание компании {name} ({symbol}). "
        "Сохрани все ключевые сегменты, продукты и географию. Верни только готовый текст из 4–6 законченных предложений без заголовков и вводных фраз:\n\n"
        f"{summary_en[:1600]}"
    )

    model = os.getenv("GEMINI_MODEL", "gemini-2.5-flash").strip() or "gemini-2.5-flash"
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {
            "temperature": 0.2,
            "maxOutputTokens": 900,
        },
    }

    try:
        resp = requests.post(
            url,
            headers={"Content-Type": "application/json", "x-goog-api-key": api_key},
            json=payload,
            timeout=10,
        )
        if not resp.ok:
            return None
        data = resp.json()
        text = (
            data.get("candidates", [{}])[0]
            .get("content", {})
            .get("parts", [{}])[0]
            .get("text", "")
            .strip()
        )
        if text:
            _cache_set(cache_key, text)
            return text
    except Exception:
        pass
    return None


# ---------------- Главная функция анализа (с очередью и 5-мин кэшем) ----------------

def _compute_company(display_ticker: str) -> dict:
    t = display_ticker
    market_note = None

    if t.endswith("_KZ"):
        base = t[:-3]
        market_note = f"Тикер {t} (KASE Global) проанализирован по базовому активу {base} в США."
        t = base

    if t in KASE_LOCAL_DB:
        loc = KASE_LOCAL_DB[t]
        metrics = {
            "pe": loc["pe"],
            "forward_pe": None,
            "pb": loc["pb"],
            "p_fcf": None,
            "ps": None,
            "peg": None,
            "ev_b": None,
            "ev_ebitda": None,
            "ev_sales": None,
            "ev_fcf": None,
            "earnings_yield": round(100 / loc["pe"], 2) if loc["pe"] else None,
            "fcf_yield": None,
            "roe": loc["roe"],
            "roic": None,
            "roa": None,
            "roce": None,
            "gross_margin": loc["gross_margin"],
            "op_margin": None,
            "ebitda_margin": None,
            "net_margin": loc["net_margin"],
            "fcf_margin": None,
            "rd_pct": None,
            "tax_rate_pct": None,
            "rev_growth": loc["rev_growth"],
            "debt_to_equity": loc["debt_to_equity"],
            "current_ratio": None,
            "interest_coverage": None,
            "div_yield": loc["div_yield"],
            "payout_ratio": None,
            "fcf_payout_ratio": None,
            "buyback_yield": None,
            "shareholder_yield": loc["div_yield"],
            "beta": loc["beta"],
        }
        scores = _score_company(metrics, loc["sector"])
        flags = _build_flags(metrics, scores, [], None, None, None)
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
            "market_note": "Показаны базовые фундаментальные ориентиры по отчётности KASE.",
            "profile": {
                "business": loc["business"],
                "moat": loc["moat"],
                "risks": loc["risks"],
            },
            "company_profile": {
                "country": "Казахстан",
                "exchange": "KASE",
                "website": loc.get("website"),
                "ipo": None,
                "employees": None,
                "city": "Алматы / Астана",
                "executives": [],
                "summary_ru": None,
            },
            "splits": [],
            "share_stats": None,
            "news": [],
            "flags": flags,
            "scores": scores,
            "health_scores": {},
            "fair_value": None,
            "metrics": metrics,
            "annual_history": [],
            "cashflow_history": [],
            "balance_history": [],
            "balance_sheet": None,
            "share_change": None,
            "reverse_dcf": _calc_reverse_dcf(loc["pe"]),
            "analyst": None,
            "price_targets": None,
            "financial_forecast": None,
            "earnings": [],
            "next_earnings": None,
            "insiders": None,
            "peers": [],
            "technicals": None,
            "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        }

    override_name = None
    override_sector = None
    if t in KASE_DUAL_MAP:
        mapped_t, override_name, override_sector = KASE_DUAL_MAP[t]
        if mapped_t != t:
            market_note = f"Бумага {t} (KASE) проанализирована через международный листинг {mapped_t} в USD."
        t = mapped_t

    is_foreign = "." in t
    market_label = "Международный рынок" if is_foreign else "США (NYSE / NASDAQ)"
    currency = next((curr for sfx, curr in EXCHANGE_CURRENCY.items() if t.endswith(sfx)), "USD")

    hist_df = _fetch_yf_history(t)
    tech = _calc_technicals(hist_df)
    deep = _fetch_yf_deep_financials(t)

    profile_fh = {}
    quote = {}
    fh_metrics = {}
    earnings = []
    analyst = None
    insiders = None
    next_earnings = None
    peers = []
    news = []

    if not is_foreign:
        # Кэш цены увеличен до 5 минут (300 сек) для экономии лимита Finnhub
        quote = _finnhub_get("/quote", {"symbol": t}, ttl_sec=300) or {}
        profile_fh = _finnhub_get("/stock/profile2", {"symbol": t}, ttl_sec=86400) or {}
        m_resp = _finnhub_get("/stock/metric", {"symbol": t, "metric": "all"}, ttl_sec=43200) or {}
        fh_metrics = m_resp.get("metric", {}) if isinstance(m_resp, dict) else {}

        e_resp = _finnhub_get("/stock/earnings", {"symbol": t}, ttl_sec=43200)
        if isinstance(e_resp, list):
            for item in e_resp[:4]:
                earnings.append({
                    "period": item.get("period"),
                    "actual": _safe_num(item.get("actual"), 2),
                    "estimate": _safe_num(item.get("estimate"), 2),
                    "surprise_pct": _safe_num(item.get("surprisePercent"), 1),
                })

        rec_resp = _finnhub_get("/stock/recommendation", {"symbol": t}, ttl_sec=43200)
        if isinstance(rec_resp, list) and rec_resp:
            latest_rec = rec_resp[0]
            sb = int(latest_rec.get("strongBuy", 0))
            b = int(latest_rec.get("buy", 0))
            h = int(latest_rec.get("hold", 0))
            s = int(latest_rec.get("sell", 0))
            ss = int(latest_rec.get("strongSell", 0))
            tot_r = sb + b + h + s + ss
            rating_lbl = "Нейтрально"
            if tot_r > 0:
                score_r = (sb * 5 + b * 4 + h * 3 + s * 2 + ss * 1) / tot_r
                rating_lbl = (
                    "Strong Buy" if score_r >= 4.3
                    else "Buy" if score_r >= 3.6
                    else "Hold" if score_r >= 2.6
                    else "Sell"
                )
            analyst = {
                "buy": sb + b,
                "hold": h,
                "sell": s + ss,
                "rating": rating_lbl,
                "period": latest_rec.get("period"),
            }

        insiders = _fetch_insiders(t)
        next_earnings = _fetch_next_earnings(t)
        peers = _fetch_peers_comparison(t)
        news = _fetch_company_news(t)

    price = _safe_num(quote.get("c"), 2) if quote.get("c") else tech.get("price")
    change_pct = _safe_num(quote.get("dp"), 2) if quote.get("dp") is not None else tech.get("change_pct")

    if price is None:
        raise ValueError(
            f"Не удалось найти котировки для тикера «{display_ticker}». Проверьте написание (для Европы нужен суффикс, например ASML.AS или SAP.DE)."
        )

    currency = str(profile_fh.get("currency") or deep.get("currency") or currency).upper()
    sector = override_sector or profile_fh.get("finnhubIndustry") or "Technology"
    name = override_name or profile_fh.get("name") or t
    mcap_b = (
        round(float(profile_fh["marketCapitalization"]) / 1000, 2)
        if profile_fh.get("marketCapitalization")
        else deep.get("market_cap_b")
    )

    # Резерв для вкладки «Прогноз» (StockAnalysis + Finviz), если Yahoo выдал 401/429
    fin_fc = deep.get("financial_forecast") or {}
    pt_raw = deep.get("price_targets")
    fb = {}
    if not is_foreign and (not pt_raw or not fin_fc):
        fb = _fetch_forecast_fallback(t)
        if not pt_raw and fb.get("price_targets"):
            pt_raw = fb["price_targets"]
        if not fin_fc and fb.get("financial_forecast"):
            fin_fc = fb["financial_forecast"]

    pe_val = _safe_num(fh_metrics.get("peBasicExclExtraTTM") or fh_metrics.get("peTTM") or deep.get("pe"), 1)
    fpe_val = _safe_num(fh_metrics.get("forwardPE") or fb.get("forward_pe"), 1)
    pfcf_val = _safe_num(fh_metrics.get("pfcfShareTTM") or deep.get("p_fcf"), 1)
    eps_gr_5y = _safe_num(fh_metrics.get("epsGrowth5Y") or fh_metrics.get("epsGrowthTTMYoy"), 1)

    peg_val = _safe_num(fh_metrics.get("pegTTM") or fb.get("peg"), 2)
    if peg_val is None and fpe_val and fpe_val > 0:
        fc_eps_g = (fin_fc.get("eps_next_y") or {}).get("growth_pct") or eps_gr_5y
        if fc_eps_g and fc_eps_g > 2:
            peg_val = round(fpe_val / fc_eps_g, 2)

    earn_yield = deep.get("earnings_yield") or (round(100 / pe_val, 2) if pe_val and pe_val > 0 else None)
    fcf_yield = deep.get("fcf_yield") or (round(100 / pfcf_val, 2) if pfcf_val and pfcf_val > 0 else None)
    div_yield = _safe_num(fh_metrics.get("dividendYieldIndicatedAnnual"), 2)
    buyback_yield = deep.get("buyback_yield")
    shareholder_yield = (
        round((div_yield or 0.0) + buyback_yield, 2)
        if buyback_yield is not None
        else div_yield
    )

    metrics = {
        "pe": pe_val,
        "forward_pe": fpe_val,
        "pb": _safe_num(fh_metrics.get("pbAnnual") or fh_metrics.get("pbQuarterly"), 2),
        "p_fcf": pfcf_val,
        "ps": _safe_num(fh_metrics.get("psTTM") or deep.get("ps"), 2),
        "peg": peg_val,
        "ev_b": deep.get("ev_b"),
        "ev_ebitda": _safe_num(fh_metrics.get("enterpriseValue/ebitdaTTM") or deep.get("ev_ebitda"), 1),
        "ev_sales": deep.get("ev_sales"),
        "ev_fcf": deep.get("ev_fcf"),
        "earnings_yield": earn_yield,
        "fcf_yield": fcf_yield,
        "roe": _safe_num(fh_metrics.get("roeTTM") or deep.get("roe"), 1),
        "roic": _safe_num(deep.get("roic") or fh_metrics.get("roiTTM"), 1),
        "roa": _safe_num(deep.get("roa") or fh_metrics.get("roaTTM"), 1),
        "roce": deep.get("roce"),
        "gross_margin": _safe_num(fh_metrics.get("grossMarginTTM") or deep.get("gross_margin"), 1),
        "op_margin": _safe_num(fh_metrics.get("operatingMarginTTM") or deep.get("op_margin"), 1),
        "ebitda_margin": deep.get("ebitda_margin"),
        "net_margin": _safe_num(fh_metrics.get("netProfitMarginTTM") or deep.get("net_margin"), 1),
        "fcf_margin": _safe_num(deep.get("fcf_margin"), 1),
        "rd_pct": deep.get("rd_pct"),
        "tax_rate_pct": deep.get("tax_rate_pct"),
        "rev_growth": _safe_num(fh_metrics.get("revenueGrowthTTMYoy") or deep.get("rev_growth"), 1),
        "debt_to_equity": _safe_num(fh_metrics.get("totalDebt/totalEquityQuarterly") or deep.get("debt_to_equity"), 2),
        "current_ratio": _safe_num(fh_metrics.get("currentRatioQuarterly") or deep.get("current_ratio"), 2),
        "interest_coverage": deep.get("interest_coverage"),
        "div_yield": div_yield,
        "payout_ratio": deep.get("payout_ratio"),
        "fcf_payout_ratio": deep.get("fcf_payout_ratio"),
        "buyback_yield": buyback_yield,
        "shareholder_yield": shareholder_yield,
        "beta": _safe_num(fh_metrics.get("beta"), 2),
    }

    is_financial = any(k in sector.lower() for k in ("bank", "financ", "insur"))
    health_scores = {}
    if deep.get("piotroski"):
        health_scores["piotroski"] = deep["piotroski"]
    if deep.get("altman_z") and not is_financial:
        health_scores["altman_z"] = deep["altman_z"]
    if metrics.get("interest_coverage") is not None and not is_financial:
        health_scores["interest_coverage"] = metrics["interest_coverage"]

    fair_value = None

    pt = pt_raw
    if pt and pt.get("mean") and price > 0:
        pt = {
            **pt,
            "upside_mean_pct": round(((pt["mean"] / price) - 1) * 100, 1),
            "upside_low_pct": round(((pt["low"] / price) - 1) * 100, 1) if pt.get("low") else None,
            "upside_high_pct": round(((pt["high"] / price) - 1) * 100, 1) if pt.get("high") else None,
        }
    else:
        pt = None

    yf_info = deep.get("company_info") or {}
    bal_sheet = deep.get("balance_sheet")
    share_chg = deep.get("share_change")
    scores = _score_company(metrics, sector)
    rev_dcf = _calc_reverse_dcf(metrics.get("pe"), metrics.get("forward_pe"))
    flags = _build_flags(metrics, scores, earnings, tech if tech else None, bal_sheet, share_chg)

    curated_profile = COMPANY_PROFILES.get(t) or COMPANY_PROFILES.get(display_ticker)
    summary_ru = None
    if not curated_profile:
        ai_prof = _generate_ai_profile(t, name, sector, yf_info.get("summary_en"))
        if ai_prof:
            summary_ru = ai_prof.get("summary_ru")
            curated_profile = {
                "business": ai_prof["business"],
                "moat": ai_prof["moat"],
                "risks": ai_prof["risks"],
            }
    if not summary_ru and yf_info.get("summary_en"):
        summary_ru = _translate_summary_ru(t, name, yf_info.get("summary_en"))

    company_profile = {
        "country": yf_info.get("country") or profile_fh.get("country"),
        "city": yf_info.get("city"),
        "exchange": profile_fh.get("exchange") or market_label,
        "ipo": profile_fh.get("ipo"),
        "website": yf_info.get("website") or profile_fh.get("weburl"),
        "employees": yf_info.get("employees"),
        "executives": yf_info.get("executives", []),
        "summary_ru": summary_ru,
    }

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
        "profile": curated_profile,
        "company_profile": company_profile,
        "splits": deep.get("splits", []),
        "share_stats": deep.get("share_stats"),
        "news": news,
        "flags": flags,
        "scores": scores,
        "health_scores": health_scores,
        "fair_value": fair_value,
        "metrics": metrics,
        "annual_history": deep.get("annual_history", []),
        "cashflow_history": deep.get("cashflow_history", []),
        "balance_history": deep.get("balance_history", []),
        "balance_sheet": bal_sheet,
        "share_change": share_chg,
        "reverse_dcf": rev_dcf,
        "analyst": analyst,
        "price_targets": pt,
        "financial_forecast": fin_fc if fin_fc else None,
        "earnings": earnings,
        "next_earnings": next_earnings,
        "insiders": insiders,
        "peers": peers,
        "technicals": tech if tech else None,
        "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
    }


def analyze_company(raw_ticker: str) -> dict:
    display_ticker = raw_ticker.strip().upper()
    if not display_ticker:
        raise ValueError("Введите тикер компании.")

    full_key = f"full_res_v4:{display_ticker}"
    cached = _cache_get(full_key, FULL_RESULT_TTL_SEC)
    if cached is not None:
        return cached

    with _HEAVY_SEM:
        # Повторная проверка: если пока ждали очередь, другой пользователь уже посчитал этот тикер
        cached = _cache_get(full_key, FULL_RESULT_TTL_SEC)
        if cached is not None:
            return cached
        try:
            result = _compute_company(display_ticker)
            _cache_set(full_key, result)
            return result
        finally:
            gc.collect()


if __name__ == "__main__":
    res = analyze_company("UBER")
    print("OK:", res["name"], "| Profile:", bool(res["profile"]), "| Desc RU:", bool(res["company_profile"]["summary_ru"]))
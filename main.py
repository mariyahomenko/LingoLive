import array
import html
import json
import math
import os
import queue
import re
import shutil
import sys
import threading
import time
import urllib.parse
import urllib.request
import wave
import zipfile
from datetime import datetime
from pathlib import Path

from PyQt5.QtCore import (Qt, QObject, QThread, QTimer, QUrl, QRunnable,
                          QThreadPool, pyqtSignal, pyqtSlot)
from PyQt5.QtGui import QFont, QColor, QPainter, QPen, QTextDocument
from PyQt5.QtWidgets import (QApplication, QMainWindow, QWidget, QFrame,
                             QLabel, QPushButton, QVBoxLayout, QHBoxLayout,
                             QScrollArea, QDialog, QProgressBar, QMessageBox,
                             QFileDialog, QSizePolicy, QProgressDialog,
                             QTextEdit)
try:
    from PyQt5.QtMultimedia import QMediaPlayer, QMediaContent
    PLAYER_OK = True
except Exception:
    QMediaPlayer = QMediaContent = None
    PLAYER_OK = False

# Тяжелые зависимости — опциональны: без них окно все равно откроется
# с понятной подсказкой. Импортируем раздельно: vosk (распознавание)
# может работать, даже если sounddevice (микрофон) не установился.
try:
    import requests
except ImportError:
    requests = None
try:
    import vosk
except Exception:
    vosk = None
try:
    import sounddevice as sd
except Exception:
    sd = None
AUDIO_OK = vosk is not None and sd is not None

# ============================================================
# 1. Константы и тема
# ============================================================
BASE_DIR = Path(__file__).resolve().parent
REC_DIR = BASE_DIR / "recordings"            # записи уроков
TRANSCRIPT_FILE = BASE_DIR / "transcript.json"
MODEL_DIR = BASE_DIR / "models"              # сюда распаковываем/скачиваем
# если моделей нет рядом — проверяем и старое место в домашней папке
HOME_MODEL_DIR = Path.home() / ".lingolive" / "models"
MODEL_SEARCH_DIRS = [MODEL_DIR, HOME_MODEL_DIR]
for d in (REC_DIR, MODEL_DIR, HOME_MODEL_DIR):
    d.mkdir(parents=True, exist_ok=True)

SAMPLE_RATE = 16000
# Для каждой модели — основной источник и зеркала (пробуем по очереди).
MODELS = {
    "ru": ("vosk-model-small-ru-0.22", [
        "https://alphacephei.com/vosk/models/vosk-model-small-ru-0.22.zip",
        "https://huggingface.co/grimso/vosk-models/resolve/main/vosk-model-small-ru-0.22.zip",
        "https://github.com/kercre123/vosk-models/raw/main/vosk-model-small-ru-0.22.zip",
    ]),
    "en": ("vosk-model-small-en-us-0.15", [
        "https://alphacephei.com/vosk/models/vosk-model-small-en-us-0.15.zip",
        "https://huggingface.co/grimso/vosk-models/resolve/main/vosk-model-small-en-us-0.15.zip",
        "https://github.com/kercre123/vosk-models/raw/main/vosk-model-small-en-us-0.15.zip",
    ]),
}

SPEAKER_NAME = {"tutor": "Репетитор", "student": "Ученик"}
SPEAKER_COLOR = {"tutor": "#22d3ee", "student": "#34d399"}

QSS = """
* { font-family: 'Inter', 'Segoe UI', 'Noto Sans', sans-serif; }
QMainWindow, QWidget#root { background: #050810; color: #eef2f6; font-size: 15px; }
QFrame#panel {
    background: #0c1220; border: 1px solid #1a2540; border-radius: 12px;
}
QLabel { background: transparent; }
QLabel.mono { color: #8b98ad; }
QPushButton {
    background: #111a2b; border: 1px solid #1a2540; border-radius: 8px;
    color: #eef2f6; padding: 10px 14px; font-size: 13px;
}
QPushButton:hover:!disabled { border-color: #22d3ee; color: #22d3ee; }
QPushButton:pressed:!disabled { background: #16223a; }
QPushButton:disabled { color: #5c6b84; }
QPushButton[class="primary"] { border-color: #2a7f8f; color: #22d3ee; background: #0e1c26; }
QPushButton[class="danger"]:hover:!disabled { border-color: #f87171; color: #f87171; }
QPushButton[class="seg"] { border-radius: 0; padding: 7px 12px; font-size: 12px; color: #8b98ad; }
QPushButton[class="seg"]:checked { color: #22d3ee; background: #12303a; }
QPushButton#mic {
    border: 2px solid #1a2540; border-radius: 46px;
    min-width: 92px; min-height: 92px; max-width: 92px; max-height: 92px;
    background: #111a2b; color: #8b98ad; font-size: 34px;
}
QPushButton#mic:hover { border-color: #22d3ee; color: #eef2f6; }
QPushButton#mic[live="true"] {
    border-color: #22d3ee; color: #22d3ee; background: #0e2630;
}
QScrollArea { border: none; background: transparent; }
QScrollBar:vertical { background: transparent; width: 6px; }
QScrollBar::handle:vertical { background: #1a2540; border-radius: 3px; min-height: 24px; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }
QProgressBar {
    background: #141d33; border: none; border-radius: 4px;
    min-height: 8px; max-height: 8px;
}
QProgressBar::chunk {
    border-radius: 4px;
    background: qlineargradient(x1:0, y1:0, x2:1, y2:0,
                                stop:0 #22d3ee, stop:1 #34d399);
}
QProgressDialog { background: #0c1220; }
QProgressDialog QLabel { color: #eef2f6; background: transparent; }
QDialog { background: #0c1220; }
QToolTip { background: #111a2b; color: #eef2f6; border: 1px solid #fbbf24; padding: 6px; }
"""

def mono(size=11, bold=False, color="#8b98ad"):
    """Моноширинный шрифт для интерфейсных подписей (pt)."""
    f = QFont("JetBrains Mono")
    f.setStyleHint(QFont.Monospace)
    f.setPointSize(size)
    f.setBold(bold)
    return f

def mono_px(px):
    """Моноширинный шрифт в пикселях — там, где высота считается через QTextDocument."""
    f = QFont("JetBrains Mono")
    f.setStyleHint(QFont.Monospace)
    f.setPixelSize(px)
    return f

def text_px(px):
    f = QFont()
    f.setPixelSize(px)
    return f

def mmss(sec):
    sec = max(0, int(sec))
    return f"{sec // 60:02d}:{sec % 60:02d}"

def detect_lang(text):
    return "ru" if re.search(r"[а-яёА-ЯЁ]", text) else "en"

# ============================================================
# 2. Типовые ошибки английского (те же правила, что в веб-версии)
# ============================================================
THIRD_S = ("go|do|have|want|like|need|know|work|live|play|make|take|get|come|"
           "see|say|think|feel|look|seem|try|use|help|love|hate|eat|drink|speak|"
           "understand|remember|forget|open|close|start|finish|watch|wash|teach|"
           "catch|rain|snow")
IRREG3 = {"do": "does", "have": "has", "go": "goes", "watch": "watches",
          "wash": "washes", "teach": "teaches", "catch": "catches"}
BE = {"i": "am", "you": "are", "he": "is", "she": "is", "we": "are", "they": "are"}

def _third_fix(m):
    verb = m.group(2).lower()
    return f"{m.group(1)} {IRREG3.get(verb, verb + 's')}"

def _be_fix(m):
    subj = m.group(1)
    rest = m.group(0)[len(subj):].strip()
    return f"{subj} {BE[subj.lower()]} {rest}"

def _stem_fix(m):
    verb = m.group(1)
    stem = re.sub(r"(e?s)$", "", verb, flags=re.I)
    stem = re.sub(r"i$", "y", stem)
    return "doesn't " + stem

ERR_RULES = [
    (re.compile(r"\b(he|she|it)\s+(?:don't|dont)\b", re.I),
     lambda m: re.sub(r"don'?t", "doesn't", m.group(0), flags=re.I),
     "С he/she/it используется doesn't, а не don't"),
    (re.compile(r"\b(I|you|we|they)\s+(?:doesn't|doesnt)\b", re.I),
     lambda m: re.sub(r"doesn'?t", "don't", m.group(0), flags=re.I),
     "С I/you/we/they используется don't, а не doesn't"),
    (re.compile(rf"\b(he|she|it)\s+({THIRD_S})\b", re.I), _third_fix,
     "Третье лицо ед. ч.: к глаголу добавляется -s/-es (he goes, she likes)"),
    (re.compile(r"\bI\s+am\s+agree\b", re.I),
     lambda m: "I agree", "Agree — глагол: «I agree», без am"),
    (re.compile(r"\bmore\s+(better|worse|easier|harder|faster|slower|bigger|smaller)\b", re.I),
     lambda m: m.group(1), "Сравнительная степень уже в слове: better, а не more better"),
    (re.compile(r"\bpeoples\b", re.I),
     lambda m: "people", "People — уже множественное число, без -s"),
    (re.compile(r"\binformations\b", re.I),
     lambda m: "information", "Information — неисчисляемое, без множественного числа"),
    (re.compile(r"\badvices\b", re.I),
     lambda m: "advice", "Advice — неисчисляемое, без множественного числа"),
    (re.compile(r"\ba\s+((?!niversity|nique|ser|ro?pe|ne\b|niform)[aeiou]\w*)", re.I),
     lambda m: "an " + m.group(1), "Перед гласным звуком — артикль an"),
    (re.compile(r"\ban\s+((?!our|onest|onor|eir\b)[bcdfghjklmnpqrstvwxz]\w*)", re.I),
     lambda m: "a " + m.group(1), "Перед согласным звуком — артикль a"),
    (re.compile(r"\b(?:don't|dont|doesn't|doesnt|didn't|didnt)\s+"
                r"(?:\w+\s+)?(?:nothing|nobody|no one|never)\b", re.I),
     lambda m: m.group(0),
     "Двойное отрицание: в английском достаточно одного (don't know anything)"),
    (re.compile(r"\bmuch\s+(people|things|books|friends|words|mistakes|questions)\b", re.I),
     lambda m: "many " + m.group(1),
     "С исчисляемыми существительными — many, а не much"),
    (re.compile(r"\bdoesn't\s+(goes|does|wants|likes|needs|knows|works|lives|plays|"
                r"makes|takes|gets|comes|sees|says|thinks|feels|looks|seems|tries|"
                r"uses|helps|loves|hates|eats|drinks|speaks|understands|watches|teaches)\b", re.I),
     _stem_fix, "После doesn't — начальная форма глагола без -s"),
    (re.compile(r"\b(I|you|he|she|we|they)\s+(?:very\s+)?"
                r"(?:happy|sad|tired|busy|ready|glad|sorry|hungry|angry|afraid|fine|okay|ok)\b", re.I),
     _be_fix, "Пропущен глагол to be: I am happy, she is tired"),
    (re.compile(r"\bi\b"),
     lambda m: "I", "Местоимение I всегда пишется с заглавной буквы"),
]

def analyze_errors(text):
    """Возвращает (html со спанами, список ошибок {bad, fix, tip})."""
    found = []
    for rx, fix_fn, tip in ERR_RULES:
        for m in rx.finditer(text):
            start, end = m.span()
            if any(start < f["end"] and end > f["start"] for f in found):
                continue
            found.append({"start": start, "end": end, "bad": m.group(0),
                          "fix": fix_fn(m), "tip": tip})
    found.sort(key=lambda f: f["start"])
    parts, pos = [], 0
    for f in found:
        parts.append(html.escape(text[pos:f["start"]]))
        parts.append('<span style="background-color:#3a2f12; color:#fbbf24;">'
                     + html.escape(f["bad"]) + "</span>")
        pos = f["end"]
    parts.append(html.escape(text[pos:]))
    return "".join(parts), found

# ============================================================
# 3. Оценка уровня английского ученика
# ============================================================
CONNECTORS = ["because", "but", "so", "however", "although", "first", "then",
              "after that", "also", "for example", "i think", "i believe",
              "in my opinion", "going to", "would", "could", "have been", "if "]

def compute_assessment(utterances):
    lines = [u for u in utterances
             if u["speaker"] == "student" and u["lang"] == "en"]
    text = " ".join(u["orig"] for u in lines)
    words = [w for w in re.split(r"[^a-z']+", text.lower()) if len(w) > 1]
    n = len(words)
    diversity = len(set(words)) / n if n else 0.0
    sentences = [s.strip() for s in re.split(r"[.!?…]+", text) if s.strip()]
    avg_len = n / len(sentences) if sentences else float(n)
    errors = sum(len(u["errors"]) for u in lines)
    pron = sum(len(u.get("pron") or []) for u in lines)
    err100 = errors / n * 100 if n else 0.0
    low = " " + text.lower() + " "
    used_conn = sum(1 for c in CONNECTORS if c in low)

    m_len = min(100, max(0, (avg_len - 3) / 9 * 100))
    m_div = min(100, max(0, (diversity - 0.35) / 0.35 * 100))
    m_gram = max(0, 100 - err100 * 8)
    m_conn = min(100, used_conn / 6 * 100)
    score = round(m_len * 0.25 + m_div * 0.25 + m_gram * 0.3 + m_conn * 0.2)

    if score < 20:
        grade, note = "A1", "Начальный уровень. Простые слова и короткие фразы."
    elif score < 38:
        grade, note = "A2", "Элементарный уровень. Простые фразы на бытовые темы, заметные ошибки."
    elif score < 58:
        grade, note = "B1", "Средний уровень. Связная речь на знакомые темы, ошибки не мешают пониманию."
    elif score < 78:
        grade, note = "B2", "Уверенный уровень. Развёрнутые фразы, хороший словарный запас, ошибки немногочисленны."
    else:
        grade, note = "C1", "Продвинутый уровень. Свободная спонтанная речь с богатым словарём."

    tips = []
    if m_gram < 60:
        tips.append("Главная зона роста — <b>грамматика</b>: обратите внимание "
                    "на подчёркнутые ошибки в стенограмме.")
    if m_len < 45:
        tips.append("Фразы короткие. Отвечайте развёрнуто: добавляйте причины "
                    "(<b>because…</b>) и примеры (<b>for example…</b>).")
    if m_div < 45:
        tips.append("Словарь повторяется. Учите синонимы к частым словам "
                    "(good → great, excellent, amazing).")
    if m_conn < 40:
        tips.append("Мало связующих слов. Используйте <b>however, although, "
                    "first / then / after that</b> — речь станет связнее.")
    if pron >= 3:
        tips.append(f"Отмечено слов с неуверенным произношением: <b>{pron}</b>. "
                    "Проговорите их вслух по транскрипции в стенограмме.")
    if not tips:
        tips.append("Отличная работа! Держите темп: развёрнутые ответы и новая "
                    "лексика закрепят результат.")
    if n < 30:
        tips.append("Слов пока мало — оценка очень грубая. Поговорите подольше "
                    "для точности.")
    return {"grade": grade, "note": note, "score": score,
            "bars": [("Грамматика", round(m_gram)), ("Длина фраз", round(m_len)),
                     ("Словарь", round(m_div)), ("Связность", round(m_conn))],
            "tips": tips, "words": n, "errors": errors, "pron": pron}

# ============================================================
# 4. Перевод: Google gtx, запасной — MyMemory
# ============================================================
def tr_google(text, src, dst):
    r = requests.get(
        "https://translate.googleapis.com/translate_a/single",
        params={"client": "gtx", "sl": src, "tl": dst, "dt": "t", "q": text},
        timeout=10)
    r.raise_for_status()
    data = r.json()
    out = "".join(seg[0] for seg in (data[0] or []) if seg and seg[0])
    out = html.unescape(out).strip()
    if not out:
        raise ValueError("пустой перевод")
    return out

def tr_mymemory(text, src, dst):
    r = requests.get(
        "https://api.mymemory.translated.net/get",
        params={"q": text, "langpair": f"{src}|{dst}"}, timeout=10)
    r.raise_for_status()
    t = (r.json().get("responseData") or {}).get("translatedText") or ""
    t = html.unescape(t).strip()
    if not t or "MYMEMORY WARNING" in t.upper():
        raise ValueError("лимит MyMemory")
    return t

def translate(text, src, dst):
    if requests is None:
        raise RuntimeError("нет модуля requests")
    result = None
    try:
        result = tr_google(text, src, dst)
    except Exception:
        pass
    # защита от мусора: перевод не должен дословно совпадать с оригиналом
    if result is None or result.strip().lower() == text.strip().lower():
        try:
            alt = tr_mymemory(text, src, dst)
            if result is None or alt.strip().lower() != text.strip().lower():
                result = alt
        except Exception:
            if result is None:
                raise
    if result is None:
        raise RuntimeError("оба сервиса перевода недоступны")
    return result

# Фонетическая транскрипция (опциональные зависимости):
# английский — eng_to_ipa (словарь CMU с ударениями),
# русский — epitran (rus-Cyrl)
try:
    import eng_to_ipa as _ipa
except Exception:
    _ipa = None
try:
    import epitran as _epitran
    _epi_ru = _epitran.Epitran("rus-Cyrl")
except Exception:
    _epi_ru = None

_IPA_EDGE = " .,!?:;\"()[]—–-…«»"


def _ipa_word(lang, word):
    """IPA одного слова; пустая строка, если слово неизвестно словарю
    или библиотека не установлена."""
    w = word.strip(_IPA_EDGE).lower()
    if not w:
        return ""
    try:
        if lang == "en" and _ipa is not None:
            res = _ipa.convert(w)
            return "" if "*" in res else res
        if lang == "ru" and _epi_ru is not None:
            return _epi_ru.transliterate(w)
    except Exception:
        pass
    return ""


# Порог уверенности Vosk: ниже него звучание слова заметно отличается от
# эталонной (словарной) формы — кандидат в ошибки произношения.
PRON_CONF = 0.45




def phonetics(lang, text, words=None):
    """Пословная IPA-транскрипция фразы: /oʊˈkeɪ wi ˈstartɪŋ/.

    Транскрипция строится по словам, которые модель РЕАЛЬНО услышала
    (words — пословный разбор Vosk: [(слово, уверенность)]); слова, в
    которых модель не уверена, помечаются знаком '?'. Без words текст
    просто делится на слова. Работает и для английской, и для русской
    речи — язык берётся из результата распознавания.
    """
    if lang not in ("en", "ru"):
        return ""
    if not words:
        words = [(w, 1.0) for w in text.split()]
    parts = []
    for word, conf in words:
        ipa_w = _ipa_word(lang, word)
        if not ipa_w:
            continue
        if conf < PRON_CONF:
            ipa_w += "?"
        parts.append(ipa_w)
    return "/" + " ".join(parts) + "/" if parts else ""

def pron_warnings(lang, speaker, words):
    """Слова, произнесённые с ошибкой (для английской речи ученика).

    Офлайн-модель уровня Vosk не умеет записывать, КАК именно прозвучало
    слово, — она выдаёт ближайшее словарное слово и степень уверенности.
    Низкая уверенность на узнанном слове означает, что его звучание
    отклонялось от нормы: это и есть фиксируемая ошибка произношения.
    Возвращает список таких слов (могут повторяться).
    """
    if speaker != "student" or lang != "en" or not words:
        return []
    return [w for w, conf in words
            if conf < PRON_CONF and re.fullmatch(r"[A-Za-z']+", w)]

# ============================================================
# 5. Фоновые задачи
# ============================================================
class ModelLoader(QThread):
    """Скачивает и распаковывает модели Vosk при первом запуске.
    only — подмножество MODELS для точечной загрузки."""
    progress = pyqtSignal(int, str)
    done = pyqtSignal(dict)      # {"ru": Model, "en": Model}
    failed = pyqtSignal(str)

    def __init__(self, only=None):
        super().__init__()
        self.only = only

    def run(self):
        try:
            models = {}
            for lang, (name, urls) in (self.only or MODELS).items():
                model = self._load_named(name, urls)
                if model is None:
                    raise RuntimeError(f"модель {name} есть, но не читается")
                models[lang] = model
            self.done.emit(models)
        except Exception as e:
            self.failed.emit(str(e))

    def _load_named(self, name, urls):
        # 1) уже распакованная модель: рядом с программой или в ~/.lingolive
        for d in MODEL_SEARCH_DIRS:
            model = self._try_load(d / name)
            if model is not None:
                print(f"[lingolive] модель найдена: {d / name}", flush=True)
                return model
        # 2) zip, принесённый пользователем: в models/, в корне проекта
        #    или в старом расположении — распакуем в ./models проекта
        for zp in (MODEL_DIR / (name + ".zip"),
                   BASE_DIR / (name + ".zip"),
                   HOME_MODEL_DIR / (name + ".zip")):
            if zp.exists() and self._unpack(zp):
                model = self._try_load(MODEL_DIR / name)
                if model is not None:
                    return model
        # 3) скачиваем сами
        self._download(urls, name)
        return self._try_load(MODEL_DIR / name)

    def _try_load(self, target):
        if not target.exists():
            return None
        try:
            self.progress.emit(-1, "Загружаю модель в память…")
            return vosk.Model(str(target))
        except Exception:
            return None

    def _unpack(self, zip_path):
        """Распаковывает zip, принесённый пользователем вручную."""
        try:
            self.progress.emit(-1, "Распаковываю скачанный вами файл…")
            with zipfile.ZipFile(zip_path) as z:
                z.extractall(MODEL_DIR)
            zip_path.unlink(missing_ok=True)
            return True
        except Exception:
            return False

    def _download(self, urls, name):
        """Перебираем источники: основной сайт и зеркала."""
        shutil.rmtree(MODEL_DIR / name, ignore_errors=True)  # битая распаковка
        zip_path = MODEL_DIR / (name + ".zip")
        errors = []
        for url in urls:
            host = urllib.parse.urlparse(url).netloc
            try:
                self.progress.emit(0, f"Источник: {host}")
                if requests is not None:
                    self._download_requests(url, zip_path)
                else:
                    self._download_urllib(url, zip_path)
                self.progress.emit(-1, "Распаковываю модель…")
                with zipfile.ZipFile(zip_path) as z:
                    z.extractall(MODEL_DIR)
                zip_path.unlink(missing_ok=True)
                return
            except Exception as e:
                errors.append(f"{host}: {e}")
                zip_path.unlink(missing_ok=True)
        raise RuntimeError("все источники недоступны.\n" + "\n".join(errors))

    def _download_requests(self, url, zip_path):
        """Потоковое скачивание с короткими таймаутами — не висим молча."""
        with requests.get(url, stream=True, timeout=(10, 45)) as r:
            r.raise_for_status()
            total = int(r.headers.get("content-length") or 0)
            done = 0
            with open(zip_path, "wb") as f:
                for chunk in r.iter_content(chunk_size=1 << 18):
                    f.write(chunk)
                    done += len(chunk)
                    if total:
                        self.progress.emit(
                            min(99, done * 100 // total),
                            f"Скачиваю модель ({done / 1e6:.0f} из "
                            f"{total / 1e6:.0f} МБ)…")

    def _download_urllib(self, url, zip_path):
        import socket
        socket.setdefaulttimeout(45)

        def hook(done_blocks, block_size, total):
            if total > 0:
                pct = min(99, int(done_blocks * block_size * 100 / total))
                mb = done_blocks * block_size / 1e6
                self.progress.emit(
                    pct, f"Скачиваю модель ({mb:.0f} из {total / 1e6:.0f} МБ)…")

        urllib.request.urlretrieve(url, zip_path, hook)


def _vosk_json(raw):
    """Словарь из ответа Vosk. Некоторые сборки выдают JSON с огрехами
    (висячие запятые перед } или ]) — сначала пробуем как есть,
    потом чиним запятые."""
    try:
        return json.loads(raw)
    except Exception:
        pass
    try:
        fixed = re.sub(r",\s*([}\]])", r"\1", raw)
        return json.loads(fixed)
    except Exception:
        return {}


def _vosk_text(raw, key):
    """Поле ("text"/"partial") из ответа Vosk — фраза не теряется никогда."""
    d = _vosk_json(raw)
    if d:
        return (d.get(key) or "").strip()
    print(f"[lingolive] нестандартный ответ Vosk: {raw[:200]!r}", flush=True)
    m = re.search(r'"' + key + r'"\s*:\s*"((?:[^"\\]|\\.)*)"', raw)
    if not m:
        return ""
    try:
        return json.loads('"' + m.group(1) + '"').strip()
    except Exception:
        return m.group(1).strip()


def _vosk_words(raw):
    """Пословный разбор Vosk: [(слово, уверенность 0..1)] — по нему
    строится транскрипция «как услышала модель»."""
    words = []
    for w in _vosk_json(raw).get("result") or []:
        word = (w.get("word") or "").strip()
        if word:
            words.append((word, float(w.get("conf", 1.0))))
    return words


def _avg_conf(result_json):
    """Средняя уверенность распознавания (0..1) из пословного результата Vosk."""
    words = result_json.get("result") or []
    if not words:
        return 0.0
    return sum(w.get("conf", 0.0) for w in words) / len(words)


class SpeechWorker(QObject):
    """Микрофон -> Vosk + запись в WAV.

    Сознательно БЕЗ QThread и qt-слотов: обычный python-поток читает
    очередь, а переключение языка — простой атрибут, который поток
    подхватывает на следующем блоке. Так исключены все проблемы доставки
    сигналов между потоками. При остановке очередь дораспознаётся до конца,
    а незакрытая фраза принудительно сбрасывается через FinalResult —
    ничего не теряется. Диагностика печатается в терминал: [lingolive].
    """
    partial = pyqtSignal(str)
    final = pyqtSignal(str, str, object, object)
    # (lang, text, аудио, слова [(слово, уверенность)])
    level = pyqtSignal(float)
    error = pyqtSignal(str)
    finished = pyqtSignal(str)             # путь к записанному WAV

    QUEUE_MAX = 60                         # ~15 секунд звука в запасе
    # если Vosk не находит паузу за столько секунд — закрываем фразу сами
    MAX_UTTERANCE_BYTES = 8 * SAMPLE_RATE * 2

    def __init__(self, recognizers, wav_path, active_lang="ru"):
        super().__init__()
        self.recs = recognizers            # {"ru": KaldiRecognizer, "en": ...}
        self.active_lang = active_lang     # меняется из GUI напрямую
        self.wav_path = str(wav_path)
        self.q = queue.Queue(maxsize=self.QUEUE_MAX)
        self.cur_audio = bytearray()       # аудио текущей (незакрытой) фразы
        self._stop = False
        self.th = None

    def start(self):
        self._stop = False
        self.th = threading.Thread(target=self._run, daemon=True,
                                   name="lingolive-speech")
        self.th.start()

    def stop(self):
        self._stop = True

    def _run(self):
        try:
            wf = wave.open(self.wav_path, "wb")
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(SAMPLE_RATE)
        except Exception as e:
            self.error.emit(f"Не удалось создать файл записи: {e}")
            self.finished.emit(self.wav_path)
            return

        def callback(indata, frames, time_info, status):
            # колбэк должен быть мгновенным — запись, очередь, уровень
            buf = bytes(indata)
            try:
                wf.writeframes(buf)
            except Exception:
                pass
            try:
                self.q.put_nowait(buf)
            except queue.Full:
                # не успеваем распознавать — выбрасываем самый старый
                # буфер, чтобы оставаться в реальном времени
                try:
                    self.q.get_nowait()
                    self.q.put_nowait(buf)
                except Exception:
                    pass
            samples = array.array("h")
            samples.frombytes(buf)
            if samples:
                rms = math.sqrt(sum(s * s for s in samples) / len(samples))
                self.level.emit(min(1.0, rms / 9000.0))

        try:
            stream = sd.RawInputStream(samplerate=SAMPLE_RATE, blocksize=4000,
                                       dtype="int16", channels=1,
                                       callback=callback)
            stream.start()
        except Exception as e:
            try:
                wf.close()
            except Exception:
                pass
            self.error.emit(f"Микрофон недоступен: {e}")
            self.finished.emit(self.wav_path)
            return
        print(f"[lingolive] микрофон открыт "
              f"(устройство {sd.default.device}, {int(stream.samplerate)} Гц), "
              f"распознаю: {self.active_lang}", flush=True)

        rec = self.recs[self.active_lang]
        nblocks = 0
        while not self._stop:
            try:
                buf = self.q.get(timeout=0.1)
            except queue.Empty:
                continue
            nblocks += 1
            if nblocks == 1:
                print("[lingolive] звук пошёл — распознавание работает",
                      flush=True)
            elif nblocks % 200 == 0:
                print(f"[lingolive] обработано {nblocks} блоков, "
                      f"очередь {self.q.qsize()}", flush=True)
            # подхват переключения языка из GUI (простой атрибут)
            lang = self.active_lang
            new_rec = self.recs.get(lang)
            if new_rec is not None and new_rec is not rec:
                rec = new_rec
                try:
                    rec.Reset()
                except Exception:
                    pass
                self.cur_audio.clear()
                print(f"[lingolive] язык распознавания: {lang}", flush=True)
            self.cur_audio += buf
            try:
                if rec.AcceptWaveform(buf):
                    audio = bytes(self.cur_audio)
                    self.cur_audio.clear()
                    raw = rec.Result()
                    text = _vosk_text(raw, "text")
                    words = _vosk_words(raw)
                    if text:
                        print(f"[lingolive] фраза ({lang}): {text}",
                              flush=True)
                        self.final.emit(lang, text, audio, words)
                else:
                    part = _vosk_text(rec.PartialResult(), "partial")
                    if part:
                        self.partial.emit(part)
                    if len(self.cur_audio) >= self.MAX_UTTERANCE_BYTES:
                        # Vosk долго не находит паузу (шумный микрофон) —
                        # закрываем фразу принудительно, реплика не теряется
                        audio = bytes(self.cur_audio)
                        self.cur_audio.clear()
                        raw = rec.FinalResult()
                        text = _vosk_text(raw, "text")
                        words = _vosk_words(raw)
                        try:
                            rec.Reset()
                        except Exception:
                            pass
                        if text:
                            print(f"[lingolive] фраза ({lang}, "
                                  f"принудительно): {text}", flush=True)
                            self.final.emit(lang, text, audio, words)
            except Exception as e:
                print(f"[lingolive] сбой распознавания: {e}", flush=True)

        # --- стоп: сначала дораспознать остаток очереди ---
        try:
            while True:
                buf = self.q.get_nowait()
                self.cur_audio += buf
                try:
                    rec.AcceptWaveform(buf)
                except Exception:
                    pass
        except queue.Empty:
            pass
        # принудительно закрыть незаконченную фразу — она НЕ потеряется
        raw = rec.FinalResult()
        text = _vosk_text(raw, "text")
        words = _vosk_words(raw)
        if text:
            print(f"[lingolive] фраза при остановке: {text}", flush=True)
            self.final.emit(self.active_lang, text,
                            bytes(self.cur_audio), words)
        self.cur_audio.clear()

        try:
            stream.stop()
            stream.close()
        except Exception:
            pass
        try:
            wf.close()
        except Exception:
            pass
        print(f"[lingolive] запись сохранена: {self.wav_path}", flush=True)
        self.finished.emit(self.wav_path)


class TranslateSignals(QObject):
    done = pyqtSignal(int, str)
    failed = pyqtSignal(int)

class TranslateJob(QRunnable):
    """Одна реплика -> перевод в пуле потоков, GUI не блокируется."""
    def __init__(self, uid, text, src, dst):
        super().__init__()
        self.uid, self.text, self.src, self.dst = uid, text, src, dst
        self.signals = TranslateSignals()

    def run(self):
        try:
            text = translate(self.text, self.src, self.dst)
            try:
                self.signals.done.emit(self.uid, text)
            except RuntimeError:
                pass   # окно уже закрывается
        except Exception:
            try:
                self.signals.failed.emit(self.uid)
            except RuntimeError:
                pass   # окно уже закрывается


class RecheckSignals(QObject):
    corrected = pyqtSignal(int, str, str, object)   # (uid, lang, text, слова)
    checked = pyqtSignal(str)   # какой язык победил — для авто-слежения

class RecheckJob(QRunnable):
    """Второе мнение: обе модели офлайн слушают уже распознанную фразу.

    Если другая модель увереннее — значит, фразу признали не тем языком
    (например, английскую речь — русской моделью «транслитом»),
    и интерфейс исправляет реплику. Работает в фоне, не нагружая микрофон.
    """
    def __init__(self, uid, audio, models, first_lang):
        super().__init__()
        self.uid, self.audio, self.models = uid, audio, models
        self.first_lang = first_lang
        self.signals = RecheckSignals()

    def run(self):
        try:
            best = None
            for lang, model in self.models.items():
                rec = vosk.KaldiRecognizer(model, SAMPLE_RATE)
                rec.SetWords(True)
                step = 8000 * 2          # байт int16 за порцию
                for i in range(0, len(self.audio), step):
                    rec.AcceptWaveform(self.audio[i:i + step])
                res = _vosk_json(rec.FinalResult())
                text = res.get("text", "").strip()
                if text:
                    conf = _avg_conf(res)
                    words = [(w.get("word", "").strip(),
                              float(w.get("conf", 1.0)))
                             for w in res.get("result") or []
                             if w.get("word")]
                    if best is None or conf > best[2]:
                        best = (lang, text, conf, words)
            if best and best[1]:
                try:
                    self.signals.checked.emit(best[0])
                except RuntimeError:
                    pass
                # исправляем реплику, только если победил ДРУГОЙ язык
                if best[0] != self.first_lang:
                    try:
                        self.signals.corrected.emit(self.uid, best[0],
                                                    best[1], best[3])
                    except RuntimeError:
                        pass
        except Exception:
            pass


# ============================================================
# 6. Виджеты
# ============================================================
class LiveWave(QWidget):
    """Живой осциллограф микрофона (кольцевой буфер уровней)."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.levels = [0.0] * 180
        self.setMinimumHeight(90)
        self.setAttribute(Qt.WA_TransparentForMouseEvents)

    @pyqtSlot(float)
    def push(self, v):
        self.levels.append(v)
        self.levels.pop(0)
        self.update()

    def clear(self):
        self.levels = [0.0] * 180
        self.update()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        w, h = self.width(), self.height()
        mid = h / 2
        n = len(self.levels)
        pen = QPen(QColor(34, 211, 238, 220), 1.6)
        p.setPen(pen)
        prev = None
        for i, v in enumerate(self.levels):
            x = i * w / (n - 1)
            y = mid - v * (mid - 4)
            if prev:
                p.drawLine(int(prev[0]), int(prev[1]), int(x), int(2 * mid - y if False else y))
            prev = (x, y)
        p.end()


class SeekWave(QWidget):
    """Статическая волна записи с перемоткой по клику/драгу."""
    seeked = pyqtSignal(float)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.peaks = []
        self.frac = 0.0
        self.setMinimumHeight(48)
        self.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Fixed)
        self.setCursor(Qt.PointingHandCursor)

    def set_peaks(self, peaks):
        self.peaks = peaks
        self.frac = 0.0
        self.update()

    def set_frac(self, frac):
        self.frac = max(0.0, min(1.0, frac))
        self.update()

    def _emit(self, pos):
        if self.peaks:
            self.seeked.emit(max(0.0, min(1.0, pos.x() / max(1, self.width()))))

    def mousePressEvent(self, e):
        self._emit(e)

    def mouseMoveEvent(self, e):
        if e.buttons() & Qt.LeftButton:
            self._emit(e)

    def paintEvent(self, _):
        p = QPainter(self)
        w, h = self.width(), self.height()
        p.fillRect(0, 0, w, h, QColor(12, 18, 32))
        if not self.peaks:
            p.fillRect(0, h // 2 - 1, w, 2, QColor(26, 37, 64))
            p.end()
            return
        bw = w / len(self.peaks)
        for i, v in enumerate(self.peaks):
            bh = max(2, v * (h - 6))
            color = QColor(34, 211, 238) if i / len(self.peaks) <= self.frac else QColor(26, 37, 64)
            p.fillRect(int(i * bw), int((h - bh) / 2),
                       max(1, int(bw) - 1), int(bh), color)
        p.end()


class Bubble(QFrame):
    """Одна реплика в стенограмме: мета, оригинал, перевод."""
    flipped = pyqtSignal(int)
    retry = pyqtSignal(int)

    def __init__(self, utt, parent=None):
        super().__init__(parent)
        self.utt = utt
        accent = SPEAKER_COLOR[utt["speaker"]]
        side = "right" if utt["speaker"] == "tutor" else "left"
        radius = ("12px 4px 12px 12px" if side == "right"
                  else "4px 12px 12px 12px")
        self.setStyleSheet(
            f"Bubble {{ background: #111a2b; border: 1px solid #1a2540;"
            f" border-{side}: 3px solid {accent}; border-radius: {radius}; }}"
            "QLabel { border: none; }")
        self.setMaximumWidth(330)
        self.setSizePolicy(QSizePolicy.Maximum, QSizePolicy.Minimum)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 8, 10, 8)
        lay.setSpacing(3)
        # высота пузыря всегда равна высоте содержимого — иначе
        # колонка стенограммы сжимает пузыри и обрезает текст
        lay.setSizeConstraint(QVBoxLayout.SetMinimumSize)

        meta = QHBoxLayout()
        self.name_lbl = QLabel(SPEAKER_NAME[utt["speaker"]].upper())
        self.name_lbl.setFont(mono(8, True))
        self.name_lbl.setStyleSheet(f"color: {accent};")
        time_lbl = QLabel(mmss(utt["ts"]))
        time_lbl.setFont(mono(8))
        time_lbl.setStyleSheet("color: #5c6b84;")
        flip = QPushButton("⇄")
        flip.setFixedSize(26, 20)
        flip.setStyleSheet("font-size: 12px; padding: 0; color: #5c6b84;")
        flip.setToolTip("Поменять спикера")
        flip.clicked.connect(lambda: self.flipped.emit(utt["id"]))
        meta.addWidget(self.name_lbl)
        meta.addWidget(time_lbl)
        meta.addStretch(1)
        meta.addWidget(flip)
        lay.addLayout(meta)

        orig_html, _ = analyze_errors(utt["orig"]) if utt["errors"] else (html.escape(utt["orig"]), [])
        self.orig_lbl = QLabel(orig_html)
        self.orig_lbl.setTextFormat(Qt.RichText)
        self.orig_lbl.setWordWrap(True)
        self.orig_lbl.setFont(text_px(15))
        self.orig_lbl.setStyleSheet("color: #eef2f6;")
        self.orig_lbl.setTextInteractionFlags(Qt.TextSelectableByMouse)
        lay.addWidget(self.orig_lbl)

        # фонетическая транскрипция английской реплики (если доступна)
        ipa_text = utt.get("ipa") or ""
        if not ipa_text and utt["lang"] == "en":
            ipa_text = phonetics(utt["orig"])
            utt["ipa"] = ipa_text
        self.ipa_lbl = None
        if ipa_text:
            self.ipa_lbl = QLabel(ipa_text)
            self.ipa_lbl.setWordWrap(True)
            self.ipa_lbl.setFont(text_px(12))  # в моноширинном может не быть IPA-глифов
            self.ipa_lbl.setStyleSheet("color: #7fa8bd;")
            self.ipa_lbl.setTextInteractionFlags(Qt.TextSelectableByMouse)
            self.ipa_lbl.setToolTip(
                "Транскрипция построена по словам, которые услышала модель.\n"
                "Знак '?' — слово распознано неуверенно (могло быть иным).")
            lay.addWidget(self.ipa_lbl)

        # метка ошибок произношения (заполняется ниже через set_pron)
        self.pron_lbl = None

        self.trans_lbl = QLabel("перевожу…")
        self.trans_lbl.setWordWrap(True)
        self.trans_lbl.setFont(mono_px(11))
        self.trans_lbl.setStyleSheet("color: #5c6b84;")
        self.trans_lbl.setTextInteractionFlags(Qt.TextBrowserInteraction)
        self.trans_lbl.linkActivated.connect(self._link)
        lay.addWidget(self.trans_lbl)

        if utt["errors"]:
            lines = [f"• «{e['bad']}» — {e['tip']}"
                     + (f" → {e['fix']}" if e["fix"] != e["bad"] else "")
                     for e in utt["errors"]]
            self.setToolTip("Ошибки ученика:\n" + "\n".join(lines))
        self.set_pron(utt.get("pron"))
        self._fit()

    TEXT_WIDTH = 300  # фиксированная ширина текста — для точного расчёта высоты

    def _fit(self):
        """Точная высота меток с переносами — через QTextDocument."""
        labels = [self.orig_lbl, self.trans_lbl]
        if self.ipa_lbl is not None:
            labels.append(self.ipa_lbl)
        if self.pron_lbl is not None:
            labels.append(self.pron_lbl)
        for lbl in labels:
            lbl.setFixedWidth(self.TEXT_WIDTH)
            doc = QTextDocument()
            doc.setDefaultFont(lbl.font())
            doc.setHtml(lbl.text())
            doc.setTextWidth(self.TEXT_WIDTH)
            lbl.setMinimumHeight(int(doc.size().height()) + 12)
        # уведомить внешние layout'ы, что подсказка размера изменилась
        self.updateGeometry()

    def set_pron(self, pron):
        """Пометка ошибок произношения: список слов или пусто/None."""
        self.utt["pron"] = list(pron or [])
        if self.utt["pron"]:
            txt = ("⚠ произношение: "
                   + ", ".join(f"«{w}»" for w in self.utt["pron"]))
            if self.pron_lbl is None:
                self.pron_lbl = QLabel(txt)
                self.pron_lbl.setWordWrap(True)
                self.pron_lbl.setFont(text_px(11))
                self.pron_lbl.setStyleSheet("color: #fbbf24;")
                self.pron_lbl.setTextInteractionFlags(Qt.TextSelectableByMouse)
                self.pron_lbl.setToolTip(
                    "Эти слова прозвучали неотчётливо: их звучание заметно\n"
                    "отличается от эталонной формы — вероятная ошибка\n"
                    "произношения. Сверьтесь с транскрипцией выше.")
                lay = self.layout()
                after = (self.ipa_lbl if self.ipa_lbl is not None
                         else self.orig_lbl)
                lay.insertWidget(lay.indexOf(after) + 1, self.pron_lbl)
            else:
                self.pron_lbl.setText(txt)
        elif self.pron_lbl is not None:
            self.pron_lbl.deleteLater()
            self.pron_lbl = None
        self._fit()

    def _link(self, link):
        if link == "retry":
            self.set_pending()
            self.retry.emit(self.utt["id"])

    def set_pending(self):
        self.trans_lbl.setText("перевожу…")
        self.trans_lbl.setFont(mono_px(11))
        self.trans_lbl.setStyleSheet("color: #5c6b84;")
        self._fit()

    def set_translation(self, text):
        accent = SPEAKER_COLOR[self.utt["speaker"]]
        self.trans_lbl.setFont(text_px(14))
        self.trans_lbl.setText(html.escape(text))
        self.trans_lbl.setStyleSheet(f"color: {accent};")
        self._fit()

    def set_orig(self, text, errors, ipa_text, pron=None):
        """«Второе мнение» исправило реплику — перерисовать оригинал."""
        self.utt["orig"] = text
        self.utt["errors"] = errors
        orig_html, _ = analyze_errors(text) if errors else (html.escape(text), [])
        self.orig_lbl.setText(orig_html)
        if ipa_text:
            if self.ipa_lbl is None:
                self.ipa_lbl = QLabel(ipa_text)
                self.ipa_lbl.setWordWrap(True)
                self.ipa_lbl.setFont(text_px(12))
                self.ipa_lbl.setStyleSheet("color: #7fa8bd;")
                self.ipa_lbl.setTextInteractionFlags(Qt.TextSelectableByMouse)
                self.ipa_lbl.setToolTip(
                    "Транскрипция построена по словам, которые услышала модель.\n"
                    "Знак '?' — слово распознано неуверенно (могло быть иным).")
                lay = self.layout()
                lay.insertWidget(lay.indexOf(self.orig_lbl) + 1, self.ipa_lbl)
            else:
                self.ipa_lbl.setText(ipa_text)
        elif self.ipa_lbl is not None:
            self.ipa_lbl.deleteLater()
            self.ipa_lbl = None
        if errors:
            lines = [f"• «{e['bad']}» — {e['tip']}"
                     + (f" → {e['fix']}" if e["fix"] != e["bad"] else "")
                     for e in errors]
            self.setToolTip("Ошибки ученика:\n" + "\n".join(lines))
        else:
            self.setToolTip("")
        self.set_pron(pron)
        self._fit()

    def set_failed(self):
        self.trans_lbl.setFont(mono_px(11))
        self.trans_lbl.setText('<a href="retry" style="color:#f87171;">'
                               "перевод недоступен — нажмите, чтобы повторить</a>")
        self._fit()

    def restyle(self):
        """После смены спикера перекрашиваем пузырь."""
        accent = SPEAKER_COLOR[self.utt["speaker"]]
        side = "right" if self.utt["speaker"] == "tutor" else "left"
        radius = ("12px 4px 12px 12px" if side == "right"
                  else "4px 12px 12px 12px")
        self.setStyleSheet(
            f"Bubble {{ background: #111a2b; border: 1px solid #1a2540;"
            f" border-{side}: 3px solid {accent}; border-radius: {radius}; }}"
            "QLabel { border: none; }")
        self.name_lbl.setText(SPEAKER_NAME[self.utt["speaker"]].upper())
        self.name_lbl.setStyleSheet(f"color: {accent};")

# ============================================================
# 7. Главное окно
# ============================================================
class MicButton(QPushButton):
    """Круглая кнопка микрофона с рисованной иконкой (без эмодзи)."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setObjectName("mic")
        self.setCursor(Qt.PointingHandCursor)

    def paintEvent(self, e):
        super().paintEvent(e)
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        live = self.property("live") == "true"
        color = QColor("#22d3ee") if live else QColor("#8b98ad")
        pen = QPen(color, 2.2, Qt.SolidLine, Qt.RoundCap)
        p.setPen(pen)
        p.setBrush(Qt.NoBrush)
        w, h = self.width(), self.height()
        cx = w / 2
        # корпус микрофона
        p.drawRoundedRect(int(cx - 6), int(h / 2 - 20), 12, 22, 6, 6)
        # дуга держателя
        p.drawArc(int(cx - 13), int(h / 2 - 14), 26, 26, 200 * 16, 140 * 16)
        # ножка и основание
        p.drawLine(int(cx), int(h / 2 + 12), int(cx), int(h / 2 + 19))
        p.drawLine(int(cx - 7), int(h / 2 + 19), int(cx + 7), int(h / 2 + 19))
        p.end()


class AssessDialog(QDialog):
    def __init__(self, data, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Оценка английского ученика")
        self.setMinimumWidth(460)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(24, 20, 24, 20)
        lay.setSpacing(10)

        title = QLabel("ОЦЕНКА АНГЛИЙСКОГО УЧЕНИКА")
        title.setFont(mono(10))
        lay.addWidget(title)

        row = QHBoxLayout()
        grade = QLabel(data["grade"])
        grade.setFont(mono(40, True))
        grade.setStyleSheet("color: #22d3ee;")
        note = QLabel(f"{data['note']}<br><span style='color:#8b98ad;'>"
                      f"Внутренний балл: {data['score']}/100, слов: "
                      f"{data['words']}, ошибок: {data['errors']}.</span>")
        note.setWordWrap(True)
        row.addWidget(grade)
        row.addWidget(note, 1)
        lay.addLayout(row)

        for lbl, val in data["bars"]:
            brow = QHBoxLayout()
            name = QLabel(lbl.upper())
            name.setFont(mono(8))
            name.setFixedWidth(110)
            bar = QProgressBar()
            bar.setRange(0, 100)
            bar.setValue(0)
            bar.setTextVisible(False)
            v = QLabel(str(val))
            v.setFont(mono(9))
            v.setFixedWidth(30)
            v.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
            brow.addWidget(name)
            brow.addWidget(bar, 1)
            brow.addWidget(v)
            lay.addLayout(brow)
            QTimer.singleShot(80, lambda b=bar, x=val: b.setValue(x))

        tips = QLabel("<br>".join("• " + t for t in data["tips"]))
        tips.setWordWrap(True)
        tips.setTextFormat(Qt.RichText)
        tips.setStyleSheet("color: #8b98ad; font-size: 13px;"
                           "border-left: 2px solid #1a2540; padding-left: 10px;")
        lay.addWidget(tips)

        close = QPushButton("Закрыть")
        close.clicked.connect(self.accept)
        lay.addWidget(close, 0, Qt.AlignRight)

        disc = QLabel("Оценка приблизительная: считается локально по длине фраз, "
                      "разнообразию словаря, связным словам и числу типовых "
                      "грамматических ошибок. Это не заменяет полноценный тест уровня.")
        disc.setWordWrap(True)
        disc.setStyleSheet("color: #5c6b84; font-size: 11px;")
        lay.addWidget(disc)


class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("LingoLive — живой перевод урока")
        self.resize(1180, 720)
        self.setMinimumSize(1024, 620)   # нижний плеер влезает и в небольшие экраны

        # --- состояние ---
        self.models = {}          # lang -> vosk.Model
        self.recs = {}
        self.loader = None        # поток загрузки моделей (None — не идёт)
        self.progress_dlg = None
        self.models_failed = False
        self.worker = None
        self.session_on = False
        self.lang_mode = "auto"   # auto | en | ru
        self.det_lang = "ru"      # язык, определённый по речи (auto)
        self.rec_lang = "ru"
        self.spk_mode = "auto"    # auto | tutor | student
        self.speaker = "tutor"
        self.utterances = []
        self.bubbles = {}
        self.rows = {}
        self.audio_by_id = {}   # uid -> аудио фразы (для «второго мнения»)
        self.uid = 0
        self.elapsed = 0.0
        self.start_ts = None
        self.wav_path = None
        self.last_assessment = None

        self._build_ui()
        self._build_timer()
        self._load_transcript()

        if os.environ.get("LINGOLIVE_DEMO"):
            QTimer.singleShot(400, self._inject_demo)

        if vosk is not None:
            self._load_models()
            if sd is None:
                self.support_warn.setText(
                    "Распознавание (vosk) установлено, но не найден "
                    "sounddevice — микрофон не заработает. Установите: "
                    "pip install sounddevice (на Linux может понадобиться "
                    "sudo apt install libportaudio2).")
                self.support_warn.show()
        else:
            self.mic_status.setText("Нет sounddevice/vosk")
            self.support_warn.setText(
                "Не найдены пакеты sounddevice/vosk. Установите зависимости: "
                "pip install -r requirements.txt — тогда заработает микрофон.")
            self.support_warn.show()

    # ---------------- построение интерфейса ----------------
    def _build_ui(self):
        root = QWidget()
        root.setObjectName("root")
        self.setCentralWidget(root)
        main = QVBoxLayout(root)
        main.setContentsMargins(0, 0, 0, 0)
        main.setSpacing(0)

        # ---- шапка ----
        header = QFrame()
        header.setStyleSheet("background: #0c1220; border-bottom: 1px solid #1a2540;")
        hl = QHBoxLayout(header)
        hl.setContentsMargins(16, 8, 16, 8)
        brand = QLabel('<span style="color:#22d3ee;">●</span> '
                       '<b>LINGOLIVE</b> '
                       '<span style="color:#8b98ad; font-size:11px;">'
                       'ЖИВОЙ ПЕРЕВОД УРОКА</span>')
        brand.setFont(mono(11))
        self.live_badge = QLabel("● LIVE")
        self.live_badge.setFont(mono(9, True))
        self.live_badge.setStyleSheet("color: #f87171; border: 1px solid #5a2b2b;"
                                      "border-radius: 6px; padding: 3px 9px;")
        self.live_badge.hide()
        hl.addWidget(brand)
        hl.addWidget(self.live_badge)
        hl.addStretch(1)
        self.lang_seg = self._make_seg(["Авто", "EN→RU", "RU→EN"], self._on_lang_mode)
        self.spk_seg = self._make_seg(["Авто", "Репетитор", "Ученик"], self._on_spk_mode)
        hl.addWidget(self.lang_seg[0])
        hl.addSpacing(8)
        hl.addWidget(self.spk_seg[0])
        main.addWidget(header)

        # ---- контент ----
        content = QHBoxLayout()
        content.setContentsMargins(12, 12, 12, 12)
        content.setSpacing(12)
        main.addLayout(content, 1)

        content.addWidget(self._build_left(), 0)
        content.addWidget(self._build_center(), 1)
        content.addWidget(self._build_right(), 0)

        # ---- нижний плеер ----
        main.addWidget(self._build_player())
        self.statusBar().showMessage("Готово. Нажмите на микрофон, чтобы начать урок.")

    def _make_seg(self, labels, handler):
        """Сегментированный переключатель, возвращает (контейнер, кнопки)."""
        box = QFrame()
        box.setStyleSheet("QFrame { background: #0c1220; border: 1px solid #1a2540;"
                          " border-radius: 8px; }")
        lay = QHBoxLayout(box)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)
        btns = []
        for i, text in enumerate(labels):
            b = QPushButton(text)
            b.setCheckable(True)
            b.setChecked(i == 0)
            b.setProperty("class", "seg")
            b.setStyleSheet("border: none; border-radius: 0;")
            if i:
                b.setStyleSheet("border: none; border-left: 1px solid #141d33;")
            b.setFont(mono(8))
            b.clicked.connect(lambda checked, idx=i: handler(idx))
            lay.addWidget(b)
            btns.append(b)
        return box, btns

    def _build_left(self):
        panel = QFrame()
        panel.setObjectName("panel")
        panel.setFixedWidth(260)
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(16, 16, 16, 16)
        lay.setSpacing(12)

        self.mic_btn = MicButton()
        self.mic_btn.clicked.connect(self._toggle_session)
        lay.addWidget(self.mic_btn, 0, Qt.AlignHCenter)

        self.mic_status = QLabel("Загрузка моделей…")
        self.mic_status.setFont(mono(8))
        self.mic_status.setAlignment(Qt.AlignCenter)
        self.mic_status.setWordWrap(True)
        self.mic_status.setMinimumHeight(28)
        lay.addWidget(self.mic_status)

        self.listen_chip = QLabel("Слушаю: авто · репетитор · RU")
        self.listen_chip.setFont(mono(8))
        self.listen_chip.setAlignment(Qt.AlignCenter)
        self.listen_chip.setStyleSheet("color: #22d3ee; border: 1px solid #1a2540;"
                                       "border-radius: 8px; padding: 7px;")
        lay.addWidget(self.listen_chip)

        grid = QHBoxLayout()
        grid.setSpacing(8)
        self.st_time, w1 = self._make_stat("00:00", "ВРЕМЯ")
        self.st_lines, w2 = self._make_stat("0", "РЕПЛИК")
        grid.addWidget(w1)
        grid.addWidget(w2)
        lay.addLayout(grid)
        grid2 = QHBoxLayout()
        grid2.setSpacing(8)
        self.st_words, w3 = self._make_stat("0", "СЛОВ УЧЕНИКА")
        self.st_err, w4 = self._make_stat("0", "ОШИБОК", err=True)
        grid2.addWidget(w3)
        grid2.addWidget(w4)
        lay.addLayout(grid2)

        self.assess_btn = QPushButton("Оценить английский ученика")
        self.assess_btn.setProperty("class", "primary")
        self.assess_btn.setEnabled(False)
        self.assess_btn.clicked.connect(self._show_assessment)
        lay.addWidget(self.assess_btn)

        self.support_warn = QTextEdit()
        self.support_warn.setReadOnly(True)   # текст можно выделять и копировать
        self.support_warn.setMaximumHeight(110)  # с прокруткой, если не влезает
        self.support_warn.setStyleSheet(
            "color: #fbbf24; border: 1px solid #5a4a1a; border-radius: 8px;"
            "padding: 9px; font-size: 12px; background: #111a2b;")
        self.support_warn.hide()
        lay.addWidget(self.support_warn)

        hint = QLabel("<b>Как пользоваться:</b> включите микрофон и говорите "
                      "по очереди. В режиме «Авто» репетитор слушается "
                      "по-русски, ученик — по-английски; если репетитор "
                      "говорит по-английски, переключите шапку на EN→RU. "
                      "Спикер чередуется после каждой реплики (кнопка ⇄ "
                      "исправляет). Ошибки ученика подсвечиваются янтарным, "
                      "транскрипция показана под английскими репликами. "
                      "Оценка доступна после 10+ английских слов ученика.")
        hint.setWordWrap(True)
        hint.setStyleSheet("color: #8b98ad; font-size: 12px;"
                           "border-left: 2px solid #1a2540; padding-left: 10px;")
        lay.addWidget(hint)
        lay.addStretch(1)
        return panel

    def _make_stat(self, value, caption, err=False):
        box = QFrame()
        box.setStyleSheet("QFrame { background: #111a2b; border: 1px solid #141d33;"
                          " border-radius: 8px; }")
        lay = QVBoxLayout(box)
        lay.setContentsMargins(10, 7, 10, 7)
        lay.setSpacing(0)
        v = QLabel(value)
        v.setFont(mono(13, True))
        if err:
            v.setStyleSheet("color: #fbbf24;")
        c = QLabel(caption)
        c.setFont(mono(7))
        c.setStyleSheet("color: #5c6b84;")
        lay.addWidget(v)
        lay.addWidget(c)
        return v, box

    def _build_center(self):
        panel = QFrame()
        panel.setObjectName("panel")
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(24, 0, 24, 24)
        lay.setSpacing(10)

        self.live_wave = LiveWave()
        lay.addWidget(self.live_wave)
        lay.addStretch(1)

        self.now_speaker = QLabel("ОЖИДАНИЕ")
        self.now_speaker.setFont(mono(9))
        self.now_speaker.setAlignment(Qt.AlignCenter)
        lay.addWidget(self.now_speaker)

        self.now_orig = QLabel("Нажмите на микрофон и начните говорить — "
                               "здесь появится текущая фраза")
        self.now_orig.setWordWrap(True)
        self.now_orig.setAlignment(Qt.AlignCenter)
        self.now_orig.setTextFormat(Qt.RichText)
        self.now_orig.setStyleSheet("font-size: 30px; font-weight: 600; color: #5c6b84;")
        lay.addWidget(self.now_orig)

        self.now_trans = QLabel("")
        self.now_trans.setWordWrap(True)
        self.now_trans.setAlignment(Qt.AlignCenter)
        self.now_trans.setStyleSheet("font-size: 21px; color: #22d3ee;")
        lay.addWidget(self.now_trans)

        self.now_interim = QLabel("")
        self.now_interim.setWordWrap(True)
        self.now_interim.setAlignment(Qt.AlignCenter)
        self.now_interim.setStyleSheet("font-size: 14px; color: #5c6b84;")
        lay.addWidget(self.now_interim)
        lay.addStretch(1)
        return panel

    def _build_right(self):
        panel = QFrame()
        panel.setObjectName("panel")
        panel.setFixedWidth(390)
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)

        head = QFrame()
        head.setStyleSheet("border-bottom: 1px solid #141d33;")
        hhl = QHBoxLayout(head)
        hhl.setContentsMargins(14, 10, 14, 10)
        t = QLabel("СТЕНОГРАММА")
        t.setFont(mono(9))
        self.hist_count = QLabel("0 РЕПЛИК")
        self.hist_count.setFont(mono(9, True))
        self.hist_count.setStyleSheet("color: #22d3ee;")
        clear_btn = QPushButton("Очистить")
        clear_btn.setFont(mono(8))
        clear_btn.setToolTip("Начать новую сессию и очистить стенограмму")
        clear_btn.setStyleSheet("padding: 4px 10px; color: #f87171;")
        clear_btn.clicked.connect(self._new_session)
        hhl.addWidget(t)
        hhl.addStretch(1)
        hhl.addWidget(self.hist_count)
        hhl.addSpacing(8)
        hhl.addWidget(clear_btn)
        lay.addWidget(head)

        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.scroll.setStyleSheet("QScrollArea, QScrollArea > QWidget > QWidget"
                                  " { background: #0c1220; }")
        self.hist_container = QWidget()
        self.hist_container.setStyleSheet("background: #0c1220;")
        self.hist_layout = QVBoxLayout(self.hist_container)
        self.hist_layout.setContentsMargins(12, 12, 12, 12)
        self.hist_layout.setSpacing(10)
        self.hist_empty = QLabel("Здесь появится запись диалога:\n"
                                 "строка оригинала — строка перевода.\n"
                                 "Репетитор — справа, ученик — слева.")
        self.hist_empty.setAlignment(Qt.AlignCenter)
        self.hist_empty.setWordWrap(True)
        self.hist_empty.setStyleSheet("color: #5c6b84; border: 1px dashed #1a2540;"
                                      "border-radius: 12px; padding: 24px;")
        self.hist_layout.addWidget(self.hist_empty)
        self.hist_layout.addStretch(1)
        self.scroll.setWidget(self.hist_container)
        lay.addWidget(self.scroll, 1)
        return panel

    def _build_player(self):
        bar = QFrame()
        bar.setStyleSheet("background: #0c1220; border-top: 1px solid #1a2540;")
        lay = QHBoxLayout(bar)
        lay.setContentsMargins(14, 9, 14, 9)
        lay.setSpacing(12)

        self.play_btn = QPushButton("▶")
        self.play_btn.setEnabled(False)
        self.play_btn.setFixedSize(44, 44)
        self.play_btn.setStyleSheet("border-radius: 22px; font-size: 15px;")
        self.play_btn.clicked.connect(self._toggle_play)
        lay.addWidget(self.play_btn)

        self.seek_wave = SeekWave()
        self.seek_wave.seeked.connect(self._seek)
        lay.addWidget(self.seek_wave, 1)

        self.time_lbl = QLabel("00:00 / 00:00")
        self.time_lbl.setFont(mono(9))
        lay.addWidget(self.time_lbl)

        self.dl_audio = QPushButton("Скачать аудио")
        self.dl_audio.setEnabled(False)
        self.dl_audio.clicked.connect(self._export_audio)
        self.dl_text = QPushButton("Скачать текст")
        self.dl_text.setEnabled(False)
        self.dl_text.clicked.connect(self._export_text)
        self.new_btn = QPushButton("Новая сессия")
        self.new_btn.setProperty("class", "danger")
        self.new_btn.clicked.connect(self._new_session)
        for b in (self.dl_audio, self.dl_text, self.new_btn):
            lay.addWidget(b)

        if PLAYER_OK:
            self.player = QMediaPlayer()
            self.player.positionChanged.connect(self._on_position)
            self.player.durationChanged.connect(self._on_duration)
            self.player.stateChanged.connect(self._on_play_state)
        else:
            self.player = None
            self.play_btn.setToolTip("Плеер недоступен: не найден QtMultimedia "
                                     "(на Linux нужен libpulse/gstreamer)")
        return bar

    # ---------------- модели Vosk ----------------
    def _load_models(self):
        if vosk is None:
            return
        self.models_failed = False
        self.mic_status.setText("Загрузка моделей…")
        self.mic_status.setStyleSheet("color: #fbbf24;")
        self.loader = ModelLoader()
        self.progress_dlg = QProgressDialog("Подготовка моделей распознавания…",
                                            None, 0, 100, self)
        self.progress_dlg.setWindowTitle("Первый запуск")
        self.progress_dlg.setWindowModality(Qt.WindowModal)
        self.progress_dlg.setMinimumDuration(0)
        self.progress_dlg.setAutoClose(True)
        self.progress_dlg.setFixedWidth(380)
        self.loader.progress.connect(self._on_model_progress)
        self.loader.done.connect(self._on_models_ready)
        self.loader.failed.connect(self._on_models_failed)
        self.loader.finished.connect(self._on_loader_finished)
        self.loader.start()

    def _on_loader_finished(self):
        self.loader = None

    def _on_model_progress(self, pct, msg):
        self.progress_dlg.setLabelText(msg)
        if pct >= 0:
            self.progress_dlg.setValue(pct)
        # дублируем под кнопкой — если диалог скрылся, видно и так
        short = msg if len(msg) <= 44 else msg[:41] + "…"
        self.mic_status.setText(short)

    def _on_models_ready(self, models):
        self.models = models
        vosk.SetLogLevel(-1)
        self.recs = {}
        for lang, m in models.items():
            rec = vosk.KaldiRecognizer(m, SAMPLE_RATE)
            rec.SetWords(True)   # нужна пословная уверенность для автоопределения языка
            self.recs[lang] = rec
        if self.progress_dlg:
            self.progress_dlg.close()
        if AUDIO_OK:
            self.support_warn.hide()
            self.mic_status.setText("Микрофон выключен")
        else:
            self.mic_status.setText("Модели готовы, но нет sounddevice")
        self.mic_status.setStyleSheet("")
        self.statusBar().showMessage("Модели готовы — можно начинать урок.", 4000)

    def _on_models_failed(self, err):
        if self.progress_dlg:
            self.progress_dlg.close()
        self.models_failed = True
        self.mic_status.setText("Модели не загрузились —\nнажмите микрофон для повтора")
        self.mic_status.setStyleSheet("color: #f87171;")
        links = "\n".join(f"  {url}"
                          for _, (_, urls) in MODELS.items() for url in urls)
        self.support_warn.setText(
            f"Не удалось скачать модели ({err}).\n\n"
            "Вариант 1: проверьте интернет и нажмите на микрофон — "
            "программа сама переберёт все источники.\n\n"
            "Вариант 2: скачайте два zip-файла на любом устройстве с "
            "интернетом (телефон, другой компьютер) и просто положите их "
            f"в папку {MODEL_DIR} — программа сама распакует их при "
            "запуске. Ссылки (официальный сайт + зеркала):\n"
            f"{links}\n\n"
            "Вариант 3: если выход в сеть через прокси, запустите так:\n"
            "  https_proxy=http://адрес:порт python3 main.py")
        self.support_warn.show()

    # ---------------- сессия ----------------
    def _build_timer(self):
        self.timer = QTimer(self)
        self.timer.setInterval(500)
        self.timer.timeout.connect(self._tick)

    def _tick(self):
        self.elapsed = (time.time() - self.start_ts) if self.session_on else self.elapsed
        self.st_time.setText(mmss(self.elapsed))

    def _toggle_session(self):
        if self.session_on:
            self._stop_session()
            return
        # модели ещё не готовы или нет зависимостей: объясняем или повторяем
        if not AUDIO_OK:
            missing = []
            if vosk is None:
                missing.append("vosk")
            if sd is None:
                missing.append("sounddevice")
            QMessageBox.information(
                self, "Микрофон недоступен",
                f"Не установлены пакеты: {', '.join(missing)}.\n\n"
                "Выполните в терминале:\n"
                "pip install -r requirements.txt\n"
                "(на Linux может понадобиться "
                "sudo apt install libportaudio2)\n\n"
                "и перезапустите приложение.")
            return
        if self.recs:
            self._start_session()
        elif self.loader is not None:
            self.statusBar().showMessage(
                "Модели ещё скачиваются — дождитесь окончания загрузки.", 4000)
        else:
            self._load_models()   # повтор после сбоя

    def _start_session(self):
        if not self.recs:
            return
        if self.start_ts is None:
            self.start_ts = time.time() - self.elapsed
        self.session_on = True
        self.timer.start()

        self.wav_path = REC_DIR / ("session-" +
                                   datetime.now().strftime("%Y%m%d-%H%M%S") + ".wav")
        self.worker = SpeechWorker(self.recs, self.wav_path,
                                   active_lang=self._current_rec_lang())
        self.worker.partial.connect(self._on_partial)
        self.worker.final.connect(self.commit_utterance)
        self.worker.level.connect(self.live_wave.push)
        self.worker.error.connect(self._on_audio_error)
        self.worker.finished.connect(self._on_recording_finished)
        self.worker.start()

        self.mic_btn.setProperty("live", "true")
        self.mic_btn.style().unpolish(self.mic_btn)
        self.mic_btn.style().polish(self.mic_btn)
        self.mic_status.setText("Идёт запись · говорите")
        self.mic_status.setStyleSheet("color: #f87171;")
        self.live_badge.show()
        self._update_now_speaker()
        if self.uid == 0:
            self.now_orig.setText("Говорите — фраза появится здесь сразу после паузы")
            self.now_orig.setStyleSheet("font-size: 22px; color: #5c6b84;")

    def _stop_session(self):
        self.session_on = False
        self.timer.stop()
        if self.worker:
            self.worker.stop()   # флаг, поток сам выйдет из цикла
        self.mic_btn.setProperty("live", "false")
        self.mic_btn.style().unpolish(self.mic_btn)
        self.mic_btn.style().polish(self.mic_btn)
        self.mic_status.setText("Микрофон выключен")
        self.mic_status.setStyleSheet("")
        self.live_badge.hide()
        self.now_interim.setText("")
        self.live_wave.clear()

    def _on_audio_error(self, msg):
        self._stop_session()
        self.mic_status.setText("Микрофон выключен")
        QMessageBox.warning(
            self, "Проблема с микрофоном",
            msg + "\n\nПроверьте, что микрофон подключён, не занят другим "
                  "приложением, и что программе разрешён доступ к микрофону "
                  "в настройках системы.")

    def _on_recording_finished(self, path):
        self._setup_player(path)

    # ---------------- распознавание ----------------
    def _set_worker_lang(self, lang):
        """Переключение языка распознавания: простой атрибут, поток
        распознавания подхватит его на следующем блоке звука."""
        if self.worker is not None:
            self.worker.active_lang = lang

    def _current_rec_lang(self):
        if self.lang_mode == "auto":
            # авто: язык определяется по речи — «второе мнение» сравнивает
            # обе модели для каждой фразы, распознаватель следует за
            # победившим языком независимо от того, кто говорит
            return self.det_lang
        return self.lang_mode

    @pyqtSlot(str)
    def _on_checked_lang(self, lang):
        """Второе мнение определило язык фразы — распознаватель
        переключается на него и дальше слушает уже правильно."""
        if lang not in ("ru", "en") or self.lang_mode != "auto":
            return
        self.det_lang = lang
        self._set_worker_lang(lang)
        self._update_listen_chip()
        self._update_now_speaker()

    def _on_partial(self, text):
        self.now_interim.setText(text)

    @pyqtSlot(str, str, object, object)
    def commit_utterance(self, lang, text, audio=b"", words=None):
        text = text.strip()
        if not text:
            return
        if lang not in ("ru", "en"):
            lang = detect_lang(text)
        _, errors = analyze_errors(text) if (lang == "en" and self.speaker == "student") else ("", [])
        self.uid += 1
        utt = {"id": self.uid, "speaker": self.speaker, "lang": lang,
               "orig": text, "trans": None, "errors": errors,
               "ipa": phonetics(lang, text, words), "words": words or [],
               "pron": pron_warnings(lang, self.speaker, words),
               "ts": int(self.elapsed)}
        self.utterances.append(utt)
        self.audio_by_id[self.uid] = bytes(audio or b"")

        # центр: оригинал + статус перевода
        orig_html, _ = analyze_errors(text) if errors else (html.escape(text), [])
        self.now_orig.setText(orig_html)
        self.now_orig.setStyleSheet("font-size: 30px; font-weight: 600; color: #eef2f6;")
        self.now_trans.setText("перевожу…")
        self.now_trans.setFont(mono(10))
        self.now_trans.setStyleSheet("color: #5c6b84;")
        self.now_interim.setText("")

        self._add_bubble(utt)
        self._start_translation(utt)

        # второе мнение: в авто перепроверяем язык фразы обеими моделями
        if self.lang_mode == "auto" and audio:
            job = RecheckJob(self.uid, bytes(audio), self.models, lang)
            job.signals.corrected.connect(self._on_corrected)
            job.signals.checked.connect(self._on_checked_lang)
            QThreadPool.globalInstance().start(job)

        # авто: следующая фраза — другой спикер (только для раскладки
        # стенограммы); язык распознавателя следует за речью — его
        # подтвердит или поменяет «второе мнение»
        if self.spk_mode == "auto":
            self.speaker = "student" if self.speaker == "tutor" else "tutor"
        if self.lang_mode == "auto":
            self._set_worker_lang(self._current_rec_lang())
        self.rec_lang = lang
        self._update_now_speaker()
        self._update_listen_chip()
        self._update_stats()
        self._save_local()

    @pyqtSlot(int, str, str, object)
    def _on_corrected(self, uid, lang, text, words=None):
        """Вторая проверка нашла, что фразу признали не тем языком."""
        utt = next((u for u in self.utterances if u["id"] == uid), None)
        if not utt:
            return
        if utt["lang"] == lang and utt["orig"] == text:
            return
        utt["lang"] = lang
        utt["words"] = words or []
        utt["ipa"] = phonetics(lang, text, words)
        _, errors = analyze_errors(text) if (lang == "en" and utt["speaker"] == "student") else ("", [])
        utt["errors"] = errors
        utt["pron"] = pron_warnings(lang, utt["speaker"], words)
        utt["orig"] = text
        bubble = self.bubbles.get(uid)
        if bubble is not None:
            bubble.set_orig(text, errors, utt["ipa"], utt["pron"])
        # перевод заново — уже в правильном направлении
        utt["trans"] = None
        if bubble is not None:
            bubble.set_pending()
        self._start_translation(utt)
        if uid == self.uid:
            orig_html, _ = analyze_errors(text) if errors else (html.escape(text), [])
            self.now_orig.setText(orig_html)
            self.now_trans.setText("перевожу…")
            self.now_trans.setFont(mono(10))
            self.now_trans.setStyleSheet("color: #5c6b84;")
        self._update_stats()
        self._save_local()

    # ---------------- перевод ----------------
    def _start_translation(self, utt):
        dst = "en" if utt["lang"] == "ru" else "ru"
        job = TranslateJob(utt["id"], utt["orig"], utt["lang"], dst)
        job.signals.done.connect(self._on_translated)
        job.signals.failed.connect(self._on_translate_failed)
        QThreadPool.globalInstance().start(job)

    def _on_translated(self, uid, text):
        utt = next((u for u in self.utterances if u["id"] == uid), None)
        if not utt:
            return
        utt["trans"] = text
        if uid in self.bubbles:
            self.bubbles[uid].set_translation(text)
        if uid == self.uid:
            self.now_trans.setFont(QFont())
            color = SPEAKER_COLOR[utt["speaker"]]
            self.now_trans.setText(html.escape(text))
            self.now_trans.setStyleSheet(f"font-size: 21px; color: {color};")
        self._save_local()

    def _on_translate_failed(self, uid):
        utt = next((u for u in self.utterances if u["id"] == uid), None)
        if not utt:
            return
        utt["trans"] = None
        if uid in self.bubbles:
            self.bubbles[uid].set_failed()
        if uid == self.uid:
            self.now_trans.setText("перевод недоступен — нажмите реплику справа для повтора")
            self.now_trans.setStyleSheet("font-size: 13px; color: #f87171;")

    # ---------------- стенограмма ----------------
    def _add_bubble(self, utt):
        if self.hist_empty is not None:
            self.hist_layout.removeWidget(self.hist_empty)
            self.hist_empty.hide()
            self.hist_empty.deleteLater()
            self.hist_empty = None
        bubble = Bubble(utt)
        bubble.flipped.connect(self._flip_speaker)
        bubble.retry.connect(self._retry_translation)
        row = QHBoxLayout()
        row.setContentsMargins(0, 0, 0, 0)
        if utt["speaker"] == "tutor":
            row.addStretch(1)
            row.addWidget(bubble)
        else:
            row.addWidget(bubble)
            row.addStretch(1)
        self.hist_layout.insertLayout(self.hist_layout.count() - 1, row)
        self.bubbles[utt["id"]] = bubble
        self.rows[utt["id"]] = row
        QTimer.singleShot(60, self._scroll_down)
        self.dl_text.setEnabled(True)

    def _scroll_down(self):
        sb = self.scroll.verticalScrollBar()
        sb.setValue(sb.maximum())

    def _move_bubble(self, utt):
        """Переставить пузырь на сторону его спикера и перекрасить."""
        bubble = self.bubbles[utt["id"]]
        bubble.restyle()
        if utt["trans"]:
            bubble.set_translation(utt["trans"])
        row = self.rows[utt["id"]]
        row.removeWidget(bubble)
        while row.count():
            item = row.takeAt(0)
            if item:
                row.removeItem(item)
        if utt["speaker"] == "tutor":
            row.addStretch(1)
            row.addWidget(bubble)
        else:
            row.addWidget(bubble)
            row.addStretch(1)

    def _flip_speaker(self, uid):
        utt = next((u for u in self.utterances if u["id"] == uid), None)
        if not utt:
            return
        utt["speaker"] = "student" if utt["speaker"] == "tutor" else "tutor"
        self._move_bubble(utt)
        self._update_stats()
        self._save_local()

    def _retry_translation(self, uid):
        utt = next((u for u in self.utterances if u["id"] == uid), None)
        if utt:
            self._start_translation(utt)

    # ---------------- статистика и подписи ----------------
    def _student_words(self):
        return sum(len(u["orig"].split()) for u in self.utterances
                   if u["speaker"] == "student" and u["lang"] == "en")

    def _update_stats(self):
        errors = sum(len(u["errors"]) for u in self.utterances
                     if u["speaker"] == "student" and u["lang"] == "en")
        self.st_lines.setText(str(len(self.utterances)))
        self.st_words.setText(str(self._student_words()))
        self.st_err.setText(str(errors))
        self.hist_count.setText(f"{len(self.utterances)} РЕПЛИК")
        self.assess_btn.setEnabled(self._student_words() >= 10)

    def _update_now_speaker(self):
        name = SPEAKER_NAME[self.speaker].upper()
        color = SPEAKER_COLOR[self.speaker]
        lang = self._current_rec_lang().upper()
        self.now_speaker.setText(
            f'ГОВОРИТ · <span style="color:{color};">{name}</span>'
            f' <span style="color:#5c6b84;">· {lang}</span>')
        self.now_speaker.setTextFormat(Qt.RichText)

    def _update_listen_chip(self):
        if self.lang_mode == "auto":
            lang = self._current_rec_lang().upper()
            self.listen_chip.setText(
                f"Слушаю: авто · {lang} (язык определяю сама)")
        else:
            pair = "RU → EN" if self.lang_mode == "ru" else "EN → RU"
            self.listen_chip.setText(f"Слушаю: {pair}")

    # ---------------- режимы ----------------
    def _on_lang_mode(self, idx):
        self.lang_mode = ["auto", "en", "ru"][idx]
        for i, b in enumerate(self.lang_seg[1]):
            b.setChecked(i == idx)
        if self.worker is not None and self.session_on:
            self._set_worker_lang(self._current_rec_lang())
        self._update_listen_chip()
        self._update_now_speaker()

    def _on_spk_mode(self, idx):
        self.spk_mode = ["auto", "tutor", "student"][idx]
        if self.spk_mode in ("tutor", "student"):
            self.speaker = self.spk_mode
        for i, b in enumerate(self.spk_seg[1]):
            b.setChecked(i == idx)
        self._update_now_speaker()
        self._update_listen_chip()

    # ---------------- плеер ----------------
    def _setup_player(self, path):
        if not os.path.exists(path) or os.path.getsize(path) < 100:
            return
        if self.player is not None:
            self.player.setMedia(QMediaContent(QUrl.fromLocalFile(path)))
            self.play_btn.setEnabled(True)
        self.dl_audio.setEnabled(True)
        self.seek_wave.set_peaks(self._compute_peaks(path))
        self.statusBar().showMessage("Запись готова — можно слушать и перематывать.", 4000)

    def _compute_peaks(self, path, buckets=200):
        try:
            with wave.open(path, "rb") as wf:
                frames = wf.readframes(wf.getnframes())
            samples = array.array("h")
            samples.frombytes(frames)
            if not samples:
                return []
            per = max(1, len(samples) // buckets)
            peaks = []
            for i in range(0, len(samples), per):
                chunk = samples[i:i + per]
                peaks.append(max(abs(s) for s in chunk) / 32768.0)
            top = max(peaks) or 1.0
            return [max(0.06, p / top) for p in peaks]
        except Exception:
            return [0.25] * 120

    def _toggle_play(self):
        if self.player is None:
            return
        if self.player.state() == QMediaPlayer.PlayingState:
            self.player.pause()
        else:
            self.player.play()

    def _on_play_state(self, state):
        self.play_btn.setText("❚❚" if state == QMediaPlayer.PlayingState else "▶")

    def _on_position(self, pos):
        dur = max(1, self.player.duration())
        self.seek_wave.set_frac(pos / dur)
        self.time_lbl.setText(f"{mmss(pos / 1000)} / {mmss(dur / 1000)}")

    def _on_duration(self, dur):
        self.time_lbl.setText(f"00:00 / {mmss(dur / 1000)}")

    def _seek(self, frac):
        if self.player is not None:
            self.player.setPosition(int(frac * self.player.duration()))

    # ---------------- экспорт ----------------
    def _export_audio(self):
        if not self.wav_path or not os.path.exists(self.wav_path):
            return
        out, _ = QFileDialog.getSaveFileName(
            self, "Сохранить аудио",
            str(Path.home() / "lingolive-урок.wav"), "WAV (*.wav)")
        if out:
            shutil.copy(self.wav_path, out)
            self.statusBar().showMessage(f"Аудио сохранено: {out}", 5000)

    def _export_text(self):
        if not self.utterances:
            return
        out, _ = QFileDialog.getSaveFileName(
            self, "Сохранить текст диалога",
            str(Path.home() / "lingolive-стенограмма.txt"),
            "Текст (*.txt)")
        if not out:
            return
        a = self.last_assessment or (
            compute_assessment(self.utterances)
            if self._student_words() >= 10 else None)
        errors = sum(len(u["errors"]) for u in self.utterances
                     if u["speaker"] == "student" and u["lang"] == "en")
        pron_n = sum(len(u.get("pron") or []) for u in self.utterances)
        lines = ["LINGOLIVE — СТЕНОГРАММА УРОКА АНГЛИЙСКОГО",
                 f"Дата: {datetime.now().strftime('%d.%m.%Y, %H:%M:%S')}",
                 f"Длительность: {mmss(self.elapsed)} · Реплик: "
                 f"{len(self.utterances)} · Ошибок ученика: {errors} · "
                 f"Слов с неуверенным произношением: {pron_n}"]
        if a:
            lines.append(f"Оценка английского ученика (приблизительно): "
                         f"{a['grade']} — {a['note']}")
        lines.append("")
        for u in self.utterances:
            lines.append(f"[{mmss(u['ts'])}] {SPEAKER_NAME[u['speaker']]} "
                         f"· {u['lang'].upper()}")
            lines.append(u["orig"])
            if u.get("ipa"):
                lines.append(f"   {u['ipa']}")
            if u.get("pron"):
                words_list = ", ".join(f"«{w}»" for w in u["pron"])
                lines.append(f"   [произношение] звучало неотчётливо, "
                             f"проверить: {words_list}")
            for e in u["errors"]:
                fix = f" → {e['fix']}" if e["fix"] != e["bad"] else ""
                lines.append(f"   [!] «{e['bad']}» — {e['tip']}{fix}")
            dst = "EN" if u["lang"] == "ru" else "RU"
            lines.append(f"→ {dst}: {u['trans'] or '(перевод недоступен)'}")
            lines.append("")
        Path(out).write_text("\n".join(lines), encoding="utf-8")
        self.statusBar().showMessage(f"Текст сохранён: {out}", 5000)

    # ---------------- оценка ----------------
    def _show_assessment(self):
        data = compute_assessment(self.utterances)
        self.last_assessment = data
        AssessDialog(data, self).exec_()

    # ---------------- новая сессия ----------------
    def _new_session(self):
        if QMessageBox.question(
                self, "Новая сессия",
                "Начать новую сессию? Текущая стенограмма будет очищена.",
                QMessageBox.Yes | QMessageBox.No) != QMessageBox.Yes:
            return
        if self.session_on:
            self._stop_session()
        if self.player is not None:
            self.player.stop()
            self.player.setMedia(QMediaContent())
        self.utterances.clear()
        self.bubbles.clear()
        self.rows.clear()
        self.audio_by_id.clear()
        self.uid = 0
        self.elapsed = 0.0
        self.start_ts = None
        self.speaker = "tutor"
        self.rec_lang = "ru"
        self.last_assessment = None
        self.wav_path = None
        while self.hist_layout.count():
            item = self.hist_layout.takeAt(0)
            if item.widget():
                item.widget().deleteLater()
            elif item.layout():
                # строка-контейнер с пузырём внутри — удаляем содержимое
                row = item.layout()
                while row.count():
                    sub = row.takeAt(0)
                    if sub.widget():
                        sub.widget().deleteLater()
        self.hist_empty = QLabel("Здесь появится запись диалога:\n"
                                 "строка оригинала — строка перевода.\n"
                                 "Репетитор — справа, ученик — слева.")
        self.hist_empty.setAlignment(Qt.AlignCenter)
        self.hist_empty.setWordWrap(True)
        self.hist_empty.setStyleSheet("color: #5c6b84; border: 1px dashed #1a2540;"
                                      "border-radius: 12px; padding: 24px;")
        self.hist_layout.addWidget(self.hist_empty)
        self.hist_layout.addStretch(1)
        self.now_orig.setText("Нажмите на микрофон и начните говорить — "
                              "здесь появится текущая фраза")
        self.now_orig.setStyleSheet("font-size: 22px; color: #5c6b84;")
        self.now_trans.setText("")
        self.now_interim.setText("")
        self.st_time.setText("00:00")
        self.time_lbl.setText("00:00 / 00:00")
        self.play_btn.setEnabled(False)
        self.dl_audio.setEnabled(False)
        self.dl_text.setEnabled(False)
        self.seek_wave.set_peaks([])
        self._update_now_speaker()
        self._update_listen_chip()
        self._update_stats()
        self._save_local()

    # ---------------- автосохранение ----------------
    def _save_local(self):
        try:
            TRANSCRIPT_FILE.write_text(json.dumps(
                {"utterances": self.utterances, "uid": self.uid},
                ensure_ascii=False), encoding="utf-8")
        except Exception:
            pass

    def _load_transcript(self):
        try:
            data = json.loads(TRANSCRIPT_FILE.read_text(encoding="utf-8"))
        except Exception:
            return
        utts = data.get("utterances") or []
        if not utts:
            return
        self.utterances = utts
        self.uid = data.get("uid", len(utts))
        for u in self.utterances:
            self._add_bubble(u)
            if u.get("trans"):
                self.bubbles[u["id"]].set_translation(u["trans"])
            else:
                self.bubbles[u["id"]].set_failed()
        self._update_stats()
        self.dl_text.setEnabled(True)
        self.statusBar().showMessage("Восстановлена стенограмма прошлой сессии.", 4000)

    # ---------------- демо-режим без микрофона ----------------
    def _inject_demo(self):
        demo = [
            ("tutor", "ru", "Привет! Как прошла твоя неделя?",
             "Hi! How was your week?"),
            ("student", "en", "he dont like apples and I very happy "
                              "because i go to gym yesterday",
             "он не любит яблоки, и я очень счастлив, потому что вчера пошёл в спортзал"),
            ("tutor", "en", "Interesting! And what did you do at the weekend?",
             "Интересно! А что ты делал на выходных?"),
            ("student", "en", "I visited my grandmother and we plays board games, "
                              "it was more better than last time",
             "Я навещал бабушку, и мы играли в настольные игры — было лучше, чем в прошлый раз"),
        ]
        for speaker, lang, orig, trans in demo:
            _, errors = analyze_errors(orig) if (lang == "en" and speaker == "student") else ("", [])
            self.uid += 1
            utt = {"id": self.uid, "speaker": speaker, "lang": lang,
                   "orig": orig, "trans": trans, "errors": errors,
                   "ipa": phonetics(lang, orig), "words": [], "ts": 0}
            self.utterances.append(utt)
            self._add_bubble(utt)
            self.bubbles[utt["id"]].set_translation(trans)
        self.now_orig.setText(html.escape(demo[-1][2]))
        self.now_orig.setStyleSheet("font-size: 30px; font-weight: 600; color: #eef2f6;")
        self.now_trans.setFont(QFont())
        self.now_trans.setText(html.escape(demo[-1][3]))
        self.now_trans.setStyleSheet("font-size: 21px; color: #34d399;")
        self._update_stats()

    # ---------------- завершение ----------------
    def closeEvent(self, e):
        if self.session_on:
            self._stop_session()
        if self.worker is not None:
            self.worker.stop()
            if self.worker.th is not None:
                self.worker.th.join(timeout=2)
        e.accept()


def main():
    app = QApplication(sys.argv)
    app.setStyleSheet(QSS)
    win = MainWindow()
    win.show()
    sys.exit(app.exec_())


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Import real Hearthstone cards into this repository.

Data source: HearthstoneJSON (https://hearthstonejson.com), a community project by
HearthSim that extracts card data from the game client. Card names, text and art are
(c) Blizzard Entertainment. Only text data is stored here; images are referenced by URL.

Steps (run from the repository root):

    # 1. Download the raw files of one game build and write the trimmed snapshot
    #    data/hearthstone/cards.json (both enUS and zhCN text).
    python3 scripts/import_cards.py fetch --build 258741

    #    Or, with raw files you downloaded yourself
    #    (cards.collectible.enUS.json and cards.collectible.zhCN.json in DIR):
    python3 scripts/import_cards.py snapshot --raw-dir DIR --build 258741

    # 2. From the snapshot, generate Hearthstone/RealCards.lean (the cards the rules
    #    engine can represent exactly) and data/hearthstone/COVERAGE.md.
    python3 scripts/import_cards.py generate

`generate` needs only the committed snapshot, no network.

Translation is deliberately conservative: a card is imported only if its whole English
text matches one of the templates below and its mechanics contain nothing the engine
does not model. Everything else is listed in the coverage report.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import unicodedata
import urllib.request
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data" / "hearthstone"
SNAPSHOT = DATA_DIR / "cards.json"
LEAN_OUT = ROOT / "Hearthstone" / "RealCards.lean"
COVERAGE_OUT = DATA_DIR / "COVERAGE.md"

LOCALES = ("enUS", "zhCN")
RAW_URL = "https://api.hearthstonejson.com/v1/{build}/{locale}/cards.collectible.json"
IMAGE_URL = "https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/{id}.png"

# ---------------------------------------------------------------------------
# Snapshot
# ---------------------------------------------------------------------------

# Fields copied as they are (when present). Art, flavor text, artist and the
# Battlegrounds / Mercenaries fields are dropped.
KEEP = [
    "id", "dbfId", "type", "set", "cardClass", "classes", "multiClassGroup", "rarity",
    "cost", "attack", "health", "durability", "armor", "races", "spellSchool",
    "mechanics", "referencedTags", "overload", "spellDamage", "runeCost", "elite",
    "countAsCopyOfDbfId", "heroPowerDbfId", "hideStats", "hideCost", "questReward",
]
# Fields that exist in every locale: stored as {"enUS": ..., "zhCN": ...}.
LOCALIZED = ["name", "text", "collectionText"]


def trim(cards: dict[str, dict]) -> dict:
    en = cards["enUS"]
    out = {}
    for key in KEEP:
        if key == "races":
            races = en.get("races") or ([en["race"]] if "race" in en else None)
            if races:
                out["races"] = races
            continue
        if key in en:
            out[key] = en[key]
    for key in LOCALIZED:
        if any(key in cards[loc] for loc in LOCALES):
            out[key] = {loc: cards[loc].get(key, "") for loc in LOCALES}
    return out


def load_raw(raw_dir: Path) -> dict[str, list[dict]]:
    return {loc: json.loads((raw_dir / f"cards.collectible.{loc}.json").read_text("utf-8"))
            for loc in LOCALES}


def write_snapshot(raw: dict[str, list[dict]], build: int, digests: dict[str, str]) -> None:
    by_locale = {loc: {c["id"]: c for c in raw[loc]} for loc in LOCALES}
    ids = sorted(by_locale["enUS"], key=lambda i: by_locale["enUS"][i]["dbfId"])
    missing = [i for i in ids if i not in by_locale["zhCN"]]
    if missing:
        sys.exit(f"cards missing in zhCN: {missing[:10]}")
    header = {
        "source": "HearthstoneJSON (https://hearthstonejson.com), community project by HearthSim",
        "copyright": "Card names, text and art (c) Blizzard Entertainment",
        "build": build,
        "urls": [RAW_URL.format(build=build, locale=loc) for loc in LOCALES],
        "sha256": digests,
        "image_url": IMAGE_URL,
        "count": len(ids),
    }
    lines = ["{"]
    for key, value in header.items():
        lines.append(f"  {json.dumps(key)}: {json.dumps(value, ensure_ascii=False)},")
    lines.append('  "cards": [')
    rows = [json.dumps(trim({loc: by_locale[loc][i] for loc in LOCALES}),
                       ensure_ascii=False, separators=(",", ":")) for i in ids]
    lines.append(",\n".join("    " + r for r in rows))
    lines.append("  ]")
    lines.append("}")
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    SNAPSHOT.write_text("\n".join(lines) + "\n", "utf-8")
    print(f"wrote {SNAPSHOT.relative_to(ROOT)}: {len(ids)} cards (build {build})")


def cmd_fetch(args) -> None:
    raw, digests = {}, {}
    for loc in LOCALES:
        url = RAW_URL.format(build=args.build, locale=loc)
        print(f"downloading {url}")
        # The default Python user agent is refused by the CDN.
        req = urllib.request.Request(url, headers={"User-Agent": "hearthstone-lean-card-importer"})
        with urllib.request.urlopen(req) as resp:
            body = resp.read()
        digests[loc] = hashlib.sha256(body).hexdigest()
        raw[loc] = json.loads(body)
    write_snapshot(raw, args.build, digests)


def cmd_snapshot(args) -> None:
    raw_dir = Path(args.raw_dir)
    digests = {loc: hashlib.sha256((raw_dir / f"cards.collectible.{loc}.json").read_bytes()).hexdigest()
               for loc in LOCALES}
    write_snapshot(load_raw(raw_dir), args.build, digests)


# ---------------------------------------------------------------------------
# Translation into the Lean effect language
# ---------------------------------------------------------------------------

def plain(text: str, cjk: bool = False) -> str:
    """Card text without markup: tags, [x], $ / # (spell damage / healing markers), line breaks.

    Chinese text has no spaces between words, so there a line break is dropped,
    except after a bold keyword ("<b>嘲讽</b>\\n<b>圣盾</b>")."""
    text = text or ""
    if cjk:
        text = text.replace("</b>\n", "</b> ").replace("\n", "")
    text = re.sub(r"<[^>]+>", "", text)
    text = text.replace("[x]", "").replace("$", "").replace("#", "")
    text = text.replace("\u00a0", " ").replace("\n", " ")
    return re.sub(r"\s+", " ", text).strip()


N = r"(\d+)"
# Effects that work as a spell, a battlecry, or (untargeted ones) a deathrattle.
EFFECTS: list[tuple[str, callable, bool]] = [
    # (regex on lower-cased text, Lean term, needs a target)
    (rf"deal {N} damage\.", lambda m: f".damage {m[1]}", True),
    (rf"deal {N} damage to all enemy minions\.", lambda m: f".damageEnemyMinions {m[1]}", False),
    (rf"deal {N} damage to all enemies\.", lambda m: f".damageAllEnemies {m[1]}", False),
    (rf"deal {N} damage to the enemy hero\.", lambda m: f".damageEnemyHero {m[1]}", False),
    (rf"deal {N} damage to all minions\.", lambda m: f".damageAllMinions {m[1]}", False),
    (rf"give a minion \+{N}/\+{N}\.", lambda m: f".buff {m[1]} {m[2]}", True),
    # Blessing of Kings: "Give a minion +4/+4. (+4 Attack/+4 Health)"
    (rf"give a minion \+{N}/\+{N}\. \(\+{N} attack/\+{N} health\)",
     lambda m: f".buff {m[1]} {m[2]}" if (m[1], m[2]) == (m[3], m[4]) else None, True),
    (r"draw a card\.", lambda m: ".draw 1", False),
    (rf"draw {N} cards\.", lambda m: f".draw {m[1]}", False),
]
RANDOM_EFFECTS = [
    (rf"deal {N} damage randomly split among all (?:enemy characters|enemies)\.",
     lambda m: f".missiles {m[1]}"),
]

SUPPORTED_KEYWORDS = {"taunt": "taunt", "charge": "charge", "divine shield": "divineShield"}
KEYWORD_MECHANICS = {"taunt": "TAUNT", "charge": "CHARGE", "divine shield": "DIVINE_SHIELD"}
# Mechanics that may appear on an imported card. Anything else rules the card out.
ALLOWED_MECHANICS = {"TAUNT", "CHARGE", "DIVINE_SHIELD", "BATTLECRY", "DEATHRATTLE",
                     "AFFECTED_BY_SPELL_POWER", "ImmuneToSpellpower"}
# Keywords that are recognised (for the coverage report) but not modelled yet.
OTHER_KEYWORDS = ["rush", "lifesteal", "poisonous", "windfury", "stealth", "reborn",
                  "elusive", r"spell damage \+\d+", "mega-windfury", "immune"]


def match_effect(text: str, untargeted_only: bool = False) -> str | None:
    for pattern, make, targeted in EFFECTS:
        if untargeted_only and targeted:
            continue
        m = re.fullmatch(pattern, text)
        if m:
            return make(m)
    return None


def split_keywords(text: str, keywords: list[str]) -> tuple[list[str], str] | None:
    """Split a leading run of keywords ("Taunt. Divine Shield" / "Taunt, Charge") off the text."""
    alt = "|".join(keywords)
    m = re.match(rf"((?:(?:{alt})(?:[.,]? |[.,]?$))*)(.*)", text)
    if not m:
        return None
    found = re.findall(alt, m[1])
    return found, m[2]


@dataclass
class Translation:
    kind: str  # Lean term of type CardKind


def translate(card: dict) -> Translation | None:
    """The Lean `CardKind` of a card, or None if the engine cannot represent it exactly."""
    if card["type"] not in ("MINION", "SPELL"):
        return None
    mechanics = set(card.get("mechanics", []))
    if not mechanics <= ALLOWED_MECHANICS:
        return None
    if any(k in card for k in ("overload", "spellDamage", "hideStats", "hideCost", "questReward")):
        return None
    text = plain(card.get("text", {}).get("enUS", "")).lower()

    if card["type"] == "SPELL":
        eff = match_effect(text)
        if eff:
            return Translation(f".spell ({eff})")
        for pattern, make in RANDOM_EFFECTS:
            m = re.fullmatch(pattern, text)
            if m:
                return Translation(f".randomSpell ({make(m)})")
        return None

    # Minion: keywords, then at most one battlecry or deathrattle.
    split = split_keywords(text, list(SUPPORTED_KEYWORDS))
    if split is None:
        return None
    keywords, rest = split
    fields = [f"atk := {card['attack']}", f"hp := {card['health']}"]
    for kw in SUPPORTED_KEYWORDS:
        has_text = kw in keywords
        if has_text != (KEYWORD_MECHANICS[kw] in mechanics):
            return None  # text and mechanics disagree: do not guess
        if has_text:
            fields.append(f"{SUPPORTED_KEYWORDS[kw]} := true")
    battlecry = deathrattle = None
    if rest.startswith("battlecry: "):
        battlecry = match_effect(rest[len("battlecry: "):])
        if battlecry is None:
            return None
        fields.append(f"battlecry := some ({battlecry})")
    elif rest.startswith("deathrattle: "):
        deathrattle = match_effect(rest[len("deathrattle: "):], untargeted_only=True)
        if deathrattle is None:
            return None
        fields.append(f"deathrattle := some ({deathrattle})")
    elif rest:
        return None
    if (battlecry is not None) != ("BATTLECRY" in mechanics):
        return None
    if (deathrattle is not None) != ("DEATHRATTLE" in mechanics):
        return None
    return Translation(".minion { " + ", ".join(fields) + " }")


# ---------------------------------------------------------------------------
# Lean output
# ---------------------------------------------------------------------------

LEAN_KEYWORDS = {
    "at", "by", "do", "else", "end", "fun", "have", "if", "in", "let", "match", "then",
    "with", "from", "where", "show", "open", "def", "theorem", "structure", "class",
    "instance", "namespace", "section", "variable", "import", "deriving", "calc", "suffices",
    "obtain", "mutual", "inductive", "abbrev", "example", "axiom", "universe", "for", "unless",
    "return", "try", "catch", "finally", "macro", "syntax", "local", "private", "protected",
    "partial", "unsafe", "noncomputable", "attribute", "set_option", "this", "fun", "λ",
}

SET_PREFERENCE = ["CORE", "LEGACY", "EXPERT1", "VANILLA"]


def camel(name: str) -> str:
    name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    words = re.findall(r"[A-Za-z0-9]+", name.replace("'", ""))
    if not words:
        return "card"
    ident = words[0].lower() + "".join(w[:1].upper() + w[1:].lower() for w in words[1:])
    if ident[0].isdigit():
        ident = "c" + ident
    if ident in LEAN_KEYWORDS:
        ident += "Card"
    return ident


def lean_string(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def doc_text(s: str, cjk: bool = False) -> str:
    return plain(s, cjk).replace("-/", "- /")


CLASS_ZH = {
    "MAGE": "法师", "PALADIN": "圣骑士", "PRIEST": "牧师", "ROGUE": "潜行者", "SHAMAN": "萨满祭司",
    "WARLOCK": "术士", "WARRIOR": "战士", "HUNTER": "猎人", "DRUID": "德鲁伊",
    "DEMONHUNTER": "恶魔猎手", "DEATHKNIGHT": "死亡骑士", "NEUTRAL": "中立",
}
TYPE_ZH = {"MINION": "随从", "SPELL": "法术", "HERO": "英雄", "WEAPON": "武器", "LOCATION": "地标"}


@dataclass
class Entry:
    ident: str
    cards: list[dict]  # all printings with this translation, preferred printing first
    kind: str


def group_entries(cards: list[dict]) -> list[Entry]:
    by_name: dict[str, dict[tuple, list[dict]]] = defaultdict(dict)
    for c in cards:
        tr = translate(c)
        if tr is None:
            continue
        key = (c["cost"], tr.kind, c["name"]["zhCN"])
        by_name[camel(c["name"]["enUS"])].setdefault(key, []).append(c)

    def rank(c: dict) -> tuple:
        s = c["set"]
        return (SET_PREFERENCE.index(s) if s in SET_PREFERENCE else len(SET_PREFERENCE), c["dbfId"])

    entries = []
    for ident, variants in sorted(by_name.items()):
        groups = [sorted(g, key=rank) for g in variants.values()]
        groups.sort(key=lambda g: rank(g[0]))
        for i, g in enumerate(groups):
            name = ident if i == 0 else f"{ident}_{g[0]['set'].lower()}"
            entries.append(Entry(name, g, translate(g[0]).kind))
    names = [e.ident for e in entries]
    dup = [n for n, k in Counter(names).items() if k > 1]
    if dup:
        sys.exit(f"duplicate Lean names: {dup}")
    return entries


def render_lean(entries: list[Entry], header: dict) -> str:
    out = [
        "import Hearthstone.Basic",
        "",
        "/-!",
        "# 真实卡牌（自动生成）",
        "",
        "**这个文件由 `scripts/import_cards.py generate` 生成，请不要手动修改。**",
        "",
        f"数据来自 HearthstoneJSON（游戏版本 {header['build']}），保存在 `data/hearthstone/cards.json`。",
        "这里只收录规则引擎能**精确**表示的卡牌：卡牌的英文描述必须完整匹配脚本里的某个模板，",
        "而且不含引擎没有实现的机制。其余卡牌和它们缺少的机制见 `data/hearthstone/COVERAGE.md`。",
        "",
        "每张卡牌的定义名取自英文名（驼峰式）。同名但数值不同的版本（比如经典模式的旧版本）",
        "加上扩展包后缀，比如 `flamestrike_vanilla`。卡牌的 `name` 字段是简体中文名。",
        "",
        "与真实游戏的差别都来自引擎本身（见 `Rules.lean`），例如没有法术伤害、",
        "同时死亡的亡语按站位而不是按打出顺序结算。",
        "-/",
        "",
        "namespace Hearthstone.RealCards",
        "",
        "open Hearthstone",
        "",
    ]
    for e in entries:
        c = e.cards[0]
        cls = "、".join(CLASS_ZH.get(k, k) for k in (c.get("classes") or [c.get("cardClass", "NEUTRAL")]))
        stats = f"{c['attack']}/{c['health']}" if c["type"] == "MINION" else ""
        head = f"{c['name']['zhCN']} · {c['name']['enUS']}（{cls}，{c['cost']} 费{TYPE_ZH[c['type']]}"
        head += f"，{stats}）" if stats else "）"
        printings = "、".join(f"`{p['id']}`（{p['set']}）" for p in e.cards)
        out.append(f"/-- {head}")
        text = c.get("text", {})
        zh, en = doc_text(text.get("zhCN", ""), cjk=True), doc_text(text.get("enUS", ""))
        if zh or en:
            out.append("")
            out.append(f"{zh} / {en}")
        out.append("")
        out.append(f"卡牌 id：{printings} -/")
        out.append(f"def {e.ident} : Card :=")
        out.append(f"  {{ name := {lean_string(c['name']['zhCN'])}, cost := {c['cost']},")
        out.append(f"    kind := {e.kind} }}")
        out.append("")
    out.append("/-- 收录的所有卡牌（每个定义一项） -/")
    out.append("def all : List Card :=")
    out.append("  [" + ",\n   ".join(e.ident for e in entries) + "]")
    out.append("")
    out.append("/-- 按卡牌 id 查找：同一张卡的每个版本各占一项 -/")
    out.append("def byId : List (String × Card) :=")
    pairs = [(p["id"], e.ident) for e in entries for p in e.cards]
    pairs.sort()
    out.append("  [" + ",\n   ".join(f"({lean_string(i)}, {n})" for i, n in pairs) + "]")
    out.append("")
    out.append("end Hearthstone.RealCards")
    out.append("")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Coverage report
# ---------------------------------------------------------------------------

def template(text: str) -> str:
    return re.sub(r"\d+", "N", plain(text))


def missing_keyword(card: dict) -> str | None:
    """For a minion that would be importable if one unsupported keyword were modelled: that keyword."""
    if card["type"] != "MINION":
        return None
    text = plain(card.get("text", {}).get("enUS", "")).lower()
    split = split_keywords(text, list(SUPPORTED_KEYWORDS) + OTHER_KEYWORDS)
    if split is None:
        return None
    keywords, rest = split
    others = sorted({re.sub(r" \+\d+", "", k) for k in keywords if k not in SUPPORTED_KEYWORDS})
    if len(others) != 1:
        return None
    if rest and not (rest.startswith("battlecry: ") and match_effect(rest[11:])) \
            and not (rest.startswith("deathrattle: ") and match_effect(rest[13:], True)):
        return None
    return others[0]


def render_coverage(cards: list[dict], entries: list[Entry], header: dict) -> str:
    by_type = Counter(c["type"] for c in cards)
    imported = [p for e in entries for p in e.cards]
    imp_ids = {p["id"] for p in imported}
    imp_type = Counter(("随机法术" if e.kind.startswith(".randomSpell") else TYPE_ZH[p["type"]])
                       for e in entries for p in e.cards)
    rest = [c for c in cards if c["id"] not in imp_ids and c["type"] in ("MINION", "SPELL")]
    mech = Counter(m for c in rest for m in set(c.get("mechanics", [])) - ALLOWED_MECHANICS)
    no_mech = sum(1 for c in rest if not (set(c.get("mechanics", [])) - ALLOWED_MECHANICS))
    one_kw = Counter(k for c in cards if (k := missing_keyword(c)))
    templates = Counter(template(c["text"]["enUS"]) for c in rest if c.get("text"))

    L = [
        "# 真实卡牌覆盖率",
        "",
        "**由 `scripts/import_cards.py generate` 生成，请不要手动修改。**",
        "",
        f"数据：HearthstoneJSON，游戏版本 {header['build']}，共 {header['count']} 张可收藏卡牌。",
        "",
        "## 总览",
        "",
        "| 类型 | 卡牌数 | 已收录 |",
        "|---|---|---|",
    ]
    for t, n in by_type.most_common():
        got = sum(1 for p in imported if p["type"] == t)
        L.append(f"| {TYPE_ZH.get(t, t)} | {n} | {got} |")
    L += [
        "",
        f"已收录 {len(imported)} 张（{len(entries)} 个定义；同一张卡的不同版本合并成一个定义）："
        + "，".join(f"{k} {v} 张" for k, v in imp_type.most_common()) + "。",
        "",
        "## 下一步加什么机制",
        "",
        "### 只差一个关键词的随从",
        "",
        "这些随从的描述只有关键词（可能再加一个已支持的战吼或亡语），而且恰好有一个关键词引擎还不支持。",
        "实现这个关键词，就能多收录这么多张：",
        "",
        "| 关键词 | 卡牌数 |",
        "|---|---|",
    ]
    for k, n in one_kw.most_common():
        L.append(f"| {k.title()} | {n} |")
    L += [
        "",
        "### 未收录的随从和法术带有的机制",
        "",
        f"未收录的随从和法术共 {len(rest)} 张。下表按卡牌数排序（一张卡可以带多个机制）。"
        f"另有 {no_mech} 张不带未支持的机制标签，只是描述没有匹配到模板。",
        "",
        "| 机制 | 卡牌数 |",
        "|---|---|",
    ]
    for m, n in mech.most_common(30):
        L.append(f"| `{m}` | {n} |")
    L += [
        "",
        "### 最常见的描述模板（数字记作 N）",
        "",
        "| 描述 | 卡牌数 |",
        "|---|---|",
    ]
    for t, n in templates.most_common(30):
        L.append(f"| {t} | {n} |")
    L += [
        "",
        "## 已收录的卡牌",
        "",
        "图片链接指向 HearthstoneJSON 的卡图（仓库里不保存图片）。",
        "",
        "| Lean 定义 | 中文名 | 英文名 | 费用 | 身材 | 描述 | 卡牌 id |",
        "|---|---|---|---|---|---|---|",
    ]
    for e in sorted(entries, key=lambda e: (e.cards[0]["cost"], e.ident)):
        c = e.cards[0]
        stats = f"{c['attack']}/{c['health']}" if c["type"] == "MINION" else "法术"
        ids = " ".join(f"[{p['id']}]({IMAGE_URL.format(id=p['id'])})" for p in e.cards)
        L.append(f"| `{e.ident}` | {c['name']['zhCN']} | {c['name']['enUS']} | {c['cost']} | {stats} "
                 f"| {plain(c.get('text', {}).get('zhCN', ''), cjk=True)} | {ids} |")
    L.append("")
    return "\n".join(L)


def cmd_generate(args) -> None:
    snap = json.loads(SNAPSHOT.read_text("utf-8"))
    header = {k: v for k, v in snap.items() if k != "cards"}
    cards = snap["cards"]
    entries = group_entries(cards)
    LEAN_OUT.write_text(render_lean(entries, header), "utf-8")
    COVERAGE_OUT.write_text(render_coverage(cards, entries, header), "utf-8")
    n = sum(len(e.cards) for e in entries)
    print(f"wrote {LEAN_OUT.relative_to(ROOT)}: {len(entries)} definitions, {n} printings")
    print(f"wrote {COVERAGE_OUT.relative_to(ROOT)}")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fetch", help="download a build and write the snapshot")
    f.add_argument("--build", type=int, required=True)
    f.set_defaults(func=cmd_fetch)
    s = sub.add_parser("snapshot", help="write the snapshot from local raw files")
    s.add_argument("--raw-dir", required=True)
    s.add_argument("--build", type=int, required=True)
    s.set_defaults(func=cmd_snapshot)
    g = sub.add_parser("generate", help="generate RealCards.lean and COVERAGE.md from the snapshot")
    g.set_defaults(func=cmd_generate)
    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()

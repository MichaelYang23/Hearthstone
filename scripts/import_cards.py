#!/usr/bin/env python3
"""Import real Hearthstone cards into this repository.

Data source: HearthstoneJSON (https://hearthstonejson.com), a community project by
HearthSim that extracts card data from the game client. Card names, text and art are
(c) Blizzard Entertainment. Only text data is stored here; images are referenced by URL.

Steps (run from the repository root):

    # 1. Download the raw files of one game build (all cards, both enUS and zhCN text) and
    #    write the trimmed snapshot data/hearthstone/cards.json: the collectible cards, the
    #    tokens they summon by name ("Summon a 2/2 Squire"), the basic hero powers and the
    #    weapons those equip.
    python3 scripts/import_cards.py fetch --build 258741

    #    Or, with raw files you downloaded yourself (cards.enUS.json and cards.zhCN.json in DIR):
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
RAW_URL = "https://api.hearthstonejson.com/v1/{build}/{locale}/cards.json"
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
    return {loc: json.loads((raw_dir / f"cards.{loc}.json").read_text("utf-8")) for loc in LOCALES}


# Sets that never appear in a constructed game (Battlegrounds, Mercenaries, Tavern Brawl,
# solo adventures): their minions are not candidates for the tokens of collectible cards.
NON_CONSTRUCTED_SETS = {"BATTLEGROUNDS", "LETTUCE", "TB", "MISSIONS", "CREDITS", "HERO_SKINS",
                        "TAVERNS_OF_TIME", "PLACEHOLDER_202204", "WILD_WEST_HIDDEN"}


# The basic hero powers of the eleven classes and their upgraded versions.
HERO_POWER_IDS = [f"HERO_{n:02d}bp{v}" for n in range(1, 12) for v in ("", "2")]
# Hero power text names the weapon it equips generically ("Equip a 1/2 Dagger."); the
# weapon itself is a separate non-collectible card. `generate` checks the stats again.
HERO_POWER_WEAPONS = {"HERO_03bp": "CS2_082", "HERO_03bp2": "AT_132_ROGUEt"}
# The "{0}" placeholder the game client fills in with the token's stats (both locales), and
# the token's full name where the English text shortens it ("two {0} Recruits").
HERO_POWER_FILL = {"HERO_04bp": "1/1", "HERO_04bp2": "1/1"}
HERO_POWER_TEXT_FIX = {"HERO_04bp2": ("Recruits", "Silver Hand Recruits")}


def fill_hero_power(hp_id: str, text: str, english: bool = True) -> str:
    """A hero power text with the placeholders of `HERO_POWER_FILL` filled in."""
    if english and hp_id in HERO_POWER_TEXT_FIX:
        text = text.replace(*HERO_POWER_TEXT_FIX[hp_id])
    return text.replace("{0}", HERO_POWER_FILL[hp_id]) if hp_id in HERO_POWER_FILL else text


def plural_forms(name: str) -> set[str]:
    """A lower-case name and its plurals: "whelp" -> {"whelp", "whelps", "whelpes"}, "wolf" -> "wolves"."""
    forms = {name, name + "s", name + "es"}
    if name.endswith("y"):
        forms.add(name[:-1] + "ies")
    if name.endswith("f"):
        forms.add(name[:-1] + "ves")
    if name.endswith("fe"):
        forms.add(name[:-2] + "ves")
    if name.endswith("man"):
        forms.add(name[:-3] + "men")
    return forms


def referenced_tokens(collectible: list[dict], everything: list[dict]) -> list[str]:
    """Ids of the non-collectible minions that some collectible card mentions by stats and name
    ("2/2 Squire", "two 1/1 Spectral Spiders"). This is a generous filter that keeps the
    snapshot small; `generate` checks every use again, precisely."""
    follow = defaultdict(list)
    for c in collectible:
        for m in re.finditer(r"(\d+)/(\d+) ([a-z][a-z' -]*)", plain(c.get("text", "")).lower()):
            follow[(int(m[1]), int(m[2]))].append(m[3])
    out = []
    for c in everything:
        if c.get("collectible") or c.get("type") != "MINION" or c.get("set") in NON_CONSTRUCTED_SETS:
            continue
        after = follow.get((c.get("attack"), c.get("health")), [])
        forms = plural_forms(c["name"].lower())
        if any(re.match(rf"{re.escape(f)}(?![a-z])", a) for f in forms for a in after):
            out.append(c["id"])
    return out


def write_snapshot(raw: dict[str, list[dict]], build: int, digests: dict[str, str]) -> None:
    by_locale = {loc: {c["id"]: c for c in raw[loc]} for loc in LOCALES}
    en = by_locale["enUS"]
    ids = sorted((i for i, c in en.items() if c.get("collectible")), key=lambda i: en[i]["dbfId"])
    hero_power_ids = [i for i in HERO_POWER_IDS if i in en]
    powers = [dict(en[i], text=fill_hero_power(i, en[i].get("text", ""))) for i in hero_power_ids]
    token_ids = sorted(referenced_tokens([en[i] for i in ids] + powers, list(en.values())),
                       key=lambda i: en[i]["dbfId"])
    weapon_ids = sorted(set(HERO_POWER_WEAPONS.values()) & set(en), key=lambda i: en[i]["dbfId"])
    missing = [i for i in ids + token_ids + hero_power_ids + weapon_ids if i not in by_locale["zhCN"]]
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
        "token_count": len(token_ids),
        "hero_power_count": len(hero_power_ids),
    }
    lines = ["{"]
    for key, value in header.items():
        lines.append(f"  {json.dumps(key)}: {json.dumps(value, ensure_ascii=False)},")

    def rows(keys: list[str]) -> str:
        return ",\n".join("    " + json.dumps(trim({loc: by_locale[loc][i] for loc in LOCALES}),
                                                ensure_ascii=False, separators=(",", ":"))
                          for i in keys)
    lines.append('  "cards": [')
    lines.append(rows(ids))
    lines.append("  ],")
    lines.append('  "tokens": [')
    lines.append(rows(token_ids))
    lines.append("  ],")
    lines.append('  "hero_powers": [')
    lines.append(rows(hero_power_ids))
    lines.append("  ],")
    lines.append('  "weapons": [')
    lines.append(rows(weapon_ids))
    lines.append("  ]")
    lines.append("}")
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    SNAPSHOT.write_text("\n".join(lines) + "\n", "utf-8")
    print(f"wrote {SNAPSHOT.relative_to(ROOT)}: {len(ids)} cards, {len(token_ids)} tokens, "
          f"{len(hero_power_ids)} hero powers, {len(weapon_ids)} weapons (build {build})")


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
    digests = {loc: hashlib.sha256((raw_dir / f"cards.{loc}.json").read_bytes()).hexdigest()
               for loc in LOCALES}
    write_snapshot(load_raw(raw_dir), args.build, digests)


# ---------------------------------------------------------------------------
# Translation into the Lean effect language
# ---------------------------------------------------------------------------

def plain(text: str, cjk: bool = False) -> str:
    """Card text without markup: tags, [x], $ / # (spell damage / healing markers), line breaks.

    Chinese text has no spaces between words, so there a line break is dropped,
    except after a bold keyword ("<b>嘲讽</b>\\n<b>圣盾</b>")."""
    # A stray "&" follows some bold headings in both locales ("<b>Deathrattle:</b>& Summon ...")
    # and some commas ("After you cast a spell,& deal 1 damage ..."): a line-break hint, not text.
    text = (text or "").replace("</b>&", "</b>").replace(",&", ",").replace("，&", "，")
    if cjk:
        text = text.replace("</b>\n", "</b> ").replace("\n", "")
    text = re.sub(r"<[^>]+>", "", text)
    text = text.replace("[x]", "").replace("$", "").replace("#", "")
    text = text.replace("\u00a0", " ").replace("\n", " ")
    return re.sub(r"\s+", " ", text).strip()


# A card effect is parsed into a small tree that mirrors the Lean `Effect`:
#   ("target", scope, hits)  ("all", group, hits)  ("draw", n)  ("armor", n)
#   ("summon", n, token ident, for the opponent)
#   ("mana", n) (temporary mana crystals)
# and a hit is ("damage", n) / ("heal", n) / ("buff", atk, hp) / ("freeze",) / ("temp", atk) /
# ("immune",) / ("silence",) / ("destroy",).
# A scope is the Lean `Scope` without its leading dot: "minion", or with a condition
# "such .minion (.atkAtMost 3)" (see `lean_scope`).
# A card text is a sequence of sentences; each sentence is one clause, and the clauses
# are chained with `Effect.both` (resolved in order).

# Single-target phrases after "deal N damage" / "restore N health" (empty: any character).
SCOPES = {
    "": "character", " to a character": "character", " to a minion": "minion",
    " to an enemy minion": "enemyMinion", " to an enemy": "enemyCharacter",
    " to an enemy character": "enemyCharacter", " to a friendly minion": "friendlyMinion",
}
# Area phrases: the Lean `Group` constant (from the point of view of the card's owner).
GROUPS = {
    " to all enemy minions": "enemyMinionsOnly", " to all enemies": "enemies",
    " to all enemy characters": "enemies", " to the enemy hero": "enemyHeroOnly",
    " to all minions": "allMinions", " to all characters": "everyone",
    " to your hero": "myHeroOnly", " to all friendly characters": "friendlies",
    " to each hero": "heroes", " to both heroes": "heroes",
}
# Minion types: the data's `races` -> Lean `Tribe`, and the words card texts use for them.
TRIBES = {"BEAST": "beast", "DEMON": "demon", "DRAENEI": "draenei", "DRAGON": "dragon",
          "ELEMENTAL": "elemental", "MECHANICAL": "mech", "MURLOC": "murloc", "NAGA": "naga",
          "PIRATE": "pirate", "QUILBOAR": "quilboar", "TOTEM": "totem", "UNDEAD": "undead", "ALL": "all"}
TRIBE_WORDS = {"beast": "beast", "beasts": "beast", "demon": "demon", "demons": "demon",
               "draenei": "draenei", "dragon": "dragon", "dragons": "dragon", "elemental": "elemental",
               "elementals": "elemental", "mech": "mech", "mechs": "mech", "murloc": "murloc",
               "murlocs": "murloc", "naga": "naga", "pirate": "pirate", "pirates": "pirate",
               "quilboar": "quilboar", "totem": "totem", "totems": "totem", "undead": "undead"}
_TRIBE = "(?:" + "|".join(sorted(TRIBE_WORDS, key=len, reverse=True)) + ")"


def lean_tribes(card: dict) -> str:
    """The Lean list of a minion's (or token's) types: "[.beast, .undead]"."""
    return "[" + ", ".join("." + TRIBES[r] for r in card.get("races") or []) + "]"


def lean_scope(sc: str) -> str:
    return f"(.{sc})" if " " in sc else f".{sc}"


def such(base: str, cond: str) -> str:
    return f"such .{base} ({cond})"


# Single-target phrases with a condition: "a minion with 3 or less attack", "a friendly beast".
def cond_scope(phrase: str) -> str | None:
    if phrase in BUFF_SCOPES or phrase in SILENCE_SCOPES:
        return (BUFF_SCOPES | SILENCE_SCOPES)[phrase]
    if m := re.fullmatch(r"a minion with (\d+) or (less|more) attack", phrase):
        return such("minion", f".atkAtMost {m[1]}" if m[2] == "less" else f".atkAtLeast {m[1]}")
    if m := re.fullmatch(r"an? (damaged|undamaged) (enemy )?minion", phrase):
        return such("enemyMinion" if m[2] else "minion", "." + m[1])
    if m := re.fullmatch(rf"an? (friendly )?({_TRIBE})", phrase):
        return such("friendlyMinion" if m[1] else "minion", f".tribe .{TRIBE_WORDS[m[2]]}")
    return None


FREEZE_SCOPES = {"a character": "character", "a minion": "minion", "an enemy": "enemyCharacter",
                 "an enemy character": "enemyCharacter", "an enemy minion": "enemyMinion"}
FREEZE_GROUPS = {"all enemy minions": "enemyMinionsOnly", "all minions": "allMinions",
                 "all enemies": "enemies"}
BUFF_SCOPES = {"a minion": "minion", "a friendly minion": "friendlyMinion"}
SILENCE_SCOPES = {"a minion": "minion", "an enemy minion": "enemyMinion", "a friendly minion": "friendlyMinion"}
SILENCE_GROUPS = {"all minions": "allMinions", "all enemy minions": "enemyMinionsOnly",
                  "all friendly minions": "myMinionsOnly"}
COUNT_WORDS = {"a": 1, "an": 1, "one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6,
               "seven": 7}


# ---------------------------------------------------------------------------
# Tokens
# ---------------------------------------------------------------------------

# Keywords a token may have (the Lean `Token` fields). A token with Charge or Rush could
# attack the turn it is summoned; the engine leaves those out.
TOKEN_KEYWORDS = {"taunt": "taunt", "divine shield": "divineShield", "windfury": "windfury",
                  "lifesteal": "lifesteal", "poisonous": "poisonous", "stealth": "stealth",
                  "elusive": "elusive"}
TOKENS: list[dict] = []                   # the snapshot's tokens (set by load_tokens)
TOKEN_IDENTS: dict[tuple, str] = {}       # token key -> Lean name in `RealCards.Tokens`
TOKEN_CARDS: dict[tuple, dict] = {}       # token key -> the printing the Lean definition uses


def token_key(t: dict) -> tuple | None:
    """(English name, attack, health, keywords, types) of a token whose whole text is its keywords
    and whose mechanics are exactly those keywords; None for anything else."""
    if t.get("type") != "MINION" or "attack" not in t or "health" not in t or "hideStats" in t:
        return None
    kws, rest = leading_keywords(t.get("text", {}).get("enUS", ""))
    if plain(rest) or len(set(kws)) != len(kws) or any(k not in TOKEN_KEYWORDS for k in kws):
        return None
    if set(t.get("mechanics", [])) != {KEYWORDS[k][0] for k in kws}:
        return None
    return (t["name"]["enUS"].lower(), t["attack"], t["health"], tuple(sorted(kws)),
            tuple(sorted(t.get("races") or [])))


def load_tokens(tokens: list[dict]) -> None:
    TOKENS[:] = tokens
    TOKEN_IDENTS.clear()
    TOKEN_CARDS.clear()
    by_key = defaultdict(list)
    for t in tokens:
        if (k := token_key(t)) is not None:
            by_key[k].append(t)
    base = Counter(camel(k[0]) for k in by_key)
    long = Counter(k[:4] for k in by_key)
    for k, ts in sorted(by_key.items()):
        b = camel(k[0])
        ident = b if base[b] == 1 else f"{b}_{k[1]}_{k[2]}" + "".join("_" + camel(w) for w in k[3])
        if long[k[:4]] > 1:  # the same token with and without a type: name the types
            ident += "_" + ("".join(camel(r) for r in k[4]) or "noType")
        TOKEN_IDENTS[k] = ident
        TOKEN_CARDS[k] = min(ts, key=rank)


# Hero powers do not name their token by id: the basic Paladin hero powers summon CS2_101t.
HERO_POWER_TOKENS = {"HERO_04bp": "CS2_101t", "HERO_04bp2": "CS2_101t"}


def find_token(name: str, count: int, atk: int, hp: int, kws: list[str], owner: str) -> str | None:
    """The Lean name of the token that card `owner` summons with a "summon" clause, or None.

    Candidates are the snapshot's tokens with this name (plural when `count` > 1) and these
    stats. If some of them are the card's own tokens (id = the card's id + "t...", as in
    `EX1_573` -> `EX1_573t`), only those count. Every candidate must be a token the engine can
    model (no text but its keywords): card texts state a token's keywords ("with Taunt") but
    not always its other abilities. Among them exactly one may carry the clause's keywords.
    Card texts do not state a token's type either, and some tokens are printed both with and
    without one: a classic-mode (VAN_) card counts only VAN_ tokens if there are any, other
    cards only the others; if the candidates still disagree on the type, the card is left out."""
    cands = [t for t in TOKENS if t.get("attack") == atk and t.get("health") == hp and
             (t["name"]["enUS"].lower() == name if count == 1
              else name in plural_forms(t["name"]["enUS"].lower()))]
    if owner in HERO_POWER_TOKENS:
        cands = [t for t in cands if t["id"] == HERO_POWER_TOKENS[owner]]
    base = re.sub(r"^(CORE|VAN)_", "", owner)
    own = [t for t in cands if t["id"].startswith((owner + "t", base + "t"))]
    pool = own or cands
    era = [t for t in pool if t["id"].startswith("VAN_") == owner.startswith("VAN_")]
    keys = {token_key(t) for t in (era or pool)}
    if None in keys:
        return None
    match = [k for k in keys if list(k[3]) == sorted(kws)]
    return TOKEN_IDENTS[match[0]] if len(match) == 1 else None



def parse_clause(c: str, owner: str = ""):
    if m := re.fullmatch(r"(deal|restore) (\d+) (damage|health)(.*?)( and freeze (?:it|them))?", c):
        verb, n, noun, where, freeze = m.groups()
        if (verb, noun) not in {("deal", "damage"), ("restore", "health")}:
            return None
        if freeze and verb != "deal":
            return None
        hits = [("damage" if verb == "deal" else "heal", int(n))] + ([("freeze",)] if freeze else [])
        if where in SCOPES and freeze != " and freeze them":
            return ("target", SCOPES[where], hits)
        if where.startswith(" to ") and (sc := cond_scope(where[4:])) and sc.startswith("such") and \
                freeze != " and freeze them":
            return ("target", sc, hits)
        if where in GROUPS and freeze != " and freeze it":
            return ("all", GROUPS[where], hits)
        return None
    if m := re.fullmatch(r"silence (all (?:enemy |friendly )?minions)(?:, then give them \+(\d+)/\+(\d+))?", c):
        hits = [("silence",)] + ([("buff", int(m[2]), int(m[3]))] if m[2] else [])
        return ("all", SILENCE_GROUPS[m[1]], hits)
    if m := re.fullmatch(r"silence (.*?)(?:, then (deal (\d+) damage to it|give it \+(\d+) health))?", c):
        hits = [("silence",)]
        if m[3]:
            hits.append(("damage", int(m[3])))
        elif m[4]:
            hits.append(("buff", 0, int(m[4])))
        return ("target", SILENCE_SCOPES[m[1]], hits) if m[1] in SILENCE_SCOPES else None
    if m := re.fullmatch(r"freeze (.*)", c):
        if m[1] in FREEZE_SCOPES:
            return ("target", FREEZE_SCOPES[m[1]], [("freeze",)])
        if m[1] in FREEZE_GROUPS:
            return ("all", FREEZE_GROUPS[m[1]], [("freeze",)])
        return None
    if m := re.fullmatch(r"give (a minion|a friendly minion) \+(\d+)/\+(\d+)", c):
        return ("target", BUFF_SCOPES[m[1]], [("buff", int(m[2]), int(m[3]))])
    if m := re.fullmatch(r"give (a minion|a friendly minion|your minions) \+(\d+) attack this turn", c):
        hits = [("temp", int(m[2]))]
        return ("all", "myMinionsOnly", hits) if m[1] == "your minions" else ("target", BUFF_SCOPES[m[1]], hits)
    if m := re.fullmatch(r"give (a minion|a friendly minion|your minions) \+(\d+) (attack|health)", c):
        n = int(m[2])
        hits = [("buff", n, 0) if m[3] == "attack" else ("buff", 0, n)]
        return ("all", "myMinionsOnly", hits) if m[1] == "your minions" else ("target", BUFF_SCOPES[m[1]], hits)
    if m := re.fullmatch(r"give your minions \+(\d+)/\+(\d+)", c):
        return ("all", "myMinionsOnly", [("buff", int(m[1]), int(m[2]))])
    if m := re.fullmatch(r"give your hero \+(\d+) attack( and immune)? this turn", c):
        return ("all", "myHeroOnly", [("temp", int(m[1]))] + ([("immune",)] if m[2] else []))
    if c == "your hero is immune this turn":
        return ("all", "myHeroOnly", [("immune",)])
    if m := re.fullmatch(r"give (a minion|a friendly minion) immune this turn", c):
        return ("target", BUFF_SCOPES[m[1]], [("immune",)])
    if m := SUMMON.fullmatch(c):
        count = COUNT_WORDS[m[1]]
        tok = find_token(m[4], count, int(m[2]), int(m[3]), re.findall(_KW, m[5] or ""), owner)
        return None if tok is None else ("summon", count, tok, bool(m[6]))
    if m := re.fullmatch(r"gain (\d+) mana crystals? this turn only", c):
        return ("mana", int(m[1]))
    if c == "destroy all minions":
        return ("all", "allMinions", [("destroy",)])
    if m := re.fullmatch(r"destroy (.*)", c):
        sc = cond_scope(m[1])
        return None if sc is None else ("target", sc, [("destroy",)])
    if m := re.fullmatch(r"give (.*) \+(\d+)/\+(\d+)", c):
        sc = cond_scope(m[1])
        if sc is not None and sc.startswith("such"):
            return ("target", sc, [("buff", int(m[2]), int(m[3]))])
    if c == "draw a card":
        return ("draw", 1)
    if m := re.fullmatch(r"draw (\d+) cards", c):
        return ("draw", int(m[1]))
    if m := re.fullmatch(r"gain (\d+) armor", c):
        return ("armor", int(m[1]))
    return None


def parse_effect(text: str, owner: str = "") -> list | None:
    """The clauses of a whole effect text ("deal 3 damage. draw a card."), or None.

    At most one clause may take a target: the target chosen when the card is played."""
    # Blessing of Kings repeats its buff: "Give a minion +4/+4. (+4 Attack/+4 Health)"
    repeated = None
    if m := re.fullmatch(r"(.*\.) \(\+(\d+) attack/\+(\d+) health\)", text):
        text, repeated = m[1], ("buff", int(m[2]), int(m[3]))
    if not text.endswith("."):
        return None
    clauses = []
    for sentence in text[:-1].split(". "):
        clause = parse_clause(sentence, owner)
        if clause is None:
            return None
        clauses.append(clause)
    if repeated and (len(clauses) != 1 or clauses[0][0] != "target" or clauses[0][2] != [repeated]):
        return None
    if sum(1 for c in clauses if c[0] == "target") > 1:
        return None
    return clauses


def lean_hit(h: tuple) -> str:
    return {"damage": lambda: f".damage {h[1]}", "heal": lambda: f".heal {h[1]}",
            "buff": lambda: f".buff {h[1]} {h[2]}", "freeze": lambda: ".freeze",
            "temp": lambda: f".tempAtk {h[1]}", "immune": lambda: ".immune",
            "silence": lambda: ".silence", "destroy": lambda: ".destroy"}[h[0]]()


def lean_clause(c: tuple) -> str:
    hits = lambda hs: "[" + ", ".join(lean_hit(h) for h in hs) + "]"
    if c[0] == "target":
        return f".target {lean_scope(c[1])} {hits(c[2])}"
    if c[0] == "all":
        return f".all .{c[1]} {hits(c[2])}"
    if c[0] == "draw":
        return f".draw {c[1]}"
    if c[0] == "summon":
        return f".summon {c[1]} Tokens.{c[2]} {'true' if c[3] else 'false'}"
    if c[0] == "mana":
        return f".gainMana {c[1]}"
    return f".gainArmor {c[1]}"


def lean_effect(clauses: list) -> str:
    """Chain clauses with `Effect.both`, right-nested: `.both e₁ (.both e₂ e₃)`."""
    if len(clauses) == 1:
        return lean_clause(clauses[0])
    return f".both ({lean_clause(clauses[0])}) ({lean_effect(clauses[1:])})"


def hits_of(clauses: list) -> list:
    return [h for c in clauses if c[0] in ("target", "all") for h in c[2]]


RANDOM_EFFECTS = [
    (rf"deal (\d+) damage randomly split among all (?:enemy characters|enemies)\.",
     lambda m: f".missiles {m[1]}"),
]

# Minion keywords that the engine models: text (lower case) -> (mechanic tag, MinionSpec field).
KEYWORDS = {
    "taunt": ("TAUNT", "taunt"), "charge": ("CHARGE", "charge"),
    "divine shield": ("DIVINE_SHIELD", "divineShield"), "rush": ("RUSH", "rush"),
    "windfury": ("WINDFURY", "windfury"), "lifesteal": ("LIFESTEAL", "lifesteal"),
    "poisonous": ("POISONOUS", "poisonous"), "stealth": ("STEALTH", "stealth"),
    "elusive": ("ELUSIVE", "elusive"), "reborn": ("REBORN", "reborn"),
}
# Weapon keywords: text -> (mechanic tag, WeaponSpec field).
WEAPON_KEYWORDS = {"windfury": ("WINDFURY", "windfury"), "lifesteal": ("LIFESTEAL", "lifesteal"),
                   "poisonous": ("POISONOUS", "poisonous")}
SPELL_DAMAGE = re.compile(r"spell damage \+(\d+)")
# "Summon two 2/2 Treants", "summon a 1/1 Imp with Taunt and Divine Shield for your opponent"
_KW = "(?:" + "|".join(KEYWORDS) + ")"
SUMMON = re.compile(rf"summon ({'|'.join(COUNT_WORDS)}) (\d+)/(\d+) ([a-z' -]+?)"
                    rf"(?: with ({_KW}(?:(?:, |,? and ){_KW})*))?( for your opponent)?")
# Mechanics that may appear on an imported card. Anything else rules the card out.
MINION_MECHANICS = {m for m, _ in KEYWORDS.values()} | {"SPELLPOWER", "BATTLECRY", "DEATHRATTLE", "FREEZE",
                                                     "TRIGGER_VISUAL", "AURA", "ADJACENT_BUFF"}
SPELL_MECHANICS = {"FREEZE", "SILENCE"}
WEAPON_MECHANICS = {m for m, _ in WEAPON_KEYWORDS.values()} | {"BATTLECRY", "DEATHRATTLE", "FREEZE"}
# Split-damage spells carry ImmuneToSpellpower: spell damage adds missiles instead.
RANDOM_SPELL_MECHANICS = {"ImmuneToSpellpower"}
# Combo, Choose One, Secret, Overload and Discover are handled before the card's type (see `translate`).
CARD_MECHANICS = {"COMBO", "CHOOSE_ONE", "SECRET", "OVERLOAD", "DISCOVER"}
ALLOWED_MECHANICS = MINION_MECHANICS | SPELL_MECHANICS | RANDOM_SPELL_MECHANICS | WEAPON_MECHANICS | CARD_MECHANICS

BOLD_KEYWORD = re.compile(r"\s*<b>([^<:]+)</b>[.,]?")


def leading_keywords(raw: str) -> tuple[list[str], str]:
    """Split the leading bold keywords off a raw card text:
    "<b>Taunt</b>\n<b>Battlecry:</b> ..." -> (["taunt"], "\n<b>Battlecry:</b> ...")."""
    raw = raw.replace("[x]", "").replace("\u00a0", " ")
    found = []
    while m := BOLD_KEYWORD.match(raw):
        # One bold run can list several keywords: "<b>Charge, Divine Shield, Taunt, Windfury</b>"
        found += [re.sub(r"\s+", " ", k).strip().lower() for k in m[1].split(",")]
        raw = raw[m.end():]
    return found, raw


def damage_marks(raw: str) -> list[str]:
    """How the damage numbers are written in the raw text: "$3" (affected by spell damage) or "3"."""
    return re.findall(r"[Dd]eal (\S+?) damage", raw.replace("\u00a0", " "))


# Triggered abilities: opening phrase -> Lean `Event`.
TRIGGERS = [
    ("at the end of your turn, ", "endOfTurn"),
    ("whenever this minion takes damage, ", "selfDamaged"),
    ("whenever a friendly minion takes damage, ", "friendlyDamaged"),
    ("whenever a minion takes damage, ", "anyDamaged"),
    ("whenever you cast a spell, ", "castSpell"),
    ("whenever this minion attacks, ", "attacks"),
    ("whenever this attacks, ", "attacks"),
    ("after you cast a spell, ", "afterSpell"),
    ("after you play a minion, ", "played"),
    # The engine resolves this event after the attack ("whenever your hero attacks" would
    # resolve before the damage, so it is not mapped here).
    ("after your hero attacks, ", "heroAttacks"),
    ("after you summon a minion, ", "summoned"),
    ("whenever you summon a minion, ", "summoned"),
    ("whenever a minion is healed, ", "minionHealed"),
    ("whenever a character is healed, ", "characterHealed"),
    ("after a friendly minion dies, ", "friendlyDies"),
    ("whenever a friendly minion dies, ", "friendlyDies"),
    ("whenever one of your other minions dies, ", "friendlyDies"),
    ("after a minion dies, ", "anyDies"),
    ("whenever a minion dies, ", "anyDies"),
]
# Counted events whose triggers the engine resolves only with quiet reactions (no summon, no
# healing), so that they cannot set off themselves again (see `Rules.lean`). A card whose
# reaction is not quiet would be silently ignored by the engine: such cards are left out.
QUIET_EVENTS = {"summoned", "minionHealed", "characterHealed", "friendlyDies", "anyDies"}
# Action events (at most once per action): only these resolve area reactions ("deal 1 damage to
# all minions"); the counted events (damage, healing, summons, deaths) skip them (`Reaction.counted`).
ACTION_EVENTS = {"endOfTurn", "castSpell", "attacks", "afterSpell", "played", "heroAttacks"}


def quiet(reaction: str, hits: list) -> bool:
    return not reaction.startswith(".summon") and not any(h[0] == "heal" for h in hits)


def parse_reaction(c: str, owner: str = "") -> tuple[str, list] | None:
    """What a trigger does (one clause): the Lean `Reaction` and its hits, or None.
    A reaction never targets and never touches a minion other than its own."""
    if m := re.fullmatch(r"gain \+(\d+) attack this turn", c):
        return f".gainTemp {m[1]}", [("temp", int(m[1]))]
    if m := re.fullmatch(r"gain \+(\d+)/\+(\d+)", c):
        return f".gain {m[1]} {m[2]}", [("buff", int(m[1]), int(m[2]))]
    if m := re.fullmatch(r"gain \+(\d+) (attack|health)", c):
        a, h = (m[1], 0) if m[2] == "attack" else (0, m[1])
        return f".gain {a} {h}", [("buff", int(a), int(h))]
    clause = parse_clause(c, owner)
    if clause is None:
        return None
    if clause[0] == "draw":
        return f".draw {clause[1]}", []
    if clause[0] == "armor":
        return f".gainArmor {clause[1]}", []
    if clause[0] == "summon" and not clause[3]:
        return f".summon {clause[1]} Tokens.{clause[2]}", []
    if clause[0] == "all" and clause[1] in ("myHeroOnly", "enemyHeroOnly") and \
            all(h[0] in ("damage", "heal") or (clause[1] == "myHeroOnly" and h[0] in ("temp", "immune"))
                for h in clause[2]):
        mine = "true" if clause[1] == "myHeroOnly" else "false"
        return f".hero {mine} [" + ", ".join(lean_hit(h) for h in clause[2]) + "]", clause[2]
    if clause[0] == "all":
        return f".area .{clause[1]} [" + ", ".join(lean_hit(h) for h in clause[2]) + "]", clause[2]
    return None


# Auras: text -> Lean `Aura`. Only attack and spell cost auras are modelled.
AURAS = [
    (r"adjacent minions have \+(\d+) attack\.", lambda m: f".adjacentAtk {m[1]}"),
    (r"your other minions have \+(\d+) attack\.", lambda m: f".othersAtk {m[1]}"),
    (r"your spells cost \((\d+)\) less \(but not less than 1\)\.", lambda m: f".spellCost {m[1]} true"),
    (r"your spells cost \((\d+)\) less\.", lambda m: f".spellCost {m[1]} false"),
    (rf"your other ({_TRIBE}) have \+(\d+) attack\.", lambda m: f".tribeAtk .{TRIBE_WORDS[m[1]]} {m[2]}"),
]


def minion_effect(rest: str, owner: str = "") -> tuple[str, object] | None | bool:
    """The battlecry, deathrattle, trigger or aura of a minion text without its keywords:
    ("battlecry", clauses) / ("deathrattle", clauses) / ("trigger", (event, reaction, hits)) /
    ("aura", Lean aura), False for no text, None if unsupported."""
    if not rest:
        return False
    for pattern, make in AURAS:
        if m := re.fullmatch(pattern, rest):
            return "aura", make(m)
    for head in ("battlecry", "deathrattle"):
        if rest.startswith(head + ": "):
            clauses = parse_effect(rest[len(head) + 2:], owner)
            if clauses is None:
                return None
            if head == "deathrattle" and any(c[0] == "target" for c in clauses):
                return None  # deathrattles cannot target
            return head, clauses
    for phrase, event in TRIGGERS:
        if rest.startswith(phrase) and rest.endswith("."):
            reaction = parse_reaction(rest[len(phrase):-1], owner)
            if reaction is None or (event in QUIET_EVENTS and not quiet(*reaction)):
                return None
            if reaction[0].startswith(".area") and event not in ACTION_EVENTS:
                return None
            return "trigger", (event, *reaction)
    return None


ZH_NUMERALS = {"二": 2, "两": 2, "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9, "十": 10}


@dataclass
class Translation:
    kind: str  # Lean term of type CardKind
    overload: int = 0
    discover: str | None = None  # Lean term of type Discover


# The ways an Overload is written: "<b>Overload:</b> (2)", "<b><b>Overload</b>:</b> (2)",
# "<b>Overload</b>: (2)", "<b>Windfury, Overload:</b> (2)". The overload is the last thing on the card.
OVERLOAD_TAIL = re.compile(r"(.*?)\s*<b>Overload:</b>\s*\((\d+)\)\s*", re.S)
OVERLOAD_IN_KEYWORDS = re.compile(r"(.*?),\s*Overload:</b>\s*\((\d+)\)\s*", re.S)


def split_overload(card: dict, raw: str) -> tuple[str, int] | None:
    """The card text without its Overload and the number of locked crystals, or None
    if the Overload is written anywhere but at the end, or disagrees with the card's data."""
    n = card.get("overload", 0)
    if not n:
        return (raw, 0) if "overload" not in plain(raw).lower() else None
    raw = raw.replace("<b><b>Overload</b>:</b>", "<b>Overload:</b>").replace("<b>Overload</b>:", "<b>Overload:</b>")
    if m := OVERLOAD_TAIL.fullmatch(raw):
        rest = m[1]
    elif m := OVERLOAD_IN_KEYWORDS.fullmatch(raw):
        rest = m[1] + "</b>"
    else:
        return None
    if int(m[2]) != n or "overload" in plain(rest).lower():
        return None
    return rest, n


# What a Discover offers ("discover a spell", "discover a copy of a minion in your deck"):
# phrase -> (Lean `DiscoverSource`, Lean `CardFilter`). Discovers from other classes, of a minion
# type or with a changed cost are not modelled.
DISCOVER_FILTERS = {"card": ".any", "spell": ".spell", "minion": ".minion", "weapon": ".weapon",
                    "taunt minion": ".tauntMinion"}


def parse_discover(text: str) -> str | None:
    """"a spell." / "a 3-cost card." / "a card from your deck." -> the Lean `Discover`, or None."""
    if m := re.fullmatch(r"a (\d+)-cost card\.", text):
        source, filt = ".pool", f"(.cost {m[1]})"
    elif m := re.fullmatch(r"a copy of an? (card|spell|minion|weapon) in your deck\.", text):
        source, filt = ".deckCopy", DISCOVER_FILTERS[m[1]]
    elif m := re.fullmatch(r"an? (card|spell|minion|weapon) from your deck\.", text):
        source, filt = ".deck", DISCOVER_FILTERS[m[1]]
    elif m := re.fullmatch(r"an? (card|spell|minion|weapon|taunt minion)\.", text):
        source, filt = ".pool", DISCOVER_FILTERS[m[1]]
    elif m := re.fullmatch(rf"an? ({_TRIBE})\.", text):
        source, filt = ".pool", f"(.tribe .{TRIBE_WORDS[m[1]]})"
    else:
        return None
    return f"{{ source := {source}, filter := {filt} }}"


def split_discover(card: dict, raw: str, mechanics: set) -> tuple[str, set, str] | None:
    """A card whose last effect is a Discover, as (the text before it, its mechanics, the Lean
    `Discover`), or None. A minion's battlecry must be the Discover alone (the minion keeps its
    keywords); a spell may have other effects before it ("Deal $2 damage. Discover a spell.")."""
    if card["type"] == "MINION":
        keywords, rest_raw = leading_keywords(raw)
        m = re.fullmatch(r"battlecry: discover (.*)", plain(rest_raw).lower())
        if m is None or "BATTLECRY" not in mechanics:
            return None
        base_raw, mechanics, what = "".join(f"<b>{k}</b> " for k in keywords), mechanics - {"BATTLECRY"}, m[1]
    elif card["type"] == "SPELL":
        m = re.fullmatch(r"(.*?)\s*<b>Discover</b>(.*)", raw.replace("[x]", ""), re.S)
        if m is None:
            return None
        base_raw, what = m[1], plain(m[2]).lower()
    else:
        return None
    disc = parse_discover(what)
    if disc is None or "discover" in plain(base_raw).lower():
        return None
    return base_raw, mechanics - {"DISCOVER"}, disc


def translate(card: dict) -> Translation | None:
    """The Lean `CardKind` of a card (with its Overload and Discover), or None if the engine
    cannot represent it exactly."""
    if card["type"] not in ("MINION", "SPELL", "WEAPON"):
        return None
    if any(k in card for k in ("hideStats", "hideCost", "questReward")):
        return None
    mechanics = set(card.get("mechanics", []))
    raw = card.get("text", {}).get("enUS", "").replace("</b>&", "</b>")  # see `plain`
    text = plain(raw).lower()
    # The two texts must carry the same numbers: guards against one locale missing a
    # sentence (one printing's English text lacks the "Gain 3 Armor to upgrade" note).
    zh = plain(card.get("text", {}).get("zhCN", ""), cjk=True)
    # Card draws are written in Chinese numerals there: "抽两张牌" (draw 2 cards). Other counts
    # are words in English too ("plays three cards" / "使用三张牌").
    zh = re.sub(r"抽([二两三四五六七八九十])张", lambda m: f"抽{ZH_NUMERALS[m[1]]}张", zh)
    # So are temporary mana crystals: "获得一个法力水晶" (gain 1 mana crystal).
    zh = re.sub(r"获得([一二两三四五六七八九十])个法力水晶",
                lambda m: f"获得{({"一": 1} | ZH_NUMERALS)[m[1]]}个法力水晶", zh)
    if sorted(re.findall(r"\d+", text)) != sorted(re.findall(r"\d+", zh)):
        return None
    if ("OVERLOAD" in mechanics) != bool(card.get("overload")):
        return None
    split = split_overload(card, raw)
    if split is None:
        return None
    raw, overload = split
    mechanics -= {"OVERLOAD"}
    discover = None
    if "DISCOVER" in mechanics:
        if mechanics & {"COMBO", "CHOOSE_ONE", "SECRET"}:
            return None
        split = split_discover(card, raw, mechanics)
        if split is None:
            return None
        raw, mechanics, discover = split
        if card["type"] == "SPELL" and not plain(raw):
            # A spell that only discovers: its effect is nothing (drawing no card).
            return None if mechanics else Translation(".spell (.draw 0)", overload, discover)
    elif "discover" in plain(raw).lower():
        return None
    if "COMBO" in mechanics:
        tr = translate_combo(card, raw, mechanics - {"COMBO"})
    elif "CHOOSE_ONE" in mechanics:
        tr = translate_choose(card, raw, mechanics - {"CHOOSE_ONE"})
    elif "SECRET" in mechanics:
        tr = translate_secret(card, raw, mechanics - {"SECRET"})
    else:
        tr = translate_plain(card, raw, mechanics)
    return None if tr is None else Translation(tr.kind, overload, discover)


def translate_plain(card: dict, raw: str, mechanics: set) -> Translation | None:
    """A card without Combo, Choose One or Secret, from its raw English text and mechanics.
    Combo and Choose One cards are translated by rewriting them into such texts."""
    text = plain(raw).lower()
    if card["type"] == "WEAPON":
        return translate_weapon(card, raw, mechanics)

    if card["type"] == "SPELL":
        if "spellDamage" in card:
            return None
        for pattern, make in RANDOM_EFFECTS:
            m = re.fullmatch(pattern, text)
            # The missile count must be written "$N": spell damage adds missiles.
            if m and mechanics <= RANDOM_SPELL_MECHANICS and damage_marks(raw) == [f"${m[1]}"]:
                return Translation(f".randomSpell ({make(m)})")
        clauses = parse_effect(text, card["id"])
        if clauses is None or not mechanics <= SPELL_MECHANICS:
            return None
        # Every damage number must be marked "$" (spell damage applies to it).
        if any(not mark.startswith("$") for mark in damage_marks(raw)):
            return None
        if ("FREEZE" in mechanics) != (("freeze",) in hits_of(clauses)):
            return None
        # Not every silencing spell carries the SILENCE tag, but every tagged one silences.
        if "SILENCE" in mechanics and ("silence",) not in hits_of(clauses):
            return None
        return Translation(f".spell ({lean_effect(clauses)})")

    # Minion: keywords, then at most one battlecry or deathrattle.
    if not mechanics <= MINION_MECHANICS or "$" in raw:
        return None
    keywords, rest_raw = leading_keywords(raw)
    fields = [f"atk := {card['attack']}", f"hp := {card['health']}"]
    spell_damage = 0
    for kw in keywords:
        if m := SPELL_DAMAGE.fullmatch(kw):
            if spell_damage:
                return None
            spell_damage = int(m[1])
        elif kw not in KEYWORDS:
            return None
    if len(set(keywords)) != len(keywords):
        return None
    for kw, (mech, field) in KEYWORDS.items():
        if (kw in keywords) != (mech in mechanics):
            return None  # text and mechanics disagree: do not guess
        if kw in keywords:
            fields.append(f"{field} := true")
    if spell_damage != card.get("spellDamage", 0) or bool(spell_damage) != ("SPELLPOWER" in mechanics):
        return None
    if spell_damage:
        fields.append(f"spellDamage := {spell_damage}")
    if card.get("races"):
        fields.append(f"tribes := {lean_tribes(card)}")
    effect = minion_effect(plain(rest_raw).lower(), card["id"])
    if effect is None:
        return None
    head, payload = effect if effect else (None, None)
    clauses = payload if head in ("battlecry", "deathrattle") else []
    hits = hits_of(clauses) + (payload[2] if head == "trigger" else [])
    for h, mech in (("battlecry", "BATTLECRY"), ("deathrattle", "DEATHRATTLE"), ("trigger", "TRIGGER_VISUAL"),
                    ("aura", "AURA")):
        if (head == h) != (mech in mechanics):
            return None
    if ("ADJACENT_BUFF" in mechanics) != (head == "aura" and payload.startswith(".adjacentAtk")):
        return None
    if ("FREEZE" in mechanics) != (("freeze",) in hits):
        return None
    # Damage dealt by a minion's own effect would trigger its lifesteal / poisonous and
    # break its stealth; the engine applies those keywords only in combat, so leave such cards out.
    if any(h[0] == "damage" for h in hits) and \
            any(k in keywords for k in ("lifesteal", "poisonous", "stealth")):
        return None
    if head == "trigger":
        fields.append(f"trigger := some {{ event := .{payload[0]}, reaction := {payload[1]} }}")
    elif head == "aura":
        fields.append(f"aura := some ({payload})")
    elif head:
        fields.append(f"{head} := some ({lean_effect(clauses)})")
    return Translation(".minion { " + ", ".join(fields) + " }")


def durability(w: dict) -> int:
    """A weapon's durability. The data stores it in the `health` field (`durability` is 0)."""
    return w.get("health") or w.get("durability") or 0


def translate_weapon(card: dict, raw: str, mechanics: set) -> Translation | None:
    """A weapon: keywords, then "Your hero is Immune while attacking.", a battlecry, a
    deathrattle, or "Battlecry and Deathrattle: ..." (the same effect twice)."""
    if not mechanics <= WEAPON_MECHANICS or "$" in raw or not durability(card):
        return None
    keywords, rest_raw = leading_keywords(raw)
    if len(set(keywords)) != len(keywords) or any(k not in WEAPON_KEYWORDS for k in keywords):
        return None
    fields = [f"atk := {card['attack']}", f"durability := {durability(card)}"]
    for kw, (mech, field) in WEAPON_KEYWORDS.items():
        if (kw in keywords) != (mech in mechanics):
            return None
        if kw in keywords:
            fields.append(f"{field} := true")
    rest = plain(rest_raw).lower()
    battlecry = deathrattle = None
    if rest == "your hero is immune while attacking.":
        fields.append("immuneAttacking := true")
    elif m := re.fullmatch(r"(battlecry and deathrattle|battlecry|deathrattle): (.*)", rest):
        clauses = parse_effect(m[2], card["id"])
        if clauses is None:
            return None
        if "battlecry" in m[1]:
            battlecry = clauses
        if "deathrattle" in m[1]:
            if any(c[0] == "target" for c in clauses):
                return None  # deathrattles cannot target
            deathrattle = clauses
    elif rest:
        return None
    if ("BATTLECRY" in mechanics) != (battlecry is not None) or \
            ("DEATHRATTLE" in mechanics) != (deathrattle is not None):
        return None
    hits = hits_of(battlecry or []) + hits_of(deathrattle or [])
    if ("FREEZE" in mechanics) != (("freeze",) in hits):
        return None
    # As for minions: the engine applies lifesteal and poisonous only to the hero's attacks.
    if any(h[0] == "damage" for h in hits) and any(k in keywords for k in ("lifesteal", "poisonous")):
        return None
    if battlecry:
        fields.append(f"battlecry := some ({lean_effect(battlecry)})")
    if deathrattle:
        fields.append(f"deathrattle := some ({lean_effect(deathrattle)})")
    return Translation(".weapon { " + ", ".join(fields) + " }")


# ---------------------------------------------------------------------------
# Combo, Choose One, Secret
# ---------------------------------------------------------------------------
# A Combo or Choose One card is two cards in one (Lean `.combo base combo` / `.choose a b`).
# Each half is written out as a plain card text (and its mechanics) and translated by
# `translate_plain`, so it passes the same checks as any other card.

def variant(card: dict, atk: int = 0, hp: int = 0) -> dict:
    """The card with its attack / health raised (a minion's "Gain +1/+1", a weapon's "+2 Attack")."""
    v = dict(card)
    if atk:
        v["attack"] = card["attack"] + atk
    if hp:
        v["health"] = card["health"] + hp
    return v


def stat_gain(text: str) -> tuple[int, int] | None:
    """"gain +1/+1." / "gain +2 attack." -> (attack, health)."""
    if m := re.fullmatch(r"gain \+(\d+)/\+(\d+)\.", text):
        return int(m[1]), int(m[2])
    if m := re.fullmatch(r"gain \+(\d+) (attack|health)\.", text):
        return (int(m[1]), 0) if m[2] == "attack" else (0, int(m[1]))
    return None


def translate_combo(card: dict, raw: str, mechanics: set) -> Translation | None:
    """"<base> Combo: <extra>": the combo half is played when another card was played earlier
    this turn. Three shapes:
    * "Combo: Gain +1/+1." (minion) / "Combo: Gain +2 Attack." (weapon): bigger stats;
    * "Deal $2 damage. Combo: Deal $4 damage instead.": the base text with the other number
      (the "instead" text, numbers aside, must be part of the base text: "deal 2 instead");
    * "Combo: Deal 2 damage." (minion: a battlecry) / "Deal $1 damage. Combo: Draw a card."
      (spell): the base effect, then the extra one."""
    m = re.fullmatch(r"(.*?)\s*<b>Combo:</b>\s*(.*)", raw.replace("[x]", ""), re.S)
    if m is None:
        return None
    base_raw, extra_raw = m[1], m[2]
    extra = plain(extra_raw).lower()
    combo_card, combo_raw, combo_mech = card, None, mechanics
    if (gain := stat_gain(extra)) and card["type"] in ("MINION", "WEAPON"):
        if card["type"] == "WEAPON" and gain[1]:
            return None
        combo_card, combo_raw = variant(card, *gain), base_raw
    elif extra.endswith(" instead."):
        core = extra[:-len(" instead.")]
        nums, extra_nums = re.findall(r"\d+", base_raw), re.findall(r"\d+", core)
        if len(nums) != 1 or len(extra_nums) != 1 or ("$" in base_raw) != ("$" in extra_raw) or \
                re.sub(r"\d+", "N", core) not in re.sub(r"\d+", "N", plain(base_raw).lower()):
            return None
        combo_raw = re.sub(r"\d+", extra_nums[0], base_raw, count=1)
    elif card["type"] == "SPELL":
        if not base_raw:
            return None
        combo_raw = base_raw + " " + extra_raw
    else:
        # A minion's or weapon's extra effect is a battlecry, after its own battlecry if any.
        _, rest = leading_keywords(base_raw)
        rest = plain(rest).lower()
        if not rest:
            combo_raw, combo_mech = base_raw + " <b>Battlecry:</b> " + extra_raw, mechanics | {"BATTLECRY"}
        elif rest.startswith("battlecry: "):
            combo_raw = base_raw + " " + extra_raw
        else:
            return None
    base = translate_plain(card, base_raw, mechanics)
    combo = translate_plain(combo_card, combo_raw, combo_mech)
    if base is None or combo is None:
        return None
    return Translation(f".combo ({base.kind}) ({combo.kind})")


# Choose One options that leave out words the other option states.
CHOOSE_FIXES = {
    # Wrath: "Deal $3 damage to a minion; or $1 damage and draw a card."
    "1 damage and draw a card.": "Deal $1 damage to a minion. Draw a card.",
    # Starfall: "Deal $5 damage to a minion; or $2 damage to all enemy minions."
    "2 damage to all enemy minions.": "Deal $2 damage to all enemy minions.",
}
# A minion's option that turns it into another minion: "Transform into a 7/6 with Rush",
# "a 2/5 minion", "a 1/3 Turtle with Taunt".
TRANSFORM = re.compile(rf"(?:transform into )?a (\d+)/(\d+)(?: (?!with\b)[a-z]+)?(?: with ({_KW}))?\.")


def choose_minion(card: dict, keywords: list[str], option: str, mechanics: set) -> Translation | None:
    """One option of a Choose One minion: a transformation, bigger stats and keywords
    ("+5 Health and Taunt"), or a battlecry ("Draw 2 cards")."""
    text = plain(option).lower()
    bold = "".join(f"<b>{k}</b> " for k in keywords)
    if m := TRANSFORM.fullmatch(text):
        # The new minion has the stats and keywords the option states, and nothing else.
        if keywords or mechanics:
            return None
        kws = [m[3]] if m[3] else []
        v = dict(card, attack=int(m[1]), health=int(m[2]))
        return translate_plain(v, "".join(f"<b>{k}</b> " for k in kws), {KEYWORDS[k][0] for k in kws})
    parts = text[:-1].split(" and ") if text.endswith(".") else []
    atk = hp = 0
    kws = []
    for part in parts:
        if m := re.fullmatch(r"\+(\d+) (attack|health)", part):
            atk, hp = (atk + int(m[1]), hp) if m[2] == "attack" else (atk, hp + int(m[1]))
        elif part in KEYWORDS:
            kws.append(part)
        else:
            break
    else:
        if parts:
            return translate_plain(variant(card, atk, hp), bold + "".join(f"<b>{k}</b> " for k in kws),
                                   mechanics | {KEYWORDS[k][0] for k in kws})
    return translate_plain(card, bold + "<b>Battlecry:</b> " + option, mechanics | {"BATTLECRY"})


def translate_choose(card: dict, raw: str, mechanics: set) -> Translation | None:
    """"Choose One - A; or B.": the player picks A or B when playing the card."""
    keywords, rest = leading_keywords(raw)
    heads = [i for i, k in enumerate(keywords) if k in ("choose one", "choose one -")]
    if len(heads) != 1:
        return None
    # Bold keywords after the heading belong to the first option: "Choose One - <b>Charge</b>; or ..."
    keywords, rest = keywords[:heads[0]], "".join(f"<b>{k}</b> " for k in keywords[heads[0] + 1:]) + rest
    options = re.split(r";\s*or\s+", re.sub(r"^\s*-\s*", "", rest))
    if len(options) != 2:
        return None
    options = [options[0].strip() + ".", options[1].strip()]
    options = [CHOOSE_FIXES.get(plain(o).lower(), o) for o in options]
    if card["type"] == "SPELL" and not keywords:
        halves = [translate_plain(card, o, mechanics) for o in options]
    elif card["type"] == "MINION":
        halves = [choose_minion(card, keywords, o, mechanics) for o in options]
    else:
        return None
    if None in halves:
        return None
    return Translation(f".choose ({halves[0].kind}) ({halves[1].kind})")


# Secret conditions (from the secret's owner's point of view) -> Lean `SecretTrigger`.
SECRET_TRIGGERS = {
    "when your opponent casts a spell": "spellCast",
    "after your opponent casts a spell": "afterSpell",
    "after your opponent plays a minion": "minionPlayed",
    "when an enemy attacks": "attacked",
    "when your hero is attacked": "heroAttacked",
    "as soon as your hero is attacked": "heroAttacked",
    "when a minion attacks your hero": "minionAttacksHero",
    "when one of your minions is attacked": "minionAttacked",
    "when your hero takes fatal damage": "fatalDamage",
    "after your opponent plays three cards in a turn": "thirdCard",
}
# Conditions with a minion that "it" refers to: the minion played, the minion attacking.
IT_TRIGGERS = {"minionPlayed", "minionAttacksHero"}


def translate_secret(card: dict, raw: str, mechanics: set) -> Translation | None:
    """"Secret: <condition>, <action>." The action is one of the secret actions of the engine
    ("Counter it", "destroy it", "deal $4 damage to it", "summon a 2/1 Defender as the new
    target", "prevent it and become Immune this turn") or an untargeted effect, resolved for
    the secret's owner ("deal $2 damage to all enemies", "summon three 1/1 Snakes")."""
    if card["type"] != "SPELL" or mechanics or "spellDamage" in card:
        return None
    m = re.fullmatch(r"secret: (.*?), (.*)\.", plain(raw).lower())
    if m is None or m[1] not in SECRET_TRIGGERS:
        return None
    trigger, action = SECRET_TRIGGERS[m[1]], m[2]
    # Every damage number must be marked "$": the owner's spell damage applies to it.
    if any(not mark.startswith("$") for mark in damage_marks(raw)):
        return None
    if action == "counter it" and trigger == "spellCast":
        lean = ".counter"
    elif action == "prevent it and become immune this turn" and trigger == "fatalDamage":
        lean = ".preventFatal"
    elif action == "destroy it" and trigger in IT_TRIGGERS:
        lean = ".destroyIt"
    elif (d := re.fullmatch(r"deal (\d+) damage to it", action)) and trigger in IT_TRIGGERS:
        lean = f".damageIt {d[1]}"
    elif r := re.fullmatch(r"summon a (\d+)/(\d+) ([a-z' -]+?) as the new target", action):
        tok = find_token(r[3], 1, int(r[1]), int(r[2]), [], card["id"])
        if tok is None or trigger != "attacked":
            return None
        lean = f".redirect Tokens.{tok}"
    else:
        clauses = parse_effect(action + ".", card["id"])
        if clauses is None or any(c[0] == "target" for c in clauses):
            return None
        lean = f".effect ({lean_effect(clauses)})"
    name = lean_string(card["name"]["zhCN"])
    return Translation(f".secret {{ name := {name}, trigger := .{trigger}, action := {lean} }}")


# ---------------------------------------------------------------------------
# Hero powers and the weapons they equip
# ---------------------------------------------------------------------------

WEAPONS: dict[str, dict] = {}        # the snapshot's weapons equipped by hero powers, by id
WEAPON_IDENTS: dict[str, str] = {}   # weapon id -> Lean name in `RealCards.Weapons`


def load_weapons(weapons: list[dict]) -> None:
    WEAPONS.clear()
    WEAPON_IDENTS.clear()
    for w in weapons:
        WEAPONS[w["id"]] = w
        WEAPON_IDENTS[w["id"]] = camel(w["name"]["enUS"])


def hero_power_texts(hp: dict) -> tuple[str, str]:
    """The English and Chinese text of a hero power with the client's placeholders filled in:
    "{0}" (a token's stats), "$d2" / "$a1" (armor / attack numbers that upgrades scale).
    Some Chinese texts append a second variant after a "0"; only the first is kept."""
    en = fill_hero_power(hp["id"], hp.get("text", {}).get("enUS", ""))
    zh = fill_hero_power(hp["id"], hp.get("text", {}).get("zhCN", ""), english=False)
    en = re.sub(r"\$[ad](\d)", r"\1", en)
    zh = re.sub(r"\$[ad](\d)", r"\1", zh)
    zh = re.sub(r"0<b>英雄技能</b>.*", "", zh, flags=re.S)
    return en, zh


def translate_hero_power(hp: dict) -> str | None:
    """The fields of the Lean `HeroPower` (`cost := 2, effect := some (...)`), or None.

    Hero power texts are short imperatives; a few are rewritten into card grammar first:
    "+N Attack this turn." (the hero's), "+N Armor.", "Draw a card and take N damage."
    "Equip a 1/2 Dagger." equips the weapon `HERO_POWER_WEAPONS` names, if its stats agree."""
    if hp.get("mechanics") or "cost" not in hp:
        return None
    en, zh = hero_power_texts(hp)
    keywords, rest_raw = leading_keywords(en)
    text = plain(rest_raw).lower()
    if keywords != ["hero power"] or not text.endswith("."):
        return None
    if sorted(re.findall(r"\d+", text)) != sorted(re.findall(r"\d+", plain(zh, cjk=True))):
        return None
    sentences, equip = [], None
    for sentence in text[:-1].split(". "):
        if m := re.fullmatch(r"equip a (\d+)/(\d+) (?:dagger|weapon)", sentence):
            w = WEAPONS.get(HERO_POWER_WEAPONS.get(hp["id"], ""))
            if w is None or equip or w.get("text") or w.get("mechanics") or \
                    (w["attack"], durability(w)) != (int(m[1]), int(m[2])):
                return None
            equip = WEAPON_IDENTS[w["id"]]
            continue
        sentence = re.sub(r"^\+(\d+) attack this turn$", r"give your hero +\1 attack this turn", sentence)
        sentence = re.sub(r"^\+(\d+) armor$", r"gain \1 armor", sentence)
        sentence = re.sub(r"^draw a card and take (\d+) damage$", r"draw a card. deal \1 damage to your hero",
                          sentence)
        sentences.append(sentence)
    fields = [f"cost := {hp['cost']}"]
    if sentences:
        clauses = parse_effect(". ".join(sentences) + ".", hp["id"])
        if clauses is None:
            return None
        fields.append(f"effect := some ({lean_effect(clauses)})")
    if equip:
        fields.append(f"equip := some Weapons.{equip}")
    return ", ".join(fields)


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


def rank(c: dict) -> tuple:
    """Which printing of a card to prefer: the core / classic sets first, then the oldest."""
    s = c["set"]
    return (SET_PREFERENCE.index(s) if s in SET_PREFERENCE else len(SET_PREFERENCE), c["dbfId"])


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
    tr: Translation

    @property
    def kind(self) -> str:
        return self.tr.kind


def group_entries(cards: list[dict]) -> list[Entry]:
    by_name: dict[str, dict[tuple, list[dict]]] = defaultdict(dict)
    for c in cards:
        tr = translate(c)
        if tr is None:
            continue
        key = (c["cost"], tr.kind, tr.overload, tr.discover, c["name"]["zhCN"])
        by_name[camel(c["name"]["enUS"])].setdefault(key, []).append(c)

    entries = []
    for ident, variants in sorted(by_name.items()):
        groups = [sorted(g, key=rank) for g in variants.values()]
        groups.sort(key=lambda g: rank(g[0]))
        for i, g in enumerate(groups):
            name = ident if i == 0 else f"{ident}_{g[0]['set'].lower()}"
            entries.append(Entry(name, g, translate(g[0])))
    names = [e.ident for e in entries]
    dup = [n for n, k in Counter(names).items() if k > 1]
    if dup:
        sys.exit(f"duplicate Lean names: {dup}")
    return entries


def hero_power_entries(hero_powers: list[dict]) -> list[tuple[str, dict, str]]:
    """(Lean name, hero power, Lean fields) of the hero powers the engine can represent."""
    out = []
    for hp in sorted(hero_powers, key=lambda h: h["id"]):
        fields = translate_hero_power(hp)
        if fields is not None:
            out.append((camel(hp["name"]["enUS"]), hp, fields))
    dup = [n for n, k in Counter(n for n, _, _ in out).items() if k > 1]
    if dup:
        sys.exit(f"duplicate hero power names: {dup}")
    return out


def render_lean(entries: list[Entry], hero_powers: list[tuple[str, dict, str]], header: dict) -> str:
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
        "与真实游戏的差别都来自引擎本身（见 `Rules.lean`），例如同时死亡的亡语、同时触发的触发器",
        "按站位而不是按打出顺序结算，召唤的随从总是放在最右边。吸血、剧毒、潜行在引擎里只在战斗中",
        "起作用，所以战吼、亡语或触发器会造成伤害的吸血、剧毒、潜行随从没有收录。",
        "",
        "连击牌和抉择牌写成两半（`.combo 平时 连击` / `.choose 第一种 第二种`），每一半都按普通卡牌的模板",
        "翻译：随从的连击效果写成战吼，「连击：获得+1/+1」写成更高的身材；抉择「变形成为……」的随从",
        "保留原来的卡名。奥秘写成 `.secret`，它的 `name` 也是中文卡名（同名的奥秘不能同时生效）。",
        "",
        "过载写在 `overload` 里（「过载：（2）」必须是描述的最后一句）。发现写在 `discover` 里，",
        "必须是卡牌的最后一个效果：随从的战吼只能是发现本身，法术可以先有别的效果",
        "（「造成2点伤害。发现一张法术牌。」）；只有发现的法术，效果写成 `.draw 0`（什么也不做）。",
        "收录的发现只有这几种：从卡池（残局给出的 `Player.pool`）发现法术、随从、武器、",
        "某个费用的牌或嘲讽随从；从牌库发现（抽出选中的牌）；发现牌库中的牌的复制。",
        "",
        "召唤的衍生物在 `Tokens` 里：它的描述必须只有引擎支持的关键词，",
        "而且数据里同名同身材的衍生物必须只有这一种（见 `scripts/import_cards.py` 的 `find_token`）。",
        "描述里的名字和衍生物真名不一样的（豹子戏法「召唤一只4/2的猎豹」召唤的是「绅士豹」）没有收录。",
        "",
        "`HeroPowers` 是各职业的基本英雄技能（和它们的升级版）中引擎能表示的那些；",
        "英雄技能装备的武器在 `Weapons` 里。英雄技能的伤害不受法术伤害影响。",
        "-/",
        "",
        "namespace Hearthstone.RealCards",
        "",
        "open Hearthstone",
        "",
    ]
    used = sorted({m for k in [e.kind for e in entries] + [f for _, _, f in hero_powers]
                   for m in re.findall(r"Tokens\.([A-Za-z0-9_]+)", k)})
    by_ident = {v: k for k, v in TOKEN_IDENTS.items()}
    out += ["/-! ## 衍生物 -/", "", "namespace Tokens", ""]
    for ident in used:
        key = by_ident[ident]
        t = TOKEN_CARDS[key]
        kws = "".join(f", {TOKEN_KEYWORDS[k]} := true" for k in key[3])
        text = doc_text(t.get("text", {}).get("zhCN", ""), cjk=True)
        out.append(f"/-- {t['name']['zhCN']} · {t['name']['enUS']}（{t['attack']}/{t['health']}"
                   + (f"，{text}" if text else "") + f"）。衍生物 id：`{t['id']}`（{t['set']}） -/")
        out.append(f"def {ident} : Token :=")
        tribes = f", tribes := {lean_tribes(t)}" if t.get("races") else ""
        out.append(f"  {{ name := {lean_string(t['name']['zhCN'])}, atk := {t['attack']}, hp := {t['health']}{kws}{tribes} }}")
        out.append("")
    out += ["end Tokens", ""]
    weapons = sorted({re.search(r"Weapons\.([A-Za-z0-9_]+)", f)[1] for _, _, f in hero_powers if "Weapons." in f})
    by_weapon = {v: k for k, v in WEAPON_IDENTS.items()}
    out += ["/-! ## 英雄技能装备的武器 -/", "", "namespace Weapons", ""]
    for ident in weapons:
        w = WEAPONS[by_weapon[ident]]
        out.append(f"/-- {w['name']['zhCN']} · {w['name']['enUS']}（{w['attack']}/{durability(w)}）。"
                   f"武器 id：`{w['id']}`（{w['set']}） -/")
        out.append(f"def {ident} : Weapon :=")
        out.append(f"  {{ name := {lean_string(w['name']['zhCN'])}, atk := {w['attack']}, "
                   f"durability := {durability(w)} }}")
        out.append("")
    out += ["end Weapons", "", "/-! ## 英雄技能 -/", "", "namespace HeroPowers", ""]
    for ident, hp, fields in hero_powers:
        en, zh = (leading_keywords(t)[1] for t in hero_power_texts(hp))
        cls = CLASS_ZH.get(hp.get("cardClass", "NEUTRAL"), hp.get("cardClass"))
        out.append(f"/-- {hp['name']['zhCN']} · {hp['name']['enUS']}（{cls}，{hp['cost']} 费英雄技能）")
        out.append("")
        out.append(f"{doc_text(zh, cjk=True)} / {doc_text(en)}")
        out.append("")
        out.append(f"英雄技能 id：`{hp['id']}`（{hp['set']}） -/")
        out.append(f"def {ident} : HeroPower :=")
        out.append(f"  {{ name := {lean_string(hp['name']['zhCN'])}, {fields} }}")
        out.append("")
    out += ["end HeroPowers", "", "/-! ## 卡牌 -/", ""]
    for e in entries:
        c = e.cards[0]
        cls = "、".join(CLASS_ZH.get(k, k) for k in (c.get("classes") or [c.get("cardClass", "NEUTRAL")]))
        stats = (f"{c['attack']}/{c['health']}" if c["type"] == "MINION" else
                 f"{c['attack']}/{durability(c)}" if c["type"] == "WEAPON" else "")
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
        extra = (f",\n    overload := {e.tr.overload}" if e.tr.overload else "") + \
            (f",\n    discover := some {e.tr.discover}" if e.tr.discover else "")
        out.append(f"    kind := {e.kind}{extra} }}")
        out.append("")
    out.append("/-- 收录的所有卡牌（每个定义一项） -/")
    out.append("def all : List Card :=")
    out.append("  [" + ",\n   ".join(e.ident for e in entries) + "]")
    out.append("")
    out.append("/-- 收录的所有英雄技能 -/")
    out.append("def heroPowers : List HeroPower :=")
    out.append("  [" + ",\n   ".join(f"HeroPowers.{n}" for n, _, _ in hero_powers) + "]")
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


def missing_keyword(card: dict, imported: set[str]) -> str | None:
    """For a minion that is not imported only because of one unsupported leading keyword
    (its other keywords and its battlecry / deathrattle are supported): that keyword."""
    if card["type"] != "MINION" or card["id"] in imported:
        return None
    keywords, rest_raw = leading_keywords(card.get("text", {}).get("enUS", ""))
    others = {k for k in keywords if k not in KEYWORDS and not SPELL_DAMAGE.fullmatch(k)}
    if len(others) != 1 or minion_effect(plain(rest_raw).lower(), card["id"]) is None:
        return None
    return others.pop()


def render_coverage(cards: list[dict], entries: list[Entry], hero_powers: list[dict],
                    imported_powers: list[tuple[str, dict, str]], header: dict) -> str:
    by_type = Counter(c["type"] for c in cards)
    imported = [p for e in entries for p in e.cards]
    imp_ids = {p["id"] for p in imported}
    imp_type = Counter(("随机法术" if e.kind.startswith(".randomSpell") else TYPE_ZH[p["type"]])
                       for e in entries for p in e.cards)
    rest = [c for c in cards if c["id"] not in imp_ids and c["type"] in ("MINION", "SPELL", "WEAPON")]
    mech = Counter(m for c in rest for m in set(c.get("mechanics", [])) - ALLOWED_MECHANICS)
    no_mech = sum(1 for c in rest if not (set(c.get("mechanics", [])) - ALLOWED_MECHANICS))
    one_kw = Counter(k for c in cards if (k := missing_keyword(c, imp_ids)))
    templates = Counter(template(c["text"]["enUS"]) for c in rest if c.get("text"))

    L = [
        "# 真实卡牌覆盖率",
        "",
        "**由 `scripts/import_cards.py generate` 生成，请不要手动修改。**",
        "",
        f"数据：HearthstoneJSON，游戏版本 {header['build']}，共 {header['count']} 张可收藏卡牌。",
        f"另外保存了 {header['token_count']} 个衍生物（可收藏卡牌和英雄技能按身材和名字提到的不可收藏随从，"
        f"比如「召唤一个 2/2 的侍从」），收录的卡牌和英雄技能用到其中 "
        f"{len({m for k in [e.kind for e in entries] + [f for _, _, f in imported_powers] for m in re.findall(r'Tokens[.]([A-Za-z0-9_]+)', k)})} 个。",
        "",
        "## 总览",
        "",
        "| 类型 | 卡牌数 | 已收录 |",
        "|---|---|---|",
    ]
    for t, n in by_type.most_common():
        got = sum(1 for p in imported if p["type"] == t)
        L.append(f"| {TYPE_ZH.get(t, t)} | {n} | {got} |")
    special = Counter(label for e in entries for p in e.cards
                      for prefix, label in ((".combo", "连击"), (".choose", "抉择"), (".secret", "奥秘"))
                      if e.kind.startswith(prefix))
    special["光环随从"] = sum(len(e.cards) for e in entries if "aura := some" in e.kind)
    special["过载"] = sum(len(e.cards) for e in entries if e.tr.overload)
    special["发现"] = sum(len(e.cards) for e in entries if e.tr.discover)
    special["沉默"] = sum(len(e.cards) for e in entries if ".silence" in e.kind)
    L += [
        "",
        f"已收录 {len(imported)} 张（{len(entries)} 个定义；同一张卡的不同版本合并成一个定义）："
        + "，".join(f"{k} {v} 张" for k, v in imp_type.most_common()) + "。"
        + "其中" + "，".join(f"{k} {special[k]} 张" for k in ("连击", "抉择", "奥秘", "光环随从", "过载", "发现", "沉默"))
        + "。",
        "",
        "## 下一步加什么机制",
        "",
        "### 只差一个关键词的随从",
        "",
        "这些随从的描述只有关键词（可能再加一个已支持的战吼或亡语），而且恰好有一个关键词引擎还不支持。",
        "实现这个关键词，最多能多收录这么多张（卡牌还要通过其余检查，比如机制标签与描述一致）：",
        "",
        "| 关键词 | 卡牌数 |",
        "|---|---|",
    ]
    for k, n in one_kw.most_common():
        L.append(f"| {k.title()} | {n} |")
    L += [
        "",
        "### 未收录的随从、法术和武器带有的机制",
        "",
        f"未收录的随从、法术和武器共 {len(rest)} 张。下表按卡牌数排序（一张卡可以带多个机制）。"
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
    power_names = {hp["id"]: n for n, hp, _ in imported_powers}
    L += [
        "",
        "## 英雄技能",
        "",
        f"快照里保存了各职业的基本英雄技能和它们的升级版，共 {len(hero_powers)} 个，"
        f"收录了 {len(imported_powers)} 个。",
        "",
        "| 英雄技能 | 中文名 | 英文名 | 费用 | 描述 | id |",
        "|---|---|---|---|---|---|",
    ]
    for hp in sorted(hero_powers, key=lambda h: h["id"]):
        zh = leading_keywords(hero_power_texts(hp)[1])[1]
        got = f"`HeroPowers.{power_names[hp['id']]}`" if hp["id"] in power_names else "未收录"
        L.append(f"| {got} | {hp['name']['zhCN']} | {hp['name']['enUS']} | {hp.get('cost', '')} "
                 f"| {plain(zh, cjk=True)} | {hp['id']} |")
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
        stats = (f"{c['attack']}/{c['health']}" if c["type"] == "MINION" else
                 f"武器 {c['attack']}/{durability(c)}" if c["type"] == "WEAPON" else "法术")
        ids = " ".join(f"[{p['id']}]({IMAGE_URL.format(id=p['id'])})" for p in e.cards)
        L.append(f"| `{e.ident}` | {c['name']['zhCN']} | {c['name']['enUS']} | {c['cost']} | {stats} "
                 f"| {plain(c.get('text', {}).get('zhCN', ''), cjk=True)} | {ids} |")
    L.append("")
    return "\n".join(L)


def cmd_generate(args) -> None:
    snap = json.loads(SNAPSHOT.read_text("utf-8"))
    header = {k: v for k, v in snap.items() if k not in ("cards", "tokens")}
    cards = snap["cards"]
    header = {k: v for k, v in header.items() if k not in ("hero_powers", "weapons")}
    load_tokens(snap["tokens"])
    load_weapons(snap.get("weapons", []))
    entries = group_entries(cards)
    powers = hero_power_entries(snap.get("hero_powers", []))
    LEAN_OUT.write_text(render_lean(entries, powers, header), "utf-8")
    COVERAGE_OUT.write_text(render_coverage(cards, entries, snap.get("hero_powers", []), powers, header), "utf-8")
    n = sum(len(e.cards) for e in entries)
    print(f"wrote {LEAN_OUT.relative_to(ROOT)}: {len(entries)} definitions, {n} printings, "
          f"{len(powers)} hero powers")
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

"""Differential test of the Lean model against ygopro-core (see README.md in this directory).

Every case (a position from a puzzle theorem, with the theorem's line if it has one) is set up in both engines.
The Lean side's actions (the line, or random legal actions) are translated into answers to ygopro's questions,
and at every step the two sides are compared:

* the options: what the acting player may do, as (kind, card name) pairs;
* the field, whenever both sides are at rest (nothing on the chain, no window, the turn player free to act):
  life points, hand, deck, graveyard, banished cards, Extra Deck, monsters (position, ATK, DEF), spells and traps.

Usage:
  python3 scripts/difftest/compare.py                     # the lines of all cases
  python3 scripts/difftest/compare.py --random 20         # and 20 random playouts from every case
  python3 scripts/difftest/compare.py --case puzzle12 -v  # one case, printing every step
  python3 scripts/difftest/compare.py --case puzzle12_empty_deck -v --play "YuGiOh.Action.activate 1 none []" ...
                                                          # replay a playout (actions as the findings print them)
"""

from __future__ import annotations

import argparse
import json
import random
import re
import sys
from collections import Counter
from dataclasses import dataclass, field

import ocg
from lean_side import LeanError, LeanSide, card_codes
from ocg import (LOCATION_DECK as DECK, LOCATION_EXTRA as EXTRA, LOCATION_GRAVE as GRAVE,
                 LOCATION_HAND as HAND, LOCATION_MZONE as MZONE, LOCATION_OVERLAY as OVERLAY,
                 LOCATION_REMOVED as REMOVED, LOCATION_SZONE as SZONE)

SIDE = {"mine": 0, "opp": 1}
SIDE_NAME = {0: "mine", 1: "opp"}
POS_OF = {"attack": ocg.POS_FACEUP_ATTACK, "defense": ocg.POS_FACEUP_DEFENSE,
          "faceDown": ocg.POS_FACEDOWN_DEFENSE}
POS_NAME = {ocg.POS_FACEUP_ATTACK: "attack", ocg.POS_FACEUP_DEFENSE: "defense",
            ocg.POS_FACEDOWN_DEFENSE: "faceDown", ocg.POS_FACEDOWN_ATTACK: "faceDownAttack"}
LOC_NAME = {DECK: "deck", HAND: "hand", MZONE: "mzone", SZONE: "szone", GRAVE: "grave", REMOVED: "banished",
            EXTRA: "extra", OVERLAY: "overlay"}
TYPE_EQUIP = 0x40000
TYPE_PENDULUM = 0x1000000
TYPE_RITUAL = 0x80
TYPE_SPSUMMON = 0x2000000     # "Cannot be Normal Summoned/Set" (Inferno, Chaos Sorcerer)
TYPE_EXTRA = ocg.TYPE_FUSION | ocg.TYPE_SYNCHRO | ocg.TYPE_XYZ | ocg.TYPE_LINK
HINT_SELECTMSG = 3
SELECTIONS = ("SELECT_CARD", "SELECT_TRIBUTE", "SELECT_UNSELECT_CARD", "SELECT_SUM")
# ygopro's timing hints (TIMING_* in the scripts' constant.lua) that go with the Lean side's response windows
WINDOW_TIMINGS = {"battleStart": 0x8, "attackDeclared": 0x1000, "replayed": 0x1000, "damageStep": 0x2000,
                  "damageCalc": 0x4000, "summoned": 0x40 | 0x80 | 0x100, "flipSummoned": 0x100, "special": 0x80}
# the order of the timings from the end of Main Phase 1 through one attack: the end of the Main Phase (the
# opponent's chance when the turn player moves on), the start of the Battle Phase, the attack declaration, the
# battle step, the damage step, damage calculation, after it
BATTLE_ORDER = {0x4: 0, 0x8: 0.5, 0x1000: 1, 0x1000000: 2, 0x2000: 4, 0x4000: 5, 0x8000000: 6}
WINDOW_ORDER = {"battleStart": 0.5, "attackDeclared": 1, "replayed": 1, "damageStep": 4, "damageCalc": 5}
TIMING_CHAIN_END = 0x8000
TIMING_BATTLE_STEP_END = 0x1000000
TIMING_MAIN_END = 0x4
ACTIVATIONS = ("activate", "activateSet", "quick", "ignite", "trigger", "scale", "activateGrave", "activateField",
               "rise")


class Desync(Exception):
    """The two sides can no longer be run in step: the case stops here."""


class Unsupported(Exception):
    """The position cannot be set up in ygopro."""


@dataclass
class Finding:
    kind: str
    detail: str
    case: str = ""
    step: int = 0
    trail: list[str] = field(default_factory=list)


class Context:
    """What all runs share: the engine, the Lean program, the card names."""

    def __init__(self) -> None:
        self.engine = ocg.Engine()
        self.lean = LeanSide()
        self.codes = card_codes(set(self.engine.names))
        self.names = {code: name for name, code in self.codes.items()}
        # Tokens are not cards of RealCards.lean: their names (`TokenSpec.name`) are those of the card database,
        # also for the passcodes that are aliases (Scapegoat's four Sheep Tokens have four). A position that starts
        # with a Token on the field (`TokenSpec.monster`) places the first passcode of that name
        self.token_codes: dict[str, int] = {}
        for (code,) in self.engine.db.execute("select id from datas where type & ? order by id", (ocg.TYPE_TOKEN,)):
            self.names.setdefault(code, self.engine.names.get(code, "?"))
            self.token_codes.setdefault(self.engine.names.get(code, "?"), code)

    def name(self, code: int) -> str:
        return self.names.get(code) or f"{self.engine.names.get(code, '?')}#{code}"

    def code(self, name: str) -> int:
        if name in self.codes:
            return self.codes[name]
        if name in self.token_codes:
            return self.token_codes[name]
        raise Unsupported(f"no passcode for {name}")

    def effect_descs(self, code: int, etype: str) -> list[int]:
        """The descriptions (`aux.Stringid(code, k)`) of the effects of type `etype` (`EFFECT_TYPE_IGNITION`,
        `EFFECT_TYPE_QUICK_O`) that the card's script registers: they tell the activations of a monster with an
        Ignition Effect and a Quick Effect (Witchcrafter Edel) apart."""
        path = self.engine.scripts_dir / f"c{code}.lua"
        text = path.read_text(encoding="utf-8", errors="replace") if path.exists() else ""
        out = []
        for part in text.split("Effect.CreateEffect(")[1:]:
            d = re.search(r"SetDescription\(aux\.Stringid\((\d+),\s*(\d+)\)\)", part)
            t = re.search(r"SetType\(([^)]*)\)", part)
            if d and t and etype in t[1]:
                out.append(int(d[1]) * 16 + int(d[2]))
        return out


# ---------------------------------------------------------------------------------------------------------------
# Setting up the position

# `Birth`: the location a monster was Special Summoned from
BORN_AT = {"hand": "LOCATION_HAND", "deck": "LOCATION_DECK", "grave": "LOCATION_GRAVE", "extra": "LOCATION_EXTRA",
           "banished": "LOCATION_REMOVED", "other": "0"}
SUMMON_WAYS = ((ocg.TYPE_FUSION, "FUSION"), (ocg.TYPE_SYNCHRO, "SYNCHRO"), (ocg.TYPE_XYZ, "XYZ"),
               (ocg.TYPE_LINK, "LINK"))


def emz_seq(player: int, right: bool) -> int:
    """`Zone.emz right` is seen from the turn player (player 0). Player 0's left Extra Monster Zone is its sequence
    5; the same zone is player 1's sequence 6."""
    left = 5 if player == 0 else 6
    return 11 - left if right else left


def position_script(ctx: Context, s: dict) -> tuple[str, int, dict[int, tuple[int, int, int]]]:
    """The Lua script that sets up the Lean state `s`, the duel options, and where every field card went (Lean id ->
    (player, location, sequence))."""
    if s["phase"] != "main1" or s["window"] is not None or s["chain"] or s["pending"]:
        raise Unsupported("the case does not start in an open Main Phase 1")
    if s.get("fakeCards"):
        raise Unsupported(f"hypothetical cards: {', '.join(sorted(set(s['fakeCards'])))}")
    flags = ocg.DUEL_PSEUDO_SHUFFLE | (0 if s["firstTurn"] else ocg.DUEL_ATTACK_FIRST_TURN)
    out = [f"Debug.ReloadFieldBegin({flags})"]
    layout: dict[int, tuple[int, int, int]] = {}
    attach = []
    # the position is an open Main Phase 1: without the Standby Phase, "during the Standby Phase" effects of the
    # cards on the field (Fortune Lady Earth's Level, for example) do not activate before it
    late = ["do local e = Effect.GlobalEffect() e:SetType(EFFECT_TYPE_FIELD) e:SetCode(EFFECT_SKIP_SP) "
            "e:SetProperty(EFFECT_FLAG_PLAYER_TARGET) e:SetTargetRange(1, 0) "
            "e:SetReset(RESET_PHASE+PHASE_END) Duel.RegisterEffect(e, 0) end"]

    def add(code: int, owner: int, player: int, loc: str, seq: int, pos: str, var: str | None = None,
            proper: bool = False) -> None:
        # the last argument sets STATUS_PROC_COMPLETE ("properly summoned"). A Ritual Monster, an Extra Deck monster
        # or a monster that cannot be Normal Summoned (TYPE_SPSUMMON: Inferno, `MonsterSpec.nomi`) has it only if the
        # Lean card does (`Card.proper`: it was on the field and went to the GY or was banished, and not after its
        # Summon was negated); every other card keeps the setting the comparison has always used
        proc = proper if ctx.engine.card_type(code) & (TYPE_RITUAL | TYPE_EXTRA | TYPE_SPSUMMON) else True
        call = f"Debug.AddCard({code}, {owner}, {player}, {loc}, {seq}, {pos}, {'true' if proc else 'false'})"
        out.append(f"local {var} = {call}" if var else call)

    for side, p in SIDE.items():
        pl = s[side]
        if pl.get("summonedUp") or (pl["normalSummoned"] and side != "mine"):
            raise Unsupported("a player has already Normal Summoned face-up (or Flip Summoned)")
        if pl["normalSummoned"]:
            # the turn player has already Normal Summoned or Set this turn. ygopro clears the count when the turn
            # starts, so effects until the End Phase that forbid the Normal Summon and the Set stand in for it
            # (they do not count as a summon for the cards that ask whether one happened: `summonedUp` is false)
            for code in ("EFFECT_CANNOT_SUMMON", "EFFECT_CANNOT_MSET"):
                late.append(f"do local e = Effect.GlobalEffect() e:SetType(EFFECT_TYPE_FIELD) e:SetCode({code}) "
                            f"e:SetProperty(EFFECT_FLAG_PLAYER_TARGET) e:SetTargetRange(1, 0) "
                            f"e:SetReset(RESET_PHASE+PHASE_END) Duel.RegisterEffect(e, {p}) end")
        if pl.get("specialSummoned") or pl.get("oaths") or pl.get("pendSummoned") or pl.get("refilled"):
            raise Unsupported("a player has already Special Summoned (or Pendulum Summoned, or activated Pot of "
                              "Riches) or is under an activation-turn restriction")
        if not all(pl.get("graveOld", [])):
            # a card with a GY effect that was sent to the GY this turn (`Card.old` is false): ygopro gives every
            # card the duel starts with turn id 0, so `aux.exccon` would let its GY effect be activated
            raise Unsupported("a card with a GY effect was sent to the GY this turn")
        out.append(f"Debug.SetPlayerInfo({p}, {pl['lp']}, 0, 0)")
        for n in pl["hand"]:
            add(ctx.code(n), p, p, "LOCATION_HAND", 0, "POS_FACEDOWN")
        for n in reversed(pl["deck"]):      # the Lean deck lists the top first; ygopro adds each card on top
            add(ctx.code(n), p, p, "LOCATION_DECK", 0, "POS_FACEDOWN")
        for n in pl["extra"]:
            add(ctx.code(n), p, p, "LOCATION_EXTRA", 0, "POS_FACEDOWN")
        for n in pl.get("extraUp", []):     # face-up Pendulum Monsters in the Extra Deck
            add(ctx.code(n), p, p, "LOCATION_EXTRA", 0, "POS_FACEUP")
        for n, ok in zip(pl["grave"], pl["graveProper"]):
            add(ctx.code(n), p, p, "LOCATION_GRAVE", 0, "POS_FACEUP", proper=ok)
        for n, ok in zip(pl["banished"], pl["banishedProper"]):
            add(ctx.code(n), p, p, "LOCATION_REMOVED", 0, "POS_FACEUP", proper=ok)
        taken = {m["zone"]["col"] for m in pl["monsters"] if isinstance(m["zone"], dict) and "col" in m["zone"]}
        for m in pl["monsters"]:
            if m["attacks"]:
                raise Unsupported("a monster has already attacked")
            z = m["zone"]
            if z == "main":
                seq = min(c for c in range(5) if c not in taken)
                taken.add(seq)
            elif "col" in z:
                seq = z["col"]
            else:
                seq = emz_seq(p, z["emz"])
            if any(m[k] for k in ("onceUsed", "quickUsed", "atkBonus", "atkLoss", "defBonus", "defLoss", "proofUsed")):
                raise Unsupported("a monster has a turn effect (used once, ATK/DEF change, battle protection used)")
            owner = 1 - p if m["foreign"] else p
            add(ctx.code(m["name"]), owner, p, "LOCATION_MZONE", seq, str(POS_OF[m["pos"]]), f"c{m['id']}",
                proper=True)
            if m.get("sp") is not None:
                # a Special Summoned monster (`Monster.sp`): `card::summon_info`, the summon type and where it was
                # summoned from (none for a Token and for a monster that was turned face-down)
                born = "0" if m["pos"] == "faceDown" else BORN_AT[m["sp"]]
                how = "SPECIAL"
                if m["sp"] == "extra" and m["pos"] != "faceDown":
                    # from the Extra Deck: the way its card says ("If this Fusion Summoned card ...")
                    kind = ctx.engine.card_type(ctx.code(m["name"]))
                    how = next((h for t, h in SUMMON_WAYS if kind & t), how)
                out.append(f"Debug.PreSummon(c{m['id']}, SUMMON_TYPE_{how}, {born})")
            else:
                # Normal Summoned or Set (`Came.normal`: "Equip only to a Normal Summoned/Set monster")
                out.append(f"Debug.PreSummon(c{m['id']}, SUMMON_TYPE_NORMAL)")
            if m["foreign"]:
                # ygopro gives a monster back to its owner unless an effect says otherwise: the one that
                # `Duel.GetControl` registers (`field::set_control`)
                out.append(f"do local e = Effect.CreateEffect(c{m['id']}) e:SetType(EFFECT_TYPE_SINGLE) "
                           f"e:SetCode(EFFECT_SET_CONTROL) e:SetProperty(EFFECT_FLAG_CANNOT_DISABLE) e:SetValue({p}) "
                           f"e:SetReset(RESET_EVENT+0xc6c0000) c{m['id']}:RegisterEffect(e) end")
            if m["summoned"] or m["posChanged"]:
                # summoned (or changed) this turn: no manual change of position. The status that says so is
                # cleared when the turn starts, so an effect until the End Phase stands in for it
                for code in ("EFFECT_CANNOT_CHANGE_POSITION", "EFFECT_CANNOT_FLIP_SUMMON"):
                    out.append(f"do local e = Effect.CreateEffect(c{m['id']}) e:SetType(EFFECT_TYPE_SINGLE) "
                               f"e:SetCode({code}) e:SetReset(RESET_EVENT+RESETS_STANDARD+RESET_PHASE+PHASE_END) "
                               f"c{m['id']}:RegisterEffect(e) end")
            for mat in m["mats"]:
                add(ctx.code(mat), p, p, "LOCATION_MZONE", seq, "POS_FACEUP")
            layout[m["id"]] = (p, MZONE, seq)
        # the Pendulum Zones: the face-up Pendulum Monster Cards among the spells and traps (`Player.pzone`), in
        # the leftmost and the rightmost Spell & Trap Zone (sequences 0 and 4 under the current Master Rule)
        pz = [c["id"] for c in pl["spellTraps"]
              if c["faceUp"] and ctx.engine.card_type(ctx.code(c["name"])) & TYPE_PENDULUM]
        if len(pz) > 2:
            raise Unsupported("more than two cards in the Pendulum Zones")
        # the other spells and traps go in the middle three zones first, so the Pendulum Zones stay free for a
        # Pendulum Monster Card activated from the hand (the model does not tell the zones apart)
        free = iter([b for b in (1, 2, 3, 0, 4) if b not in (0, 4)[:len(pz)]])
        for c in pl["spellTraps"]:
            code = ctx.code(c["name"])
            if c["id"] in pz:
                k = pz.index(c["id"])
                add(code, p, p, "LOCATION_PZONE", k, "POS_FACEUP", f"c{c['id']}")
                layout[c["id"]] = (p, SZONE, 4 * k)
                continue
            seq = 5 if ctx.engine.card_type(code) & ocg.TYPE_FIELD else next(free)
            add(code, p, p, "LOCATION_SZONE", seq, "POS_FACEUP" if c["faceUp"] else "POS_FACEDOWN", f"c{c['id']}")
            layout[c["id"]] = (p, SZONE, seq)
            if c["attached"] is not None:
                attach.append((c["id"], code, c["attached"]))
    for cid, code, target in attach:
        how = "PreEquip" if ctx.engine.card_type(code) & TYPE_EQUIP else "PreSetTarget"
        out.append(f"Debug.{how}(c{cid}, c{target})")
        if how == "PreEquip":
            # an equip spell that sets its equip limit only when it resolves (Premature Burial, Re-Fusion) would
            # be destroyed by rule at once without one: give it the same limit, its own monster
            out.append(f"if not c{cid}:IsHasEffect(EFFECT_EQUIP_LIMIT) then local e = Effect.CreateEffect(c{cid}) "
                       "e:SetType(EFFECT_TYPE_SINGLE) e:SetCode(EFFECT_EQUIP_LIMIT) "
                       "e:SetProperty(EFFECT_FLAG_CANNOT_DISABLE) e:SetReset(RESET_EVENT+RESETS_STANDARD) "
                       f"e:SetLabelObject(c{target}) e:SetValue(function(e, c) return e:GetLabelObject() == c end) "
                       f"c{cid}:RegisterEffect(e) end")
    out.append("Debug.ReloadFieldEnd()")
    out += late
    return "\n".join(out) + "\n", flags, layout


# ---------------------------------------------------------------------------------------------------------------
# Reading both sides

def is_open(s: dict) -> bool:
    """Nothing is going on: the turn player may act freely."""
    return s["window"] is None and not s["chain"] and not s["pending"] and not s["resolving"]


def lean_view(s: dict) -> dict:
    """The comparable part of a Lean state."""
    out = {}
    for side in ("mine", "opp"):
        pl = s[side]
        out[side] = dict(
            lp=pl["lp"], hand=sorted(pl["hand"]), deck=list(pl["deck"]), grave=sorted(pl["grave"]),
            banished=sorted(pl["banished"]), extra=sorted(pl["extra"]), extraUp=sorted(pl.get("extraUp", [])),
            # the same order as `ygo_view` (`repr`: face-down monsters have `None` for ATK and DEF)
            monsters=sorted((monster_key(m["name"], m["pos"], m["level"], m["atk"], m["def"], m["mats"])
                             for m in pl["monsters"]), key=repr),
            spellTraps=sorted((c["name"], c["faceUp"]) for c in pl["spellTraps"]))
    return out


def monster_key(name: str, pos: str, level: int, atk: int, dfn: int, mats: list[str]) -> tuple:
    # a face-down monster's Level, ATK and DEF are not compared; Xyz Materials are, by name, in any order
    held = tuple(sorted(mats))
    return (name, pos, level, atk, dfn, held) if pos != "faceDown" else (name, pos, None, None, None, held)


def ygo_view(ctx: Context, duel: ocg.Duel) -> dict:
    lps = duel.lp()
    out = {}
    for side, p in SIDE.items():
        def names(loc: int) -> list[str]:
            return [ctx.name(c.code) for c in duel.query(p, loc)]
        mons = []
        for c in duel.query(p, MZONE):
            atk = c.atk if c.atk is not None else 0
            dfn = c.defense if c.defense is not None else 0
            mons.append(monster_key(ctx.name(c.code), POS_NAME.get(c.pos, str(c.pos)), c.level or 0, max(atk, 0),
                                    max(dfn, 0), [ctx.name(x) for x in c.overlay]))
        sts = [(ctx.name(c.code), bool(c.pos & ocg.POS_FACEUP)) for c in duel.query(p, SZONE)]
        ex = duel.query(p, EXTRA)
        out[side] = dict(lp=max(lps[p], 0), hand=sorted(names(HAND)), deck=list(reversed(names(DECK))),
                         grave=sorted(names(GRAVE)), banished=sorted(names(REMOVED)),
                         extra=sorted(ctx.name(c.code) for c in ex if not c.pos & ocg.POS_FACEUP),
                         extraUp=sorted(ctx.name(c.code) for c in ex if c.pos & ocg.POS_FACEUP),
                         monsters=sorted(mons, key=repr), spellTraps=sorted(sts))
    return out


def lean_option_keys(s: dict) -> set[tuple]:
    """The Lean side's options, as (kind, card name, where) keys. Passing is left out."""
    me = s[s["actor"]]
    keys = set()
    for a in s["legal"]:
        k = a["kind"]
        if k == "summon":
            keys.add(("summon", me["hand"][a["idx"]]))
        elif k == "set":
            keys.add(("set", me["hand"][a["idx"]]))
        elif k in ("activate", "scale"):     # scale: a Pendulum Monster Card activated to the Pendulum Zone
            keys.add(("activate", me["hand"][a["idx"]], "hand"))
        elif k in ("activateSet", "activateField"):     # activateField: an effect of a face-up Spell or Trap
            keys.add(("activate", me["spellTraps"][a["idx"]]["name"], "szone"))
        elif k in ("ignite", "quick"):
            keys.add(("activate", me["monsters"][a["idx"]]["name"], "mzone"))
        elif k == "activateGrave":      # an effect activated in the GY (`Action.activateGrave`)
            keys.add(("activate", me["grave"][a["idx"]], "grave"))
        elif k == "rise":       # an effect in the hand or the GY that Special Summons the card (`Action.rise`)
            keys.add(("activate", me["grave" if a["grave"] else "hand"][a["idx"]], "grave" if a["grave"] else "hand"))
        elif k == "changePosition":
            keys.add(("repos", me["monsters"][a["idx"]]["name"]))
        elif k == "again":      # the Gemini Summon (`Action.again`)
            keys.add(("again", me["monsters"][a["idx"]]["name"]))
        elif k == "attack":
            keys.add(("attack", me["monsters"][a["idx"]]["name"]))
        elif k == "extraSummon":
            keys.add(("extraSummon", me["extra"][a["idx"]]))
        elif k == "proc":       # a Special Summon by the card's own procedure (Cyber Dragon)
            # from the Extra Deck: Contact Fusion (Elemental HERO Grand Neos)
            keys.add(("extraSummon", me["extra"][a["idx"]]) if a["src"] == "extra" else
                     ("spsummon", me[a["src"]][a["idx"]], a["src"]))
        elif k == "pendulum":
            keys.add(("pendulum",))
        elif k == "trigger":
            keys.add(("trigger", s["pending"][a["idx"]]["name"]))
        elif k in ("toBattle", "toMain2"):
            keys.add((k,))
        elif k == "choose":
            keys.add(("choose",))
    return keys


def ygo_option_keys(ctx: Context, q: dict, triggers: bool = False) -> tuple[set[tuple], set[tuple]]:
    """ygopro's options at question `q`, as keys like `lean_option_keys`, and the options the model has no
    counterpart for (setting a spell or trap, ending the turn), which are not compared."""
    keys: set[tuple] = set()
    other: set[tuple] = set()
    n = q["name"]
    if n == "SELECT_IDLECMD":
        # a Gemini Monster on the field can be Normal Summoned again
        keys |= {("again" if e["loc"] == MZONE else "summon", ctx.name(e["code"])) for e in q["summon"]}
        keys |= {("set", ctx.name(e["code"])) for e in q["mset"]}
        keys |= {("repos", ctx.name(e["code"])) for e in q["repos"]}
        keys |= {("activate", ctx.name(e["code"]), LOC_NAME.get(e["loc"], str(e["loc"]))) for e in q["activate"]}
        for e in q["spsummon"]:
            if e["loc"] == EXTRA:
                keys.add(("extraSummon", ctx.name(e["code"])))
            elif e["loc"] == SZONE:     # the Pendulum Summon (a procedure of the card in the left Pendulum Zone)
                keys.add(("pendulum",))
            else:
                keys.add(("spsummon", ctx.name(e["code"]), LOC_NAME.get(e["loc"], str(e["loc"]))))
        if q["to_bp"]:
            keys.add(("toBattle",))
        other |= {("sset", ctx.name(e["code"])) for e in q["sset"]}
    elif n == "SELECT_BATTLECMD":
        keys |= {("activate", ctx.name(e["code"]), LOC_NAME.get(e["loc"], str(e["loc"]))) for e in q["activate"]}
        keys |= {("attack", ctx.name(e["code"])) for e in q["attack"]}
        if q["to_m2"]:
            keys.add(("toMain2",))
    elif n == "SELECT_CHAIN":
        for e in q["chains"]:
            if triggers:
                keys.add(("trigger", ctx.name(e["code"])))
            else:
                keys.add(("activate", ctx.name(e["code"]), LOC_NAME.get(e["at"]["loc"], str(e["at"]["loc"]))))
    elif n == "SELECT_EFFECTYN":
        keys.add(("trigger", ctx.name(q["code"])))
    return keys, other


def describe(ctx: Context, q: dict | None) -> str:
    if q is None:
        return "nothing (the duel is over)"
    who = SIDE_NAME.get(q.get("player", -1), "?")
    keys, _ = ygo_option_keys(ctx, q)
    if q["name"] == "SELECT_CHAIN":
        return f"SELECT_CHAIN to {who} at timing {q['hint0'] | q['hint1']:#x}: {sorted(keys)}"
    if keys:
        return f"{q['name']} to {who}: {sorted(keys)}"
    if "cards" in q:
        return f"{q['name']} to {who}: {[ctx.name(c['code']) for c in q['cards']]}"
    return f"{q['name']} to {who}"


# ---------------------------------------------------------------------------------------------------------------
# One run: a case's position, then a sequence of Lean actions

class Run:
    def __init__(self, ctx: Context, case: str, state: dict, verbose: bool = False) -> None:
        self.ctx = ctx
        self.case = case
        self.s = state
        self.verbose = verbose
        self.findings: list[Finding] = []
        self.trail: list[str] = []
        self.step_no = 0
        script, flags, self.ids = position_script(ctx, state)
        self.duel = ocg.Duel(ctx.engine, script)
        self.duel.start(flags)
        self.plan: list[dict] = []           # cards the Lean action chose, for ygopro's later questions
        # the monsters the attacking monster of the Lean action could attack (refs, names), for ygopro's SELECT_CARD
        self.attack_choices: list[tuple[tuple, str]] | None = None
        self.direct_choice: bool | None = None   # whether that monster may attack directly on the Lean side
        self.no_tributes = False             # the Lean action is a Normal Summon or Set without Tributes
        self.duos: list[list[tuple]] = []     # the two monsters or cards each `Target.duo` of the chain names (refs)
        self.want_zone: object = "main"       # where the next summoned monster goes
        # where the monsters of `Effect.swap` links go (by the player who gets the monster), when it matters
        self.swap_zones: list[dict[int, object]] = []
        self.want_def = False                 # whether it is summoned in Defense Position
        self.risen: list[dict] = []           # the links that summon their own card (`Rise`), before the current action
        self.want_defs: list[bool] = []       # the positions of the copies a swarm summons, in order
        self.pend_places: list[dict] = []     # the monsters of a Pendulum Summon still to be placed
        self.position_asked = False           # whether ygopro asked for a position (check_illegal)
        self.checking_illegal = False         # answering for an action the Lean side forbids (check_illegal)
        self.cost_refused: str | None = None  # why ygopro cannot take the cost that action names (check_illegal)
        self.partial_target = False  # check_illegal answered a target question with only some of the targets
        self.with_effect = False    # the Lean action activates a Set trap and uses its effect at once (`together`)
        self.asked_with = False     # ygopro has asked whether to do so
        self.chain_targets: dict[int, str] = {}   # Spell/Trap Cards the links on the Lean chain target (id -> name)
        self.on_chain: str | None = None      # one of them that was then activated on the chain itself
        self.activated: set[str] = set()      # Spell/Trap Cards activated on the current chain
        self.picking = False                  # in the middle of an iterated selection
        self.picked_cost = False              # ... of the cards of a cost (`Cost.pick`)
        self.chose_at = -1                    # the step in which a card the Lean side chose was selected in ygopro
        self.chain_start: int | None = None  # where in ygopro's log the Lean side's present chain starts
        self.deferred: set[int] = set()      # optional triggers the Lean side declined, ygopro asks about them again
        # the same for triggers of cards in the hand, until the players are at rest (`decline_hand`)
        self.hand_declined: set[int] = set()
        self.taken_mark = 0                   # ygopro's log up to here holds no link it resolved by itself
        self.q: dict | None = None
        self.log_pos = 0
        self.ygo_chain = 0                    # the length of ygopro's chain
        self.marks: list[int] = []            # where ygopro's log stood when each Lean action began
        self.claimed: set[int] = set()        # ygopro's activations (log positions) matched to Lean actions
        self.to_claim: tuple[int, int] | None = None    # the activation just answered: (code, log position)
        self.chain_window: str | None = None   # the Lean window the last chain was built in
        self.rest_mark = 0                    # where ygopro's log stood when both sides were last at rest
        self.run_engine()
        # Draw Phase and Standby Phase: nobody does anything
        while self.q is not None and self.q["name"] == "SELECT_CHAIN":
            self.respond(-1)
        if self.q is None or self.q["name"] != "SELECT_IDLECMD":
            raise Desync(f"ygopro does not start in Main Phase 1: {describe(ctx, self.q)}")

    # -- talking to the engine --

    def run_engine(self) -> None:
        self.q = self.duel.run()
        # how long ygopro's chain is now
        for m in self.duel.log[self.log_pos:]:
            if m["name"] == "CHAINING":
                self.ygo_chain = m["chain"]
            elif m["name"] == "CHAIN_SOLVED":
                self.ygo_chain = max(m["player"] - 1, 0)
            elif m["name"] == "CHAIN_END":
                self.ygo_chain = 0
        self.log_pos = len(self.duel.log)

    def timing(self, q: dict) -> int:
        return q.get("hint0", 0) | q.get("hint1", 0)

    def compatible(self, s: dict, q: dict) -> bool:
        """Whether ygopro's chain question `q` is the one for the Lean side's present window."""
        if s["pending"]:
            return not (s["pending"][0]["hand"] and s["chain"] and self.chain_over())
        if s["chain"]:
            return self.ygo_chain == len(s["chain"]) and not self.chain_over()
        if self.ygo_chain:
            return False
        w = s["window"]
        if self.timing(q) & TIMING_CHAIN_END and self.chain_window in WINDOW_ORDER:
            # after a chain in a window of the attack, both sides may act again in the same window
            return w == self.chain_window
        if s["mainEnd"]:
            # the model's window at the start of the Battle Phase begins with the opponent's chance at the end of the
            # Main Phase (`State.mainEnd`), which is a question of its own in ygopro
            return bool(self.timing(q) & (TIMING_MAIN_END | WINDOW_TIMINGS[w]))
        if w in ("summoning", "flipSummoning", "spSummoning"):
            # after a Summon that nobody could negate: ygopro asks nothing before it, `q` comes after its success
            return not self.timing(q) & WINDOW_TIMINGS["summoned"]
        return bool(self.timing(q) & WINDOW_TIMINGS[w]) if w in WINDOW_TIMINGS else True

    def chain_over(self) -> bool:
        """ygopro has resolved the chain the Lean side is still passing on (nobody could chain to it): its question
        is about the next chain, the triggers of what the first one did (Card of Safe Return after Monster Reborn)."""
        return self.chain_start is not None and any(
            m["name"] == "CHAIN_END" for m in self.duel.log[self.chain_start:])

    def behind(self, s: dict, q: dict) -> bool:
        """ygopro asks at a timing of the attack that comes before the Lean side's window (one the model does
        not have)."""
        if s["chain"] or self.ygo_chain:
            return False
        if s["pending"]:
            # a trigger of the start of the Damage Step: ygopro first asks at the end of the battle step
            return s["window"] == "triggerDamageStep" and bool(self.timing(q) & TIMING_BATTLE_STEP_END)
        lw = BATTLE_ORDER[TIMING_MAIN_END] if s["mainEnd"] else WINDOW_ORDER.get(s["window"])
        t = self.timing(q)
        if t & TIMING_CHAIN_END and self.chain_window in WINDOW_ORDER:
            return lw is not None and WINDOW_ORDER[self.chain_window] < lw
        # without a chain, timing 0 is the start of the damage step (between the battle step and TIMING_DAMAGE_STEP)
        rq = 3 if t == 0 else next((r for bit, r in BATTLE_ORDER.items() if t & bit), None)
        return lw is not None and rq is not None and rq < lw

    def skip_unmodeled(self) -> None:
        """Pass ygopro's questions at timings before the Lean side's window that the model does not have."""
        s = self.s
        while self.q is not None and self.q["name"] == "SELECT_CHAIN" and self.behind(s, self.q) and \
                not any(c["forced"] for c in self.q["chains"]):
            if self.q["chains"]:
                self.note("ygopro-only option", f"{describe(self.ctx, self.q)}, a timing the model does not have "
                          f"(Lean: window {s['window']})")
            self.respond(-1)
            self.advance()

    def claim_auto(self, a: dict, s: dict) -> bool:
        """ygopro asked nothing because it activated the effect by itself (a mandatory effect): find the activation
        in its log."""
        if a["kind"] not in ACTIVATIONS:
            return False
        try:
            if a["kind"] == "trigger":
                pend = s["pending"][a["idx"]]
                code, optional = self.ctx.code(pend["name"]), pend["optional"]
            else:
                # a mandatory quick effect (Doomcaliber Knight) is the only legal action: no pass
                code, optional = self.where(a, s)[0], any(b["kind"] == "pass" for b in s["legal"])
        except (IndexError, Unsupported):
            return False
        start = self.claim_start()
        for i in range(start, len(self.duel.log)):
            m = self.duel.log[i]
            if m["name"] == "CHAINING" and m["code"] == code and i not in self.claimed:
                self.claimed.add(i)
                if optional:
                    self.note("mandatory", f"ygopro activates {self.ctx.name(code)} by itself (a mandatory "
                              f"effect); the Lean side may choose not to")
                return True
        return False

    def asks_later(self, a: dict, s: dict, q: dict) -> bool:
        """The Lean side activates a mandatory trigger, and ygopro asks about an optional effect of the same card: it
        has activated the mandatory one by itself and has gone on to the next one (Cyber Larva: "targeted for an
        attack", then "destroyed by battle" when nobody can respond in between)."""
        if a["kind"] != "trigger" or a["idx"] >= len(s["pending"]) or s["pending"][a["idx"]]["optional"]:
            return False
        if q["name"] == "SELECT_CHAIN":
            codes = set() if any(c["forced"] for c in q["chains"]) else {c["code"] for c in q["chains"]}
        else:
            codes = {q.get("code")}
        try:
            return self.ctx.code(s["pending"][a["idx"]]["name"]) in codes
        except Unsupported:
            return False

    def auto_pending(self, s: dict) -> bool:
        """A mandatory trigger pending on the Lean side that ygopro has already activated by itself (a mandatory flip
        effect: ygopro then asks its controller whether to chain to it)."""
        log = self.duel.log
        auto = {log[i]["code"] for i in range(self.claim_start(), len(log))
                if log[i]["name"] == "CHAINING" and i not in self.claimed}
        for pd in s["pending"]:
            try:
                if not pd["optional"] and self.ctx.code(pd["name"]) in auto:
                    return True
            except Unsupported:
                continue
        return False

    def auto_rise(self, code: int) -> bool:
        """ygopro asks for the position of a card that Special Summons itself by a mandatory trigger (Beiige, Vanguard
        of Dark World): it has activated and resolved it by itself, the Lean side has not got there yet."""
        log = self.duel.log
        return any(log[i]["name"] == "CHAINING" and log[i]["code"] == code and i not in self.claimed
                   for i in range(self.claim_start(), len(log))) and \
            not any(self.ctx.code(x["name"]) == code
                    for x in self.risen + [x["rise"] for x in self.s["chain"] if x.get("rise")])

    def spent_first(self, s: dict, q: dict) -> bool:
        """The first pending trigger cannot be activated on the Lean side (its card's once per turn is used up: the
        second copy, or the second event of one chain), and ygopro does not ask about it."""
        if q["name"] not in ("SELECT_CHAIN", "SELECT_EFFECTYN") or \
                any(b["kind"] == "trigger" and b["idx"] == 0 for b in s["legal"]):
            return False
        codes = {c["code"] for c in q["chains"]} if q["name"] == "SELECT_CHAIN" else {q["code"]}
        try:
            return self.ctx.code(s["pending"][0]["name"]) not in codes
        except Unsupported:
            return False

    def defer(self, s: dict, q: dict) -> bool:
        """The Lean side declines the first pending trigger. ygopro's answer "none" declines all the triggers it
        lists, so it waits while the Lean side may still activate another one; and a trigger that cannot be activated
        any more is not asked about at all (`spent_first`)."""
        if self.spent_first(s, q):
            return True
        if q["name"] == "SELECT_CHAIN":
            codes = [c["code"] for c in q["chains"]]
        elif q["name"] == "SELECT_EFFECTYN":
            codes = [q["code"]]
        else:
            return False
        if s["pending"][0]["hand"]:
            return self.decline_hand(s, q)
        usable = {b["idx"] for b in s["legal"] if b["kind"] == "trigger"}
        if not s["pending"][0]["optional"] and 0 in usable:
            return False    # a mandatory trigger cannot be declined
        try:
            pend = [(i, self.ctx.code(pd["name"])) for i, pd in enumerate(s["pending"]) if pd["who"] == s["actor"]]
        except Unsupported:
            return False
        code = next((c for i, c in pend if i == 0), None)
        if code not in codes:
            return False
        codes.remove(code)
        if any(i in usable and c in codes for i, c in pend if i > 0):
            self.deferred.add(code)
            return True
        return False

    def decline_hand(self, s: dict, q: dict) -> bool:
        """`defer` for a trigger of a card in the hand (`Rise.on`, Kagetokage). ygopro asks about those together with
        the quick effects, after the other triggers (`core.new_ochain_h`): its answer "none" would decline the quick
        effects too, which the Lean side only comes to afterwards (`State.afterPend`). When ygopro has resolved the
        chain already (`chain_over`), its question is about what triggered in the resolution: it waits."""
        if s["chain"] and self.chain_over():
            return True
        code = self.ctx.code(s["pending"][0]["name"])
        self.hand_declined.add(code)
        return {c["code"] for c in q["chains"]} > {code}

    def claim_start(self) -> int:
        """Where in ygopro's log the activations it made by itself for the present Lean step can start."""
        return min(self.marks[-2] if len(self.marks) >= 2 else 0, self.rest_mark)

    def check_declined(self, s: dict) -> None:
        """The Lean side passes: it must not be declining an effect that ygopro has activated by itself."""
        log = self.duel.log
        auto = {log[i]["code"] for i in range(self.claim_start(), len(log))
                if log[i]["name"] == "CHAINING" and i not in self.claimed}
        for b in s["legal"]:
            if b["kind"] not in ACTIVATIONS:
                continue
            try:
                code = (self.ctx.code(s["pending"][b["idx"]]["name"]) if b["kind"] == "trigger"
                        else self.where(b, s)[0])
            except (IndexError, Unsupported):
                continue
            if code in auto:
                self.note("mandatory", f"ygopro activates {self.ctx.name(code)} by itself (a mandatory effect); "
                          f"the Lean side declines it")
                raise Desync(f"the Lean side declines {self.ctx.name(code)}, which ygopro activates by itself")

    def claim_own(self, code: int, start: int) -> None:
        """The activation that the answer just given made."""
        for i in range(start, len(self.duel.log)):
            m = self.duel.log[i]
            if m["name"] == "CHAINING" and m["code"] == code and i not in self.claimed:
                self.claimed.add(i)
                return

    def respond(self, v: int | list[int]) -> None:
        if isinstance(v, list):
            self.duel.respond_bytes(v)
        else:
            self.duel.respond_int(v)
        try:
            self.run_engine()
        except RuntimeError as e:
            raise Desync(f"ygopro rejected an answer ({v}) to {describe(self.ctx, self.q)}: {e}")

    def note(self, kind: str, detail: str) -> None:
        self.findings.append(Finding(kind, detail, self.case, self.step_no, list(self.trail)))
        if self.verbose:
            print(f"    !! {kind}: {detail}")

    # -- where the Lean side's field cards are in ygopro --

    def seq_of(self, cid: int) -> tuple[int, int, int] | None:
        return self.ids.get(cid)

    def refresh_ids(self) -> None:
        """Match the Lean field cards to ygopro's: a card keeps its place while the same card is there; a new one
        gets a ygopro card of the same name that no Lean card has yet."""
        ygo: dict[tuple[int, int, int], str] = {}
        for p in (0, 1):
            for loc in (MZONE, SZONE):
                for c in self.duel.query(p, loc):
                    ygo[(p, loc, c.seq)] = self.ctx.name(c.code)
        new: dict[int, tuple[int, int, int]] = {}
        todo = []
        for side, p in SIDE.items():
            for loc, key, nm in ((MZONE, "monsters", "name"), (SZONE, "spellTraps", "name")):
                for c in self.s[side][key]:
                    old = self.ids.get(c["id"])
                    if old and old[0] == p and old[1] == loc and ygo.get(old) == c[nm]:
                        new[c["id"]] = old
                    else:
                        todo.append((c["id"], p, loc, c[nm]))
        taken = set(new.values())
        for cid, p, loc, nm in todo:
            for at, n in sorted(ygo.items()):
                if at not in taken and at[0] == p and at[1] == loc and n == nm:
                    new[cid] = at
                    taken.add(at)
                    break
        self.ids = new

    # -- answering ygopro's follow-up questions from the plan --

    def matches(self, ref: tuple, c: dict) -> bool:
        if ref[0] == "at":
            _, p, loc, seq = ref
            return c["con"] == p and c["loc"] == loc and c["seq"] == seq
        _, code, p, loc = ref[:4]
        if loc == OVERLAY:      # an Xyz Material is at (the Xyz Monster's location | LOCATION_OVERLAY)
            # and, when `ref` says so (`mat_ref`), in its sequence
            return c["code"] == code and c["con"] == p and bool(c["loc"] & OVERLAY) and \
                (len(ref) < 5 or ref[4] is None or c["seq"] == ref[4])
        return c["code"] == code and (p is None or c["con"] == p) and (loc is None or c["loc"] == loc)

    def nth_copy(self, ref: tuple, offered: list[dict], picks: list[int]) -> int | None:
        """The offered card that `ref` means. The k-th copy of a card in the Lean GY is the k-th in ygopro's (`where`);
        ygopro does not say where a card of the Deck lies, but it offers the copies of a card in their order from the
        top (`card::card_operation_sort`), as `deck_ref` counts them. When `ref` does not say which copy, or that one
        is not offered, the first one that matches."""
        match = [i for i, c in enumerate(offered) if i not in picks and self.matches(ref, c)]
        if len(match) > 1 and len(ref) > 5:
            # materials of the same name on one Xyz Monster (one of them may belong to the other player): the k-th one
            # in the Lean list is the k-th in ygopro's
            return match[min(ref[5], len(match) - 1)]
        if len(match) > 1 and len(ref) > 4 and ref[3] == DECK:
            copies = [i for i, c in enumerate(offered) if self.matches(ref, c)]
            match = [i for i in copies[ref[4]:ref[4] + 1] if i in match] or match
        elif len(match) > 1 and len(ref) > 4 and ref[3] != OVERLAY:
            seqs = sorted(c.seq for c in self.duel.query(ref[2], GRAVE) if c.code == ref[1])
            match = [i for i in match if ref[4] < len(seqs) and offered[i]["seq"] == seqs[ref[4]]] or match
        return match[0] if match else None

    def answer_from_plan(self, q: dict) -> bool:
        n = q["name"]
        offered = q["cards"]
        if n == "SELECT_CARD" and self.attack_choices is not None and any(
                i["what"] == "attack target" for i in self.plan):
            # ygopro's attack targets (`field::get_attack_target`, which leaves out the monsters that cannot be
            # selected as an attack target) against the monsters this monster may attack on the Lean side
            lean_only = [nm for ref, nm in self.attack_choices if not any(self.matches(ref, c) for c in offered)]
            ygo_only = [self.ctx.name(c["code"]) for c in offered
                        if not any(self.matches(ref, c) for ref, _ in self.attack_choices)]
            if lean_only or ygo_only:
                self.note("attack targets", f"Lean only: {lean_only}, ygopro only: {ygo_only}")
            self.attack_choices = None
            if self.direct_choice:
                # ygopro asks for the target without asking "attack directly?" first (desc 31)
                self.note("direct attack", "the model lets this monster attack directly, ygopro does not")
            self.direct_choice = None
        if self.checking_illegal and n == "SELECT_TRIBUTE" and self.no_tributes and q["min"] > 0:
            # a Normal Summon without Tributing whose condition does not hold (`MonsterSpec.freeSummon`), or a Set
            # without Tributing: ygopro offers the Tribute Summon (Set) and asks for Tributes the Lean action does not
            # give; leave the question unanswered (ygopro cannot summon it without Tributes either)
            self.cost_refused = (f"ygopro wants tributes worth at least {q['min']} from "
                                 f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action chose none")
            return False
        if self.checking_illegal and self.plan and self.plan[0]["what"] == "tribute cost":
            # the cost comes first: a monster to Tribute that ygopro does not offer (Cynet Crosswipe tributes only a
            # Cyberse monster) must not be answered from a later intent, such as the target
            refs = self.plan[0]["refs"]
            if not all(any(self.matches(ref, c) for c in offered) for ref in refs):
                self.cost_refused = (f"ygopro offers {[self.ctx.name(c['code']) for c in offered]} to Tribute, "
                                     f"not the monster the Lean action names")
                return False
        if self.checking_illegal and self.plan and self.plan[0]["what"] == "pick cost" and offered:
            # the same for cards chosen from the hand, the field and the Deck (`Cost.pick`: Sacred Sword of Seven
            # Stars). More cards than ygopro takes here can still be right, it may ask for them one at a time
            # (Brotherhood of the Fire Fist - Buffalo): `check_illegal` looks at those that are left
            refs = self.plan[0]["refs"]
            few = len(refs) < q["min"] and not (n == "SELECT_UNSELECT_CARD" and self.picking)
            if not all(any(self.matches(ref, c) for c in offered) for ref in refs) or few:
                want = str(q["min"]) if q["min"] == q["max"] else f"{q['min']} to {q['max']}"
                self.cost_refused = (f"ygopro wants {want} of {[self.ctx.name(c['code']) for c in offered]} as the "
                                     f"cost, not the {len(refs)} the Lean action names")
                return False
        if self.checking_illegal and self.plan and self.plan[0]["what"] == "GY cost" and offered and \
                all(c["loc"] == GRAVE for c in offered):
            # the same for cards to banish from the GY: Heraldic Beast Aberconway banishes only another copy of itself,
            # and its target, a later intent, can be a card ygopro offers for the cost
            refs = self.plan[0]["refs"]
            if not any(self.matches(ref, c) for ref in refs for c in offered):
                self.cost_refused = (f"ygopro offers {[self.ctx.name(c['code']) for c in offered]} to banish, "
                                     f"not the cards the Lean action names")
                return False
        if n == "SELECT_UNSELECT_CARD" and self.picking and self.picked_cost and q["finishable"] and \
                not any(i["what"] == "pick cost" for i in self.plan):
            # every card of the cost has been taken: a target of the same action (Adamancipator Relief, 1 tribute and
            # another own monster as a target) must not be added to the cost
            self.picking = False
            self.respond(-1)
            return True
        hosts = next((i["hosts"] for i in self.plan if i.get("hosts")), None)
        if hosts and n == "SELECT_CARD" and not any(c["loc"] & OVERLAY for c in offered):
            # Space Cyclone, Overlay Owl: the script asks for the monster first (`Duel.SelectMatchingCard`), then for
            # one of its Xyz Materials; the Lean action names the material
            host = next((i for i, c in enumerate(offered) if any(self.matches(ref, c) for ref in hosts)), None)
            if host is not None:
                self.respond([1, host])
                return True
        for intent in self.plan:
            picks: list[int] = []
            used: list[int] = []
            for r, ref in enumerate(intent["refs"]):
                i = self.nth_copy(ref, offered, picks)
                if i is not None:
                    picks.append(i)
                    used.append(r)
            if not picks:
                continue
            if self.checking_illegal and intent["what"] == "GY cost" and (
                    len(picks) < len(intent["refs"]) or not q["min"] <= len(intent["refs"]) <= q["max"]):
                # the Lean action banishes cards ygopro does not offer, or a number of cards ygopro does not take:
                # leave the question unanswered (ygopro cannot pay this cost either)
                want = str(q["min"]) if q["min"] == q["max"] else f"{q['min']} to {q['max']}"
                self.cost_refused = (f"ygopro wants {want} cards from {[self.ctx.name(c['code']) for c in offered]}, "
                                     f"the Lean action names {[self.ctx.name(r[1]) for r in intent['refs']]}")
                return False
            if self.checking_illegal and intent["what"] == "discard" and n == "SELECT_CARD" and \
                    not q["min"] <= len(intent["refs"]) <= q["max"]:
                # not the number of cards ygopro takes from the hand (Dark World Dealings 1, Hand Destruction 2):
                # leave the question unanswered (ygopro cannot take these cards either)
                self.cost_refused = (f"ygopro wants {q['min']} to {q['max']} cards from "
                                     f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action names "
                                     f"{len(intent['refs'])}")
                return False
            if self.checking_illegal and intent.get("many") and n == "SELECT_CARD" and len(picks) > q["max"]:
                # more copies than ygopro takes (Hyena: `Duel.SelectMatchingCard(...,1,ft,...)`, at most as many as
                # free Main Monster Zones): leave the question unanswered (ygopro cannot summon them all either)
                names = [self.ctx.name(c["code"]) for c in offered]
                self.cost_refused = f"ygopro takes at most {q['max']} of {names}, the Lean action names {len(picks)}"
                return False
            if self.checking_illegal and n == "SELECT_TRIBUTE" and len(picks) > q["max"]:
                # more tributes than ygopro takes (Great Maju Garzett takes exactly 1): leave the question
                # unanswered (ygopro cannot take them all either)
                self.cost_refused = (f"ygopro takes at most {q['max']} tributes, the Lean action names "
                                     f"{[self.ctx.name(offered[i]['code']) for i in picks]}")
                return False
            if n == "SELECT_UNSELECT_CARD":
                picks, used = picks[:1], used[:1]
            elif n != "SELECT_SUM" and len(picks) > q["max"]:
                picks, used = picks[:q["max"]], used[:q["max"]]
            intent["refs"] = [ref for r, ref in enumerate(intent["refs"]) if r not in used]
            if intent["what"] in ("choice", "materials (fusion)"):
                self.chose_at = self.step_no
            if not intent["refs"]:
                self.plan.remove(intent)
            if self.checking_illegal and intent["what"] == "target" and n == "SELECT_CARD" and len(picks) < q["min"]:
                # fewer targets than ygopro takes (Icarus Attack takes exactly 2): ygopro cannot take this choice
                self.cost_refused = (f"ygopro wants at least {q['min']} targets from "
                                     f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action names "
                                     f"{len(picks) + len(intent['refs'])}")
                return False
            if self.checking_illegal and intent["what"] == "hand cost" and n == "SELECT_CARD" and len(picks) < q["min"]:
                # the same for a cost from the hand (Fabled Soulkius sends exactly 2 cards)
                self.cost_refused = (f"ygopro wants at least {q['min']} cards from "
                                     f"{[self.ctx.name(c['code']) for c in offered]} as the cost, the Lean action "
                                     f"chose {[self.ctx.name(offered[i]['code']) for i in picks]}")
                return False
            if self.checking_illegal and intent["what"] in ("choice", "discard") and n == "SELECT_CARD" and \
                    len(picks) < q["min"]:
                # the same for the cards chosen at resolution (Xyz Gift detaches exactly 2 materials)
                self.cost_refused = (f"ygopro wants at least {q['min']} cards from "
                                     f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action chose "
                                     f"{[self.ctx.name(offered[i]['code']) for i in picks]}")
                return False
            if self.checking_illegal and intent["what"] == "target" and intent["refs"]:
                self.partial_target = True
            # SELECT_TRIBUTE counts each card as its release_param (2 for a monster that can be treated as
            # 2 Tributes, EFFECT_DOUBLE_TRIBUTE): `field::select_tribute` takes at most `max` cards whose release
            # params sum to at least `min`
            def weight(ps: list[int]) -> int:
                return sum(offered[i].get("release", 1) for i in ps) if n == "SELECT_TRIBUTE" else len(ps)
            if self.checking_illegal and n == "SELECT_TRIBUTE" and weight(picks) < q["min"]:
                # too few tributes (Kaiser Sea Horse alone for a DARK monster): `field::select_tribute` answers
                # MSG_RETRY, so ygopro cannot take these tributes either; leave the question unanswered
                self.cost_refused = (f"ygopro wants tributes worth at least {q['min']} from "
                                     f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action chose "
                                     f"{[self.ctx.name(offered[i]['code']) for i in picks]}")
                return False
            if n in ("SELECT_CARD", "SELECT_TRIBUTE") and weight(picks) < q["min"]:
                self.note("selection", f"{intent['what']}: ygopro wants at least {q['min']} cards from "
                          f"{[self.ctx.name(c['code']) for c in offered]}, the Lean action chose "
                          f"{[self.ctx.name(offered[i]['code']) for i in picks]}")
                for i in range(len(offered)):
                    if weight(picks) >= q["min"]:
                        break
                    if i not in picks:
                        picks.append(i)
            if n == "SELECT_UNSELECT_CARD":
                self.picking, self.picked_cost = True, intent["what"] == "pick cost"
                self.respond([1, picks[0]])
            elif n == "SELECT_SUM":
                must = len(q["must"])
                self.respond([must + len(picks)] + [0] * must + picks)
            else:
                self.respond([len(picks)] + picks)
            return True
        if n == "SELECT_UNSELECT_CARD" and self.picking and q["finishable"]:
            # an iterated selection (materials one at a time): every planned card has been taken
            self.picking = False
            self.respond(-1)
            return True
        return False

    def pendulum_place(self, mz: list[int]) -> None:
        """ygopro places the monsters of a Pendulum Summon one at a time (the zone, then the position): which one is
        it now? The hint before the question names the card; only the one from the Extra Deck may go to an Extra
        Monster Zone."""
        code = next((m["data"] for m in reversed(self.duel.log)
                     if m["name"] == "HINT" and m["hint"] == HINT_SELECTMSG), None)
        same = [e for e in self.pend_places if e["code"] == code] or self.pend_places
        ed = [e for e in same if e["ed"]]
        hand = [e for e in same if not e["ed"]]
        e = ed[0] if ed and (5 in mz or 6 in mz or not hand) else (hand or ed)[0]
        self.pend_places.remove(e)
        self.want_zone, self.want_def = e["zone"], e["defense"]

    def answer_place(self, q: dict) -> None:
        p = q["player"]
        flag = q["flag"]
        free = [b for b in range(32) if not flag & (1 << b)]
        mz = [b for b in free if b < 7]
        if self.swap_zones and free[0] % 16 < 8:
            # `Duel.SwapControl` asks the activating player for both zones, one on each player's field
            at = p if free[0] < 16 else 1 - p
            z = self.swap_zones[-1].pop(at, "main")
            if not self.swap_zones[-1]:
                self.swap_zones.pop()
            cols = [b % 16 for b in free if b % 16 < 5]
            want = z["col"] if isinstance(z, dict) and "col" in z else cols[0]
            if want not in cols:
                self.note("zone", f"the Lean action puts the monster in {z}, ygopro offers {cols}")
                want = cols[0]
            self.respond([at, MZONE, want])
            return
        if mz and self.pend_places:
            self.pendulum_place(mz)
        if mz:
            z = self.want_zone
            if isinstance(z, dict) and "col" in z:
                want = z["col"]
            elif isinstance(z, dict) and "emz" in z:
                want = emz_seq(p, z["emz"])
            else:
                want = min((b for b in mz if b < 5), default=mz[0])
            self.want_zone = "main"     # chosen for this monster, not for what an effect summons afterwards
            if want not in mz:
                self.note("zone", f"the Lean action puts the monster in {z}, ygopro offers {mz}")
                want = mz[0]
            self.respond([p, MZONE, want])
            return
        sz = [b - 8 for b in free if 8 <= b < 13]
        if sz:
            # the model does not say which Spell & Trap Zone: keep the Pendulum Zones (0 and 4) free when it can
            # (a Pendulum Monster Card activated to the Pendulum Zone is only offered those)
            self.respond([p, SZONE, ([b for b in sz if 1 <= b <= 3] or sz)[0]])
            return
        b = free[0]
        self.respond([1 - p if b >= 16 else p, MZONE if b % 16 < 8 else SZONE, b % 8])

    def first_match(self, q: dict) -> bool:
        """ygopro asks for the position of a monster it is summoning in the resolution of a link for which the Lean
        side chooses the card at resolution, but nobody has chosen a card in ygopro: ygopro took the first card
        that qualifies by itself (`Duel.GetFirstMatchingCard`: Hydrogeddon, whose cards to choose from all have the
        same name). The position waits for the Lean side's choice."""
        if self.chose_at == self.step_no:
            return False
        last = next((m for m in reversed(self.duel.log)
                     if m["name"] in ("CHAIN_SOLVING", "CHAIN_SOLVED", "CHAIN_END")), None)
        if last is None or last["name"] != "CHAIN_SOLVING":
            return False
        n, chain = last["player"], self.s["chain"]      # ygopro is resolving its n-th link (counted from 1)
        code = next((m["code"] for m in reversed(self.duel.log) if m["name"] == "CHAINING" and m["chain"] == n), None)
        if n > len(chain):
            # a mandatory trigger that the Lean side has not activated yet (Skull Knight #2: ygopro puts it on the
            # chain and resolves it by itself): the position waits for the Lean side to get there
            return any(not pd["optional"] and SIDE[pd["who"]] == q["player"] and self.ctx.code(pd["name"]) == code
                       for pd in self.s["pending"])
        if n < 1:
            return False
        link = chain[len(chain) - n]                    # the Lean chain lists the last link first
        kinds = {(b.get("target") or {}).get("kind") for b in self.s["legal"] if b["kind"] == "choose"}
        if kinds in ({"discard"}, {"mats"}):
            # the choice is a hand card to discard (`More.toss`) or an Xyz Material (`More.stack`): the position is that
            # of the monster the first half of the effect summons (Charge into a Dark World, Xyz Revenge)
            return False
        if any(self.ctx.code(x["name"]) == q["code"] for x in self.risen):
            # the card of the link has summoned itself (`Rise`), the choice is what comes after ("then you can ...":
            # Cataclysmic Crusted Calcifida)
            return False
        # (a trigger's link does not name its card)
        return link["chooses"] and SIDE[link["chooser"]] == q["player"] and \
            (link["card"] is None or self.ctx.code(link["card"]) == code)

    def first_match_taken(self, a: dict, s: dict) -> bool:
        """The Lean side chooses a card from the Deck in the resolution of its top link, and ygopro has resolved that
        link without asking anything: the script added the first card that qualifies to the hand
        (`Duel.GetFirstMatchingCard`: Gravekeeper's Commandant, Destroyersaurus and the other searches for one card
        name, whose cards to choose from all have that name), or summoned it in the one position the effect allows
        (Bubonic Vermin: face-down). The same for the card discarded in the resolution when only one card in the hand
        qualifies (The Fabled Abanc). The Lean choice must be a card of the name ygopro took."""
        intent = next((i for i in self.plan if i["what"] in ("choice", "discard")), None)
        chain = s["chain"]
        if intent is None or not chain or not chain[0]["chooses"] or len(intent["refs"]) != 1 or \
                intent["refs"][0][3] != (HAND if intent["what"] == "discard" else DECK):
            return False
        at, to = intent["refs"][0][3], (GRAVE,) if intent["what"] == "discard" else (HAND, MZONE)
        n, log = len(chain), self.duel.log          # the top link is ygopro's n-th (counted from 1)
        starts = [j for j in range(self.taken_mark, len(log))
                  if log[j]["name"] == "CHAIN_SOLVING" and log[j]["player"] == n]
        if self.chain_start is not None:
            # ygopro may have built and resolved the next chain by itself too (two copies of The White Stone of
            # Legend sent to the GY one after the other): this chain's link is the first one after its activation
            starts = [j for j in starts if j >= self.chain_start][:1]
        if not starts:
            return False
        start = starts[-1]
        end = next((j for j in range(start + 1, len(log)) if log[j]["name"] == "CHAIN_SOLVED"), None)
        if end is None or log[end]["player"] != n:
            return False
        taken = [m["code"] for m in log[start:end] if m["name"] == "MOVE" and m["frm"]["loc"] == at and
                 m["to"]["loc"] in to and m["to"]["con"] == intent["refs"][0][2]]
        if not taken:
            return False
        if taken != [intent["refs"][0][1]]:
            raise Desync(f"ygopro takes {[self.ctx.name(c) for c in taken]} by itself, the Lean side chooses "
                         f"{a['repr']}")
        self.plan.remove(intent)
        self.chose_at = self.step_no
        self.taken_mark = end + 1
        return True

    def answer_position(self, q: dict) -> None:
        self.position_asked = True
        if self.want_defs:
            self.want_def = self.want_defs.pop(0)
        # a link that Special Summons its own card (`Rise`): actions after its activation may have set `want_def`
        # (`risen`: the links before the current action, which may just have resolved)
        own = next((x for x in self.risen + [x["rise"] for x in self.s["chain"] if x.get("rise")]
                    if self.ctx.code(x["name"]) == q["code"]), None)
        if own is not None:
            self.risen = [x for x in self.risen if x is not own]
            self.want_def = own["defense"]
        if self.ctx.engine.card_type(q["code"]) & ocg.TYPE_TOKEN:
            self.want_def = True        # the model puts every Token in Defense Position (Cynet Token)
        allowed = q["positions"]
        want = ocg.POS_FACEUP_DEFENSE if self.want_def else ocg.POS_FACEUP_ATTACK
        up = allowed & ~ocg.POS_FACEDOWN_DEFENSE
        if up != allowed and up in (ocg.POS_FACEUP_ATTACK, ocg.POS_FACEUP_DEFENSE):
            # "in Attack Position or face-down Defense Position", "in face-up or face-down Defense Position"
            # (`SummonFrom.posOf`): the flag `defense` of the Lean action means face-down
            want = ocg.POS_FACEDOWN_DEFENSE if self.want_def else up
        if not allowed & want:
            self.note("position", f"the Lean action summons in {'defense' if self.want_def else 'attack'} "
                      f"position, ygopro allows {allowed:#x}")
            want = allowed & -allowed
        self.respond(want)

    def advance(self) -> None:
        """Answer every question the Lean side has already decided (selections in the plan, zones, positions) and
        pass every empty chain question; stop at the first real decision."""
        for _ in range(500):
            q = self.q
            if q is None:
                return
            n = q["name"]
            if n == "SELECT_CHAIN" and not q["chains"]:
                self.respond(-1)
            elif n in ("SELECT_CHAIN", "SELECT_EFFECTYN") and self.declined_before(q):
                self.respond(-1 if n == "SELECT_CHAIN" else 0)
            elif n in SELECTIONS and self.answer_from_plan(q):
                pass
            elif n in ("SELECT_PLACE", "SELECT_DISFIELD"):
                self.answer_place(q)
            elif n == "SELECT_POSITION" and self.first_match(q):
                return      # the position waits for the card the Lean side chooses
            elif n == "SELECT_POSITION" and self.auto_rise(q["code"]):
                return      # the position waits for the Lean action that activates the trigger
            elif n == "SELECT_POSITION":
                self.answer_position(q)
            elif n == "SELECT_YESNO" and q["desc"] == 31 and any(i["what"] == "direct" for i in self.plan):
                # "attack directly?" (the attacker may attack directly although the opponent has monsters)
                self.plan = [i for i in self.plan if i["what"] != "direct"]
                self.direct_choice = None
                self.respond(1)
            elif n == "SELECT_YESNO" and q["desc"] == 31 and any(i["what"] == "attack target" for i in self.plan):
                if self.direct_choice is False:
                    self.note("direct attack", "ygopro lets this monster attack directly, the model does not")
                self.direct_choice = None
                self.respond(0)     # no: it attacks the monster the Lean action names
            elif n == "SELECT_YESNO" and any(i.get("extra") == q["desc"] >> 4 for i in self.plan):
                # "use the overlay summon?" (`alterdesc` of `aux.AddXyzProcedure`, asked when the ordinary Xyz Summon
                # is possible too, `MonsterSpec.over`): yes if the Lean action takes a single material
                self.respond(int(any(i.get("extra") and len(i["refs"]) == 1 for i in self.plan)))
            elif n == "SELECT_EFFECTYN" and q["desc"] == 94:
                # "use its effect now?": a Set Continuous Trap was activated and one of its own quick effects can be
                # used in the same Chain Link (`field::get_cteffect`; `State.setWith`)
                self.respond(1 if self.with_effect else 0)
                self.asked_with = True
            elif n == "SELECT_OPTION" and self.answer_option(q):
                pass
            elif n == "ANNOUNCE_NUMBER" and self.answer_number(q):
                pass
            else:
                return
        raise Desync("ygopro keeps asking")

    def declined_before(self, q: dict) -> bool:
        """ygopro asks again about optional triggers that the Lean side has declined one by one (`defer`)."""
        # a card in the hand that triggers again in the resolution of the chain the Lean side is still passing on
        again = self.s["chain"] and self.chain_over()
        declined = self.deferred if again else self.deferred | self.hand_declined
        if not declined or any(c["forced"] for c in q.get("chains", [])):
            return False
        codes = {c["code"] for c in q["chains"]} if q["name"] == "SELECT_CHAIN" else {q["code"]}
        return codes <= declined and not codes & {self.ctx.code(pd["name"]) for pd in self.s["pending"]}

    def answer_option(self, q: dict) -> bool:
        """ygopro's choice of an effect of a card that says "Activate 1 of these effects" (`Card.alt`; the script's
        `Duel.SelectOption` offers only the effects that can be activated now): the one the Lean action took.
        Also the choice between the Tribute Summon (option 1) and a summon procedure (its description
        `aux.Stringid(code, 0)`) that `field::summon` asks when both are possible: "you can Normal Summon (Set)
        this card without Tributing" (`MonsterSpec.freeSummon`, `freeSet`) when the Lean action takes no Tributes,
        "you can Tribute Summon this card by Tributing 1 ..." (`MonsterSpec.oneTribute`, Advance Force's
        `Aura.oneTribute`) when it takes one that is enough only that way (`"way"`: the card whose procedure it is)."""
        if self.answer_way(q):
            return True
        summon = next((i for i in self.plan if i["what"] == "option" and "proc" in i), None)
        if summon is not None and all(o == 1 or o >> 4 in summon["codes"] for o in q["options"]):
            self.plan.remove(summon)
            pick = next((i for i, o in enumerate(q["options"])
                         if (o == 1 if summon["proc"] is None else o >> 4 == summon["proc"])), None)
            if pick is None and not self.checking_illegal:
                raise Desync(f"ygopro offers the ways of summoning {q['options']}, not the one of the Lean action")
            self.respond(pick or 0)
            return True
        intent = next((i for i in self.plan if i["what"] == "option" and "desc" in i
                       and any(o >> 4 == i["desc"] >> 4 for o in q["options"])), None)
        if intent is None:
            return False
        if intent["desc"] not in q["options"]:
            raise Desync(f"ygopro offers the effects {[o & 15 for o in q['options']]} of "
                         f"{self.ctx.name(intent['desc'] >> 4)}, not effect {intent['desc'] & 15}")
        self.plan.remove(intent)
        self.respond(q["options"].index(intent["desc"]))
        return True

    def way_of(self, desc: int) -> str | None:
        """What an option of ygopro does with a card chosen in the resolution (`More.either`, `WayTo`): a system
        string (1190 "add to the hand", 1191 "send to the GY", 1152 "Special Summon"), or a string of the card."""
        if desc < 10000:
            return {1190: "add", 1191: "send", 1152: "call"}.get(desc)
        text = self.ctx.engine.card_string(desc)
        for word, way in (("特殊召唤", "call"), ("手卡", "add"), ("墓地", "send"), ("卡组最上面", "top")):
            if word in text:
                return way
        return None

    def answer_way(self, q: dict) -> bool:
        """ "Take 1 card from your Deck, and either add it to your hand or send it to the GY" (`More.either`): the
        script selects the card and then asks what to do with it (`Duel.SelectOption`), but only when more than one
        way is possible for this card; some scripts ask before selecting the card. The ways ygopro offers have to be
        those the Lean side allows (for this card, or for any card)."""
        intent = next((i for i in self.plan if "way" in i), None)
        ways = [self.way_of(o) for o in q["options"]]
        if intent is None or None in ways:
            return False
        early = any(i["what"] == "choice" and i["refs"] for i in self.plan)
        offered = intent["any" if early else "card"]
        if set(ways) != offered:
            self.note("way", f"ygopro offers the ways {sorted(set(ways))}, the Lean side {sorted(offered)}")
        if intent["way"] not in ways:
            raise Desync(f"ygopro offers the ways {ways}, not {intent['way']}")
        self.plan.remove(intent)
        self.respond(ways.index(intent["way"]))
        return True

    def answer_number(self, q: dict) -> bool:
        """The Level declared when the card is activated ("declare a Level between 1 and 3", Falling Current:
        `Duel.AnnounceLevel(tp,1,3,lv)`): the first effect of the card (`Card.alt`) declares 1, the next one 2, ..."""
        intent = next((i for i in self.plan if i["what"] == "option" and "desc" in i), None)
        if intent is None:
            return False
        number = (intent["desc"] & 15) + 1
        if number not in q["options"]:
            raise Desync(f"ygopro offers the numbers {q['options']}, not {number}")
        self.plan.remove(intent)
        self.respond(q["options"].index(number))
        return True

    def answer_sort(self, order: list[int]) -> None:
        """The top cards of a Deck in a new order (`More.sort`): `order` names the old places from the top. ygopro wants
        the new place of each card (`Duel.SortDecktop`). Big Eye asks first how many cards to look at
        (`Duel.AnnounceNumber`): as many as the Lean side sorts."""
        if self.q["name"] == "ANNOUNCE_NUMBER":
            if len(order) not in self.q["options"]:
                raise Desync(f"ygopro offers the numbers {self.q['options']}, not {len(order)}")
            self.respond(self.q["options"].index(len(order)))
        q = self.q
        if q is None or q["name"] != "SORT_CARD" or len(q["cards"]) != len(order):
            raise Desync(f"the Lean side sorts {len(order)} cards, ygopro asks {describe(self.ctx, q)}")
        if sorted(order) != list(range(len(order))):
            raise Desync(f"{order} is no order of the {len(order)} cards ygopro sorts")
        self.respond([order.index(i) for i in range(len(order))])

    def together(self, a: dict, s: dict) -> bool:
        """`Action.activateField` with a Set card: the activation of a Continuous Trap that uses one of its own
        effects in the same Chain Link (`State.setWith`)."""
        cards = s[s["actor"]]["spellTraps"]
        return a["kind"] == "activateField" and a["idx"] < len(cards) and not cards[a["idx"]]["faceUp"]

    def mode_desc(self, a: dict, s: dict) -> int | None:
        """The description (`aux.Stringid(code, mode)`) of the effect a Lean activation of a card with several
        effects to choose from takes (`"mode"`), or None. The effects of one face-up Spell or Trap
        (`Action.activateField`, Empowerment) are described in their order too. A monster with both an Ignition
        Effect and a Quick Effect (Witchcrafter Edel): the description of the effect of that type."""
        if a["kind"] in ("ignite", "quick"):
            code = self.where(a, s)[0]
            ignition = self.ctx.effect_descs(code, "EFFECT_TYPE_IGNITION")
            quick = self.ctx.effect_descs(code, "EFFECT_TYPE_QUICK_O")
            descs = ignition if a["kind"] == "ignite" else quick
            return descs[0] if ignition and quick and len(descs) == 1 else None
        if a["kind"] == "activateField":
            return self.where(a, s)[0] * 16 + a["k"] if a["effects"] > 1 and not self.together(a, s) else None
        return self.where(a, s)[0] * 16 + a["mode"] if a.get("mode") is not None else None

    def replay_question(self) -> bool:
        """ygopro asks "attack again?" (a replay, desc 30): what is on the opponent's field changed after the attack
        was declared."""
        return self.q is not None and self.q["name"] == "SELECT_YESNO" and self.q["desc"] == 30

    def start_replay(self) -> None:
        """The Lean side is at a replay (`Event.replay`: the turn player chooses a new attack target or stops). Pass
        what ygopro still asks about quick effects after the chain, and check that it is at a replay too: it asks
        "attack again?", or it asks for the new target at once (a monster that must attack, EFFECT_MUST_ATTACK)."""
        while self.q is not None and self.q["name"] == "SELECT_CHAIN" and \
                not any(c["forced"] for c in self.q["chains"]):
            self.note("ygopro-only option", f"{describe(self.ctx, self.q)}: the players may act after a chain resolves "
                      "(Lean: a replay)")
            self.respond(-1)
            self.advance()
        if any(b["kind"] == "pass" for b in self.s["legal"]) != self.replay_question():
            self.note("replay", f"Lean: a replay, the turn player {'may' if not self.replay_question() else 'may not'} "
                      f"stop attacking; ygopro asks {describe(self.ctx, self.q)}")

    def replay(self, a: dict) -> None:
        """The Lean action of a replay: a new target (`State.reattack`), or no more attack (`State.giveUp`)."""
        q = self.q
        if a["kind"] == "pass":
            if not self.replay_question():
                raise Desync(f"the Lean side stops attacking, ygopro asks {describe(self.ctx, q)}")
            self.respond(0)
            return
        me = self.s["mine"]["monsters"]
        if a["kind"] != "attack" or a["idx"] >= len(me) or me[a["idx"]]["id"] != self.s["battle"]["attacker"]:
            raise Desync(f"{a['repr']}: at a replay ygopro only asks about the monster that declared the attack")
        self.make_plan(a, self.s)
        if self.replay_question():
            self.respond(1)

    # -- the plan of one Lean action --

    def monster_ref(self, side: str, idx: int, s: dict, removed: list[int] | None = None) -> tuple:
        mons = s[side]["monsters"]
        if removed:
            mons = [m for i, m in enumerate(mons) if i not in removed]
        m = mons[idx]
        at = self.seq_of(m["id"])
        return ("at",) + at if at else ("code", self.ctx.code(m["name"]), SIDE[side], MZONE)

    def spot_ref(self, x: dict, s: dict) -> tuple:
        """The card on the field a `Spot` means."""
        if x["monster"]:
            return self.monster_ref(x["side"], x["idx"], s)
        c = s[x["side"]]["spellTraps"][x["idx"]]
        at = self.seq_of(c["id"])
        return ("at",) + at if at else ("code", self.ctx.code(c["name"]), SIDE[x["side"]], SZONE)

    def named_refs(self, spots: list[dict], ids: list[int], names: list[str]) -> list[tuple]:
        """The cards on the field `spots` means, which the Lean side names (`targetIds`, `targetNames`): the numbers
        are of the field when the targets are chosen (after a Tribute cost)."""
        refs = []
        for x, cid, nm in zip(spots, ids, names):
            at = self.seq_of(cid)
            refs.append(("at",) + at if at else
                        ("code", self.ctx.code(nm), SIDE[x["side"]], MZONE if x["monster"] else SZONE))
            if not x["monster"]:
                self.chain_targets[cid] = nm
        return refs

    def half_refs(self, h: dict, s: dict, grave_after: dict[str, list[str]],
                  field: list[tuple] | None = None) -> list[tuple]:
        """One half of the targets of `More.duo` (`Aims`): the cards on the field (`field` when the Lean side names
        them), then those in the GYs."""
        refs = field if field is not None else [self.spot_ref(x, s) for x in h["spots"]]
        return refs + [("code", self.ctx.code(grave_after[sd][i]), SIDE[sd], GRAVE,
                        grave_after[sd][:i].count(grave_after[sd][i])) for sd in SIDE for i in h[sd]]

    def target_refs(self, t: dict, s: dict, side: str, hand_after: list[str], grave_after: dict[str, list[str]],
                    removed: list[int] | None) -> tuple[list[tuple], str]:
        """The ygopro cards a Lean target means, and what it is for (for messages)."""
        k = t["kind"]
        p = SIDE[side]
        if k == "monster" and s["chain"] and s["resolving"] and s["chain"][0].get("keeps"):
            # Weighbridge (`Effect.foeKeep`): the Lean side names the monster that stays, ygopro asks for the others
            return [self.monster_ref(t["side"], i, s) for i in range(len(s[t["side"]]["monsters"]))
                    if i != t["idx"]], "choice"
        if k == "alt":      # Call of the Earthbound (`Redirect.free`): a direct attack, no card (`step`)
            return [], "choice"
        if k in ("monster", "take"):
            # "take": a monster to take control of (`Effect.control`); its zone is answered at resolution
            return [self.monster_ref(t["side"], t["idx"], s, removed if t["side"] == side else None)], "target"
        if k == "swap":
            # a monster on each field (`Effect.swap`), by absolute side: ygopro asks for them one at a time
            return [self.monster_ref(sd, t[sd], s) for sd in SIDE], "target"
        if k == "grave":
            # which of the copies in the GY it is matters when another copy leaves the GY in the same chain
            # (Raidraptor - Readiness banishes itself in response): `nth_copy`
            gy = grave_after[t["side"]]
            name = gy[t["idx"]]
            return [("code", self.ctx.code(name), SIDE[t["side"]], GRAVE, gy[:t["idx"]].count(name))], "target"
        if k == "graves":
            # several cards in the GYs (`Effect.graves`: Soul Release, Gravedigger Ghoul, Dark Factory of Mass
            # Production), by absolute side, counted after the cost (the discarded cards are there, too)
            return [("code", self.ctx.code(grave_after[sd][i]), SIDE[sd], GRAVE)
                    for sd in SIDE for i in t[sd]], "target"
        if k == "duo":
            # two targets that are treated differently (`More.duo`): the first half, then the second; `make_plan` names
            # the cards on the field by their ids when it can
            return [r for h in t["halves"] for r in self.half_refs(h, s, grave_after)], "target"
        if k == "banished":
            # `Effect.reborn` and `Effect.recover` with `Pile.banished` or `Pile.both` (D.D.R., Miraculous Descent,
            # Emergency Apport, Supersoaring, Dragoncarnation, Light of Redemption, Chaos Seed): no card that targets
            # a banished monster has a cost that banishes, so the banished cards are those before the action
            return [("code", self.ctx.code(s[t["side"]]["banished"][t["idx"]]), SIDE[t["side"]], REMOVED)], "target"
        if k == "spellTrap":
            c = s[t["side"]]["spellTraps"][t["idx"]]
            at = self.seq_of(c["id"])
            return [("at",) + at if at else ("code", self.ctx.code(c["name"]), SIDE[t["side"]], SZONE)], "target"
        if k == "deck":
            return [("code", self.ctx.code(s[side]["deck"][t["idx"]]), p, DECK)], "choice"
        if k == "hand":
            return [("code", self.ctx.code(hand_after[t["idx"]]), p, HAND)], "choice"
        if k == "gy":
            return [("code", self.ctx.code(grave_after[side][t["idx"]]), p, GRAVE)], "choice"
        if k == "fusion":
            return [("code", self.ctx.code(s[side]["extra"][t["idx"]]), p, EXTRA)], "fusion monster"
        if k == "ritual":
            # the Ritual Monster can be in another place (`Rite.srcs`: Nekroz Cycle, High Ritual Art)
            if t["src"] == "deck":
                return [self.deck_ref(s, side, t["idx"])], "ritual monster"
            src, loc = {"hand": (hand_after, HAND), "grave": (grave_after[side], GRAVE),
                        "banished": (s[side]["banished"], REMOVED)}[t["src"]]
            return [("code", self.ctx.code(src[t["idx"]]), p, loc)], "ritual monster"
        if k == "refill":
            return ([("code", self.ctx.code(grave_after[side][i]), p, GRAVE) for i in t["gy"]] +
                    [("code", self.ctx.code(s[side]["extraUp"][i]), p, EXTRA) for i in t["ups"]]), "choice"
        if k == "cards":
            # several cards on the field (`Effect.destroyCards`); `make_plan` names them by their ids when it can
            return [self.spot_ref(x, s) for x in t["spots"]], "target"
        if k == "many":
            # any number of copies from the Deck or the hand (`Effect.swarm`, Hyena): the numbers are of the cards there
            # when the resolving link chooses, which says where it takes them from
            where = s["chain"][0].get("swarm") if s["chain"] else None
            src, loc = (s[side]["hand"], HAND) if where == "hand" else (s[side]["deck"], DECK)
            return [("code", self.ctx.code(src[x["idx"]]), p, loc) for x in t["picks"]], "choice"
        if k == "mats":
            # Xyz Materials (`matIdx`) of the monsters of each side, by absolute side, and the monster of the player
            # that receives them (`Stack.to`: Overlay Eater), which the script asks for after the material
            refs = [self.mat_ref(sd, j, s) for sd in SIDE for j in t[sd]]
            return refs + ([self.monster_ref(side, t["to"], s)] if t["to"] is not None else []), "choice"
        if k == "discard":
            # Graceful Charity: the numbers are of the hand after drawing (the drawn cards come last); ygopro draws
            # first and then asks which cards to discard. The resolving link says how many cards it draws.
            drawn = s["chain"][0].get("draw", 0) if s["chain"] else 0
            after = list(s[side]["hand"]) + list(s[side]["deck"][:drawn])
            return [("code", self.ctx.code(after[i]), p, HAND) for i in t["hand"]], "discard"
        raise Desync(f"unknown target {t}")

    def deck_ref(self, s: dict, side: str, i: int) -> tuple:
        """The card number `i` of the Deck of `side` (from the top) and how many copies of it lie above it: which copy
        it is matters for the order of the cards that stay (`nth_copy`). For the materials of a Fusion or Ritual
        Summon and a Ritual Monster from the Deck: those leave by their number (`dropIdxs`), a card chosen at
        resolution as the topmost copy (`List.erase`)."""
        deck = s[side]["deck"]
        return ("code", self.ctx.code(deck[i]), SIDE[side], DECK, deck[:i].count(deck[i]))

    def mat_ref(self, side: str, j: int, s: dict) -> tuple:
        """The Xyz Material number `j` (`matIdx`, YuGiOh/Basic.lean): the j / 7-th one of the j % 7-th monster."""
        m = s[side]["monsters"][j % 7]
        at = self.seq_of(m["id"])
        name = m["mats"][j // 7]
        return ("code", self.ctx.code(name), SIDE[side], OVERLAY, at[2] if at else None, m["mats"][:j // 7].count(name))

    def mat_cost(self, js: list[int], s: dict, side: str, grave_after: dict[str, list[str]]) -> None:
        """Xyz Materials of any monsters of the player as the cost (`Cost.detach`: `Duel.RemoveOverlayCard`; the script
        of Xyz Energy asks for the monster first)."""
        self.plan.append({"what": "detach cost", "refs": [self.mat_ref(side, j, s) for j in js],
                          "hosts": [self.monster_ref(side, j % 7, s) for j in js]})
        for j in js:
            self.detach(s[side]["monsters"][j % 7], [j // 7], side, grave_after)

    def far_material(self, x: int, s: dict, side: str, grave_after: dict[str, list[str]]) -> tuple:
        """The Fusion Material number `x` of `Target.fusion`'s `more` (`matSrc`, YuGiOh/Rules.lean): the opponent's
        monster x / 6, or a card in a GY, the banished cards, the Deck or the Extra Deck of the player."""
        i, foe, p = x // 6, "opp" if side == "mine" else "mine", SIDE[side]
        if x % 6 == 0:
            return self.monster_ref(foe, i, s)
        if x % 6 in (1, 2):
            sd = side if x % 6 == 1 else foe
            gy = grave_after[sd]
            return ("code", self.ctx.code(gy[i]), SIDE[sd], GRAVE, gy[:i].count(gy[i]))
        if x % 6 == 4:
            return self.deck_ref(s, side, i)
        key, loc = {3: ("banished", REMOVED), 5: ("extra", EXTRA)}[x % 6]
        return ("code", self.ctx.code(s[side][key][i]), p, loc)

    @staticmethod
    def detach(mon: dict, idxs: list[int], side: str, grave_after: dict[str, list[str]]) -> None:
        """The materials number `idxs` of `mon` go to their owners' GYs, where the effect can target them (No. 55)."""
        for i in idxs:
            to = side if not mon["matsForeign"][i] else "opp" if side == "mine" else "mine"
            grave_after[to].append(mon["mats"][i])

    @staticmethod
    def bury(mons: list[dict], idxs: list[int], side: str, grave_after: dict[str, list[str]]) -> None:
        """The monsters that leave `side`'s field as a cost go to their owner's GY (a monster that was revived from the
        opponent's GY: Autonomous Action Unit, then The Price of the Revived Front Line); a Token goes to no GY."""
        foe = "opp" if side == "mine" else "mine"
        for i in idxs:
            if not mons[i].get("token"):
                grave_after[foe if mons[i]["foreign"] else side].append(mons[i]["name"])

    def pick_cost(self, a: dict, p: int, side: str, hand_after: list[str],
                  grave_after: dict[str, list[str]]) -> list[int] | None:
        """The cards that an action chooses from the hand, the field and the Deck or the GY as its cost (`Cost.pick`);
        updates the hand and the GY, where the effect may choose its targets. Returns the numbers of the monsters that
        leave the field, which the numbers of the targets do not count (Dragonbite)."""
        loc = {"monster": MZONE, "spellTrap": SZONE, "hand": HAND, "deck": DECK}
        refs = []
        if len({(x["zone"], x["idx"]) for x in a["pick"]}) < len(a["pick"]):
            raise KeyError("one card twice")
        if a.get("pickAll") and not self.checking_illegal:
            return None     # all monsters of the player are Tributed (Legendary Maju Garzett): ygopro asks nothing
        for x in a["pick"]:
            if x["name"] is None:
                raise KeyError("no such card")
            at = self.seq_of(x["id"]) if x["id"] is not None else None
            if x["zone"] == "grave":        # which one of the same name: Bazoo the Soul-Eater, Dragonbite
                gy = grave_after[side]
                refs.append(("code", self.ctx.code(x["name"]), p, GRAVE, gy[:x["idx"]].count(x["name"])))
                continue
            refs.append(("at",) + at if at else ("code", self.ctx.code(x["name"]), p, loc[x["zone"]]))
        self.plan.append({"what": "pick cost", "refs": refs})
        for i in sorted((x["idx"] for x in a["pick"] if x["zone"] == "grave"), reverse=True):
            grave_after[side].pop(i)
        if a["pickHow"] == "reveal":
            return None
        for x in a["pick"]:
            if x["zone"] == "hand":
                hand_after.remove(x["name"])
            elif a["pickHow"] == "hand":        # returned to the hand (Swordsman from the Mist Valley)
                hand_after.append(x["name"])
        if a["pickHow"] not in ("banish", "hand", "deck"):      # "deck": Contact Fusion (Elemental HERO Grand Neos)
            # the Lean side puts the cards from the hand and the Deck into the GY before those from the field
            order = {"hand": 0, "deck": 1, "monster": 2, "spellTrap": 3}
            grave_after[side] += [x["name"] for x in sorted(a["pick"], key=lambda x: order[x["zone"]])]
        return [x["idx"] for x in a["pick"] if x["zone"] == "monster"]

    def make_plan(self, a: dict, s: dict) -> None:
        side = s["actor"]
        p = SIDE[side]
        me = s[side]
        k = a["kind"]
        hand_after = list(me["hand"])
        grave_after = {sd: list(s[sd]["grave"]) for sd in SIDE}
        removed: list[int] | None = None
        # (ygopro asks nothing for the cost of a monster that Tributes itself: Silvervine Senri; its trigger effects
        # can come right after that: Time Thief Regulator, Time Thief Winder)
        stale = ("option",) if s["chain"] else ("option", "tribute cost")
        self.plan = [i for i in self.plan if i["what"] not in stale]
        self.attack_choices = None
        self.direct_choice = None
        self.want_defs = []
        self.with_effect, self.asked_with = self.together(a, s), False
        if a.get("mode") is not None:
            # "Activate 1 of these effects" (`Card.alt`): ygopro asks which one (SELECT_OPTION), or offers each as
            # its own activation (`entry` with the description)
            self.plan.append({"what": "option", "desc": self.mode_desc(a, s), "refs": []})
        if k == "proc" and a["src"] == "grave":     # from the GY (Infernoid Attondel): the cost does not count the card
            grave_after[side].pop(a["idx"])
        elif k == "activate" or k == "proc" and a["src"] == "hand":
            card = hand_after.pop(a["idx"])
            if k == "activate" and self.ctx.engine.card_type(self.ctx.code(card)) & ocg.TYPE_MONSTER:
                # an effect of a monster in the hand: it is discarded first, then the other cost (Neo Kaiser Glider)
                grave_after[side].append(card)
        if k == "activateGrave":
            # the card banishes itself (`aux.bfgcost`, no question) or stays in the GY (`GraveFx.stay`: Divine Sword -
            # Phoenix Blade); then the other cost: discarding hand cards (Luna Light Perfume), putting them on top of
            # the Deck (Adamancipator Mates), banishing other cards from the GY. The targets are chosen after both
            # (`State.gravePaid`); the numbers of the cost do not count the card itself, which is the last one of the
            # Lean GY afterwards if it stays (`Player.graveAgain`).
            itself = grave_after[side].pop(a["idx"])
            if a.get("pick") is not None:   # `Cost.pick`: from the hand or the field (Lee the World Chalice Fairy)
                removed = self.pick_cost(a, p, side, hand_after, grave_after)
            elif a["cost"] and a["costKind"] == "banish":
                gone = [grave_after[side][i] for i in a["cost"]]
                self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
                grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in a["cost"]]
            elif a["cost"]:
                gone = [hand_after[i] for i in a["cost"]]
                self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
                hand_after = [n for i, n in enumerate(hand_after) if i not in a["cost"]]
                if a["costKind"] == "discard":
                    grave_after[side] += gone
            if a["stays"]:
                grave_after[side].append(itself)
        picked = a.get("pick") is not None
        if picked and k == "activateField":
            removed = self.pick_cost(a, p, side, hand_after, grave_after)
        elif k == "activateField" and a["cost"]:
            # an effect of a face-up Spell or Trap: the cost, then the targets (`State.fieldPaid`)
            if a["costKind"] == "tribute":
                self.plan.append({"what": "tribute cost", "refs": [self.monster_ref(side, i, s) for i in a["cost"]]})
                removed = a["cost"]
                self.bury(me["monsters"], a["cost"], side, grave_after)
            elif a["costKind"] == "banish":
                gone = [grave_after[side][i] for i in a["cost"]]
                self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
                grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in a["cost"]]
            else:
                gone = [hand_after[i] for i in a["cost"]]
                self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
                hand_after = [n for i, n in enumerate(hand_after) if i not in a["cost"]]
                grave_after[side] += gone
        if k == "rise":
            # the card stays where it is (`Player.risePaid`); the numbers of the cost do not count it, and the targets
            # are chosen after the cost
            self.want_def, self.want_zone = False, "main"
            own = grave_after[side] if a["grave"] else hand_after
            card = own.pop(a["idx"])
            if picked:      # `Cost.pick` (D/D Lamia)
                removed = self.pick_cost(a, p, side, hand_after, grave_after)
            elif a["cost"] and a["costKind"] == "tribute":      # `Cost.tribute` (Jet Warrior)
                self.plan.append({"what": "tribute cost", "refs": [self.monster_ref(side, i, s) for i in a["cost"]]})
                removed = a["cost"]
                self.bury(me["monsters"], a["cost"], side, grave_after)
            elif a["cost"] and a["costKind"] == "banish":   # `Cost.banishGY` (Masked HERO Dusk Crow, Weeping Idol)
                gone = [grave_after[side][i] for i in a["cost"]]
                self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
                grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in a["cost"]]
            elif a["cost"] and a["costKind"] == "mats":     # `Cost.detach` (Time Thief Winder)
                self.mat_cost(a["cost"], s, side, grave_after)
            elif a["cost"]:     # `Cost.discard` (Galaxy Soldier), `Cost.bottom` (Plaguespreader Zombie)
                gone = [hand_after[i] for i in a["cost"]]
                self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
                hand_after = [n for i, n in enumerate(hand_after) if i not in a["cost"]]
                if a["costKind"] == "discard":
                    grave_after[side] += gone
            (grave_after[side] if a["grave"] else hand_after).append(card)
        if picked and k == "proc":      # `Cost.pick` in a summon procedure (Machina Cannon)
            removed = self.pick_cost(a, p, side, hand_after, grave_after)
        elif k == "proc" and a["cost"]:
            if a["costKind"] == "tribute":      # `ProcCost.tribute`: one of the player's monsters (Sharkraken)
                self.plan.append({"what": "tribute cost", "refs": [self.monster_ref(side, i, s) for i in a["cost"]]})
                self.bury(me["monsters"], a["cost"], side, grave_after)
            elif a["costKind"] == "send":     # `ProcCost.send`: a card in the opponent's Spell & Trap Zone (Trap Eater)
                foe = "opp" if side == "mine" else "mine"
                self.plan.append({"what": "tribute cost", "refs": [self.target_refs(
                    {"kind": "spellTrap", "side": foe, "idx": i}, s, side, hand_after, grave_after, None)[0][0]
                    for i in a["cost"]]})
            elif a["costKind"] == "banish":     # `ProcCost.banish`: cards in the player's GY (Inferno, Doom Dozer)
                gone = [grave_after[side][i] for i in a["cost"]]
                self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
                grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in a["cost"]]
            else:                               # `ProcCost.discard`: a card in the hand (The Tricky)
                gone = [hand_after[i] for i in a["cost"]]
                self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
                hand_after = [n for i, n in enumerate(hand_after) if i not in a["cost"]]
                grave_after[side] += gone
        if k == "proc":
            self.want_def, self.want_zone = a["defense"], "main"
        if picked and k in ("activate", "activateSet"):
            removed = self.pick_cost(a, p, side, hand_after, grave_after)
        elif k in ("activate", "activateSet") and a.get("sentIds"):
            # `Cost.sendST`: Spells and Traps of the activating player, sent to the GY (the Lean side names them)
            refs = []
            for cid, nm in zip(a["sentIds"], a["sentNames"]):
                at = self.seq_of(cid)
                refs.append(("at",) + at if at else ("code", self.ctx.code(nm), p, SZONE))
            self.plan.append({"what": "tribute cost", "refs": refs})
            grave_after[side] += a["sentNames"]
        elif k in ("activate", "activateSet") and a["discard"] and a.get("matCost"):
            self.mat_cost(a["discard"], s, side, grave_after)
        elif k in ("activate", "activateSet") and a["discard"] and a.get("tributeCost"):
            # `Cost.tribute`: the numbers are monsters of the activating player
            self.plan.append({"what": "tribute cost", "refs": [self.monster_ref(side, i, s) for i in a["discard"]]})
            removed = a["discard"]
            self.bury(me["monsters"], a["discard"], side, grave_after)
        elif k in ("activate", "activateSet") and a["discard"] and a.get("graveCost"):
            # `Cost.banishGY`: the numbers are cards in the activating player's GY, banished as the cost
            gone = [grave_after[side][i] for i in a["discard"]]
            self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
            grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in a["discard"]]
        elif k in ("activate", "activateSet") and a["discard"]:
            gone = [hand_after[i] for i in a["discard"]]
            # discarded, or banished (`Cost.banish`: no card with that cost also targets the GY)
            self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
            hand_after = [n for i, n in enumerate(hand_after) if i not in a["discard"]]
            grave_after[side] += gone
        if a.get("itself") and (a["target"] or {}) != {**(a["target"] or {}), "kind": "grave", "side": side,
                                                       "idx": len(grave_after[side]) - 1}:
            # `GraveFx.me`: ygopro asks for no target, the Lean target must be the card itself (after the cost)
            raise Desync("the effect Special Summons the card itself, the Lean action names another card")
        self.no_tributes = k in ("summon", "set") and not a["tributes"]
        if k in ("summon", "set") and a["tributes"]:
            self.plan.append({"what": "tributes", "refs": [self.monster_ref(side, i, s) for i in a["tributes"]]})
        # the cost (`IgnCost`) of an ignition effect, a quick effect or a trigger effect (`Pend.cost`) of a monster
        paid = a["tributes"] if k == "ignite" else a["mats"] if k == "quick" else a["cost"] if k == "trigger" else []
        payer = a["payer"] if k == "trigger" else a.get("idx")
        if paid and a["costKind"] == "palm":
            # `MonsterSpec.palm`: the card in the hand discards itself or is sent to the GY, no question (Kuriboo); the
            # Lean side names the hand card (`Cost.pick`: `pick`)
            name = s["pending"][a["idx"]]["name"]
            named = [x["name"] for x in a["pick"]] if a.get("pick") is not None else [hand_after[i] for i in paid]
            if named != [name]:
                raise Desync(f"the cost is {name} itself, the Lean action names another card")
            hand_after.remove(name)
            grave_after[side].append(name)
        elif paid and a["costKind"] == "pick":
            # `IgnCost.pick`: cards from the hand, the field or the Deck (Gravi-Crush Dragon, Amores of Prophecy)
            removed = self.pick_cost(a, p, side, hand_after, grave_after)
        elif paid and a["costKind"] in ("discard", "bottom"):
            # `IgnCost.discard`: the numbers are hand cards (`Duel.DiscardHand`, or `SendtoGrave` of the selected
            # cards); `IgnCost.bottom`: they go to the bottom of the Deck instead (`SendtoDeck`)
            gone = [hand_after[i] for i in paid]
            self.plan.append({"what": "hand cost", "refs": [("code", self.ctx.code(n), p, HAND) for n in gone]})
            hand_after = [n for i, n in enumerate(hand_after) if i not in paid]
            if a["costKind"] == "discard":
                grave_after[side] += gone
        elif paid and a["costKind"] == "banish":
            # `IgnCost.banish`: cards in the player's GY (Future Samurai, Gem-Knight Iolite)
            gone = [grave_after[side][i] for i in paid]
            self.plan.append({"what": "GY cost", "refs": [("code", self.ctx.code(n), p, GRAVE) for n in gone]})
            grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in paid]
        elif paid and a["costKind"] == "leave":
            # `Pend.leaves`: the card banishes itself from the GY (`aux.bfgcost`), no question (Kozmo Sliprider)
            name = s["pending"][a["idx"]]["name"]
            if [grave_after[side][i] for i in paid] != [name]:
                raise Desync(f"the cost is {name} itself, the Lean action names another card")
            grave_after[side] = [n for i, n in enumerate(grave_after[side]) if i not in paid]
        elif paid and a["costKind"] == "detach":
            mon = me["monsters"][payer]
            self.plan.append({"what": "detach cost", "refs": [self.mat_ref(side, 7 * i + payer, s) for i in paid]})
            self.detach(mon, paid, side, grave_after)
        elif paid:
            # `IgnCost.pair` (Naturia Vein; banished: Jack Wyvern): the script only asks for the other monster
            # (a trigger effect that Tributes its own monster, Assault Wyvern: no question)
            itself = ("pair", "pairExile", "self", "exile") if k == "trigger" else ("pair", "pairExile")
            asked = [i for i in paid if a["costKind"] not in itself or i != payer]
            if asked:
                self.plan.append({"what": "tribute cost", "refs": [self.monster_ref(side, i, s) for i in asked]})
            removed = paid
            if a["costKind"] not in ("exile", "pairExile"):       # banished: Kozmo Strawman
                self.bury(me["monsters"], paid, side, grave_after)
        t = a.get("target")
        if isinstance(t, dict):
            refs, what = self.target_refs(t, s, side, hand_after, grave_after, removed)
            if a.get("targetId") is not None and t["kind"] in ("monster", "spellTrap"):
                # `Cost.tribute`: the number is of the field after the cost (the activated card, the tributed
                # monsters and their Equip Cards are gone), so the Lean side names the card
                at = self.seq_of(a["targetId"])
                zone = MZONE if t["kind"] == "monster" else SZONE
                refs = [("at",) + at if at else ("code", self.ctx.code(a["targetName"]), SIDE[t["side"]], zone)]
            if t["kind"] == "cards" and a.get("targetIds") is not None:
                refs = self.named_refs(t["spots"], a["targetIds"], a["targetNames"])     # in the order they are chosen
            if t["kind"] == "duo":
                if a.get("targetIds") is not None:
                    fst, snd = t["halves"]
                    refs = self.named_refs(fst["spots"] + snd["spots"], a["targetIds"], a["targetNames"])
                    n = len(fst["spots"])
                    refs = (self.half_refs(fst, s, grave_after, refs[:n]) +
                            self.half_refs(snd, s, grave_after, refs[n:]))
                self.duos = (self.duos if s["chain"] else []) + [list(refs)]
                # the Link Monster that changes sides or comes back from the GY goes to this zone
                t = {**t, "zone": next((h["zone"] for h in t["halves"] if h["zone"] != "main"), "main")}
            # (an effect in the GY that Special Summons the card itself, Linkuriboh: ygopro asks for no target, the Lean
            # target only says where it goes)
            if not a.get("itself") and (refs or t["kind"] not in ("many", "alt")):
                self.plan.append({"what": what, "refs": refs, "many": t["kind"] == "many"})
                if t["kind"] == "mats" and t["to"] is None and len(t["mine"]) + len(t["opp"]) == 1:
                    self.plan[-1]["hosts"] = [self.monster_ref(sd, j % 7, s) for sd in SIDE for j in t[sd]]
                if k == "choose" and s["chain"] and s["chain"][0].get("dupe"):
                    # Painful Decision (`More.dupe`): the script asks for the copy it adds to the hand as well
                    self.plan.append({"what": what, "refs": list(refs), "many": False})
            if t["kind"] == "many":
                # ygopro asks the position of each copy it summons face-up in either position (POS_FACEUP)
                self.want_defs = [x["defense"] for x in t["picks"]]
            if t["kind"] == "spellTrap":
                c = s[t["side"]]["spellTraps"][t["idx"]]
                tid = a["targetId"] if a.get("targetId") is not None else c["id"]
                self.chain_targets[tid] = a.get("targetName") or c["name"]
            if t["kind"] == "fusion":
                mats = [("code", self.ctx.code(hand_after[i]), p, HAND) for i in t["hand"]]
                mats += [self.monster_ref(side, i, s) for i in t["field"]]
                mats += [self.far_material(x, s, side, grave_after) for x in t["more"]]
                if mats:  # an effect that Special Summons a Fusion Monster without materials asks for none
                    self.plan.append({"what": "materials (fusion)", "refs": mats})
            if t["kind"] == "ritual":
                # the Ritual Monster first (SELECT_CARD), then the monsters to Tribute one at a time
                # (SELECT_UNSELECT_CARD: `Group.SelectSubGroup` in procedure.lua)
                mats = [("code", self.ctx.code(hand_after[i]), p, HAND) for i in t["hand"]]
                mats += [self.monster_ref(side, i, s) for i in t["field"]]
                mats += [self.far_material(x, s, side, grave_after) for x in t["more"]]
                if mats:  # Gishki Photomirror (`Rite.toll`) asks for none
                    self.plan.append({"what": "materials (ritual)", "refs": mats})
            if not s["chain"]:
                self.swap_zones = []
            if t["kind"] == "swap" and any(isinstance(t[x], dict) and "col" in t[x] for x in ("mineZone", "oppZone")):
                self.swap_zones.append({SIDE["opp"]: t["mineZone"], SIDE["mine"]: t["oppZone"]})
            self.want_def = bool(t.get("defense", False))
            z = t.get("zone")
            self.want_zone = z if z is not None else "main"
        if k == "attack":
            foe = "opp" if side == "mine" else "mine"
            if a["target"] is None:
                self.plan.append({"what": "direct", "refs": []})
            else:
                self.plan.append({"what": "attack target", "refs": [self.monster_ref(foe, a["target"], s)]})
            self.attack_choices = [(self.monster_ref(foe, b["target"], s), s[foe]["monsters"][b["target"]]["name"])
                                   for b in s["legal"]
                                   if b["kind"] == "attack" and b["idx"] == a["idx"] and b["target"] is not None]
            # checked against ygopro's "attack directly?" (`field::get_attack_target`: no monsters, or
            # EFFECT_DIRECT_ATTACK) when the Lean action attacks a monster
            self.direct_choice = any(b["kind"] == "attack" and b["idx"] == a["idx"] and b["target"] is None
                                     for b in s["legal"])
        if k == "extraSummon":
            self.plan.append({"what": "materials", "refs": [self.monster_ref(side, i, s) for i in a["mats"]],
                              "extra": self.ctx.code(me["extra"][a["idx"]])})
            self.want_def = a["defense"]
            self.want_zone = a["zone"]
        if k in ("summon", "set"):
            self.want_zone, self.want_def = "main", False
        if k in ("summon", "set"):
            # ygopro asks whether to Tribute Summon (Set) or to use a summon procedure when both are possible
            own = self.ctx.code(me["hand"][a["idx"]])
            way = self.ctx.code(a["way"]) if a.get("way") else None
            self.plan.append({"what": "option", "proc": way if a["tributes"] else own, "refs": [],
                              "codes": [own] + [self.ctx.code(c["name"]) for c in me["spellTraps"]]})
        if k == "pendulum":
            hand = [(self.ctx.code(me["hand"][h["idx"]]), h["defense"]) for h in a["hand"]]
            up = a["up"]
            refs = [("code", code, p, HAND) for code, _ in hand]
            self.pend_places = [{"code": code, "ed": False, "zone": "main", "defense": d} for code, d in hand]
            if up is not None:
                code = self.ctx.code(me["extraUp"][up["idx"]])
                refs.append(("code", code, p, EXTRA))
                self.pend_places.append({"code": code, "ed": True, "zone": up["zone"], "defense": up["defense"]})
            self.plan.append({"what": "pendulum summon", "refs": refs})

    # -- one Lean action --

    def entry(self, entries: list[dict], code: int, loc: int, seq: int | None = None, at: bool = False,
              desc: int | None = None) -> int:
        """The first of ygopro's activations of that card; with `desc` (the effect a Lean activation of a card with
        several effects to choose from takes, `mode_desc`) the one with that description if the card's activations
        have descriptions of their own (S-Force Showdown: one EFFECT_TYPE_ACTIVATE per effect)."""
        hits = [i for i, e in enumerate(entries)
                if e["code"] == code and (e["at"] if at else e)["loc"] == loc
                and (seq is None or (e["at"] if at else e)["seq"] == seq)]
        if desc is not None and any(entries[i]["desc"] >> 4 == code for i in hits):
            hits = [i for i in hits if entries[i]["desc"] == desc]
        return hits[0] if hits else -1

    def where(self, a: dict, s: dict) -> tuple[int, int, int | None]:
        """The card a Lean activation uses: (code, location, sequence)."""
        me = s[s["actor"]]
        k = a["kind"]
        if k in ("activate", "scale"):
            return self.ctx.code(me["hand"][a["idx"]]), HAND, None
        if k in ("activateSet", "activateField"):
            c = me["spellTraps"][a["idx"]]
            at = self.seq_of(c["id"])
            return self.ctx.code(c["name"]), SZONE, at[2] if at else None
        if k == "rise" and not a["grave"]:
            return self.ctx.code(me["hand"][a["idx"]]), HAND, None
        if k == "proc" and a["src"] != "grave":     # a summon procedure from the hand, the Deck or the Extra Deck
            code = self.ctx.code(me[a["src"]][a["idx"]])
            if a["src"] != "deck":
                return code, HAND if a["src"] == "hand" else EXTRA, None
            nth = me["deck"][:a["idx"]].count(me["deck"][a["idx"]])     # the Lean Deck starts at its top
            seqs = sorted((c.seq for c in self.duel.query(SIDE[s["actor"]], DECK) if c.code == code), reverse=True)
            return code, DECK, seqs[nth] if nth < len(seqs) else None
        if k in ("activateGrave", "rise", "proc"):
            # the k-th copy of that card in the Lean GY is the k-th in ygopro's (both put a card that arrives on
            # top): a copy sent there this turn and one that was there when the turn began are not interchangeable
            # (`aux.exccon`, `Card.old`)
            name = me["grave"][a["idx"]]
            code = self.ctx.code(name)
            nth = me["grave"][:a["idx"]].count(name)
            seqs = sorted(c.seq for c in self.duel.query(SIDE[s["actor"]], GRAVE) if c.code == code)
            return code, GRAVE, seqs[nth] if nth < len(seqs) else None
        m = me["monsters"][a["idx"]]
        at = self.seq_of(m["id"])
        # the passcode of the card in that place: Tokens of one name can have several (Scapegoat's Sheep Tokens)
        code = next((c.code for c in self.duel.query(at[0], at[1]) if c.seq == at[2]), None) if at else None
        return code if code is not None else self.ctx.code(m["name"]), MZONE, at[2] if at else None

    def apply(self, a: dict) -> None:
        s = self.s
        p = SIDE[s["actor"]]
        k = a["kind"]
        q = self.q
        if s["window"] == "replay" and q is not None:
            self.replay(a)
            return
        if k == "pass":
            self.check_declined(s)
        if q is None:
            if k == "pass" or self.claim_auto(a, s):
                return      # ygopro finished the duel without asking anybody; the Lean side is still passing
            raise Desync(f"the duel is over in ygopro, the Lean side goes on with {a['repr']}")
        if k == "pass":
            qn, mine = q["name"], q.get("player") == p
            if mine and s["pending"] and self.defer(s, q):
                return
            if qn == "SELECT_CHAIN" and mine and self.compatible(s, q):
                if any(c["forced"] for c in q["chains"]):
                    raise Desync(f"the Lean side passes, ygopro must activate: {describe(self.ctx, q)}")
                self.respond(-1)
            elif qn == "SELECT_EFFECTYN" and mine and s["pending"]:
                self.respond(0)
            elif qn in SELECTIONS and mine and q.get("cancelable") and s["pending"]:
                self.respond(-1)
            # otherwise ygopro asks nothing here (nobody could act), or has gone past this window already
            return
        asked = q["name"] in ("SELECT_CHAIN", "SELECT_EFFECTYN") and q["player"] == p and not self.asks_later(a, s, q)
        if not asked and k in ACTIVATIONS and self.claim_auto(a, s):
            # ygopro has activated it by itself (its activation message comes before the cost and the target) and
            # asks about something after it, perhaps the cost or the target
            self.make_plan(a, s)
            return
        while q is not None and q["name"] == "SELECT_CHAIN" and not any(c["forced"] for c in q["chains"]):
            if s["mainEnd"] and not a.get("mainEnd") and self.compatible(s, q) and \
                    (q["player"] != p or self.timing(q) & TIMING_MAIN_END):
                pass    # an effect that does not need the Main Phase (`State.mainEnd`): activated at the next timing
            elif q["player"] == p and self.compatible(s, q):
                break
            elif q["player"] != p and self.compatible(s, q):
                # the Lean side gives the other player priority first: that player passes in ygopro too
                self.note("priority", f"Lean: {s['actor']} may act first; ygopro asks {SIDE_NAME[q['player']]} "
                          f"first (window {s['window']})")
            elif self.behind(s, q):
                if q["chains"]:
                    self.note("ygopro-only option", f"{describe(self.ctx, q)} at timing {self.timing(q):#x}, "
                              "which the model does not have")
            else:
                break
            self.respond(-1)
            self.advance()
            q = self.q
        if q is None:
            if self.claim_auto(a, s):
                return
            raise Desync(f"the duel is over in ygopro, the Lean side goes on with {a['repr']}")
        qn = q["name"]
        mine = q.get("player") == p
        if k == "choose" and mine and qn in ("ANNOUNCE_NUMBER", "SORT_CARD") and isinstance(a.get("target"), dict) and \
                a["target"]["kind"] == "discard":
            self.answer_sort(a["target"]["hand"])
            return
        if k == "choose" and isinstance(a.get("target"), dict) and a["target"]["kind"] == "discard" and \
                not a["target"]["hand"] and not (qn == "SELECT_CARD" and mine):
            return      # Dark World Dealings: a player who drew nothing discards nothing, ygopro does not ask
        way = None
        if k == "choose" and isinstance(a.get("target"), dict) and a["target"]["kind"] == "altAt":
            # one of several ways to treat the chosen card (`More.either`): the card, and the way as an option
            t, ways = a["target"], s["chain"][0]["ways"]
            legal = [b["target"] for b in s["legal"] if b["kind"] == "choose" and isinstance(b["target"], dict)
                     and b["target"]["kind"] == "altAt"]
            spot = (t["target"]["kind"], t["target"].get("idx"))
            way = {"what": "option", "way": ways[t["mode"] - 1] if t["mode"] <= len(ways) else "none", "refs": [],
                   "any": {ways[b["mode"] - 1] for b in legal},
                   "card": {ways[b["mode"] - 1] for b in legal
                            if (b["target"]["kind"], b["target"].get("idx")) == spot}}
            a = {**a, "target": t["target"]}
        self.make_plan(a, s)
        if way is not None:
            self.plan.append(way)
        if k == "choose":
            t = a.get("target")
            where = s["chain"][0].get("swarm") if s["chain"] else None
            if s["chain"] and s["chain"][0].get("may"):
                # "then you can ..." (`Link.may`): the script asks whether to do it (`Duel.SelectYesNo`, a string of the
                # card itself: a number above the system strings) before selecting the card
                if qn != "SELECT_YESNO" or not mine or q["desc"] < 10000:
                    raise Desync(f"the Lean side chooses whether to do the second half, ygopro asks "
                                 f"{describe(self.ctx, q)}")
                self.respond(0 if t is None else 1)
                if t is None or t["kind"] == "alt":
                    return      # declined, or nothing more to choose (Synchro Creed: drawing)
                self.advance()
                q = self.q
                if not any(i["what"] in ("choice", "discard") for i in self.plan):
                    return      # `advance` has answered the selection (the duel may be over: damage)
                if q is None:
                    raise Desync(f"the duel is over in ygopro, the Lean side goes on with {a['repr']}")
                qn, mine = q["name"], q.get("player") == p
            if isinstance(t, dict) and t["kind"] == "many" and qn == "SELECT_YESNO" and mine and where and \
                    q["desc"] >> 4 in {self.ctx.code(n) for n in s[s["actor"]][where]}:
                # "then you can Special Summon any number of ..." (Giant Germ, Nimble Momonga: `Swarm.opt`): the
                # script asks whether to summon (`Duel.SelectYesNo`, the string of the card itself) before selecting
                # the copies; a monster's trigger has no card on the chain, so the copies left there say which
                self.respond(1 if t["picks"] else 0)
                return
            if qn == "SELECT_OPTION" and mine and self.answer_way(q):
                # the script asks for the way before the card
                self.advance()
                q = self.q
                if q is None:
                    raise Desync(f"the duel is over in ygopro, the Lean side goes on with {a['repr']}")
                if not any(i["what"] == "choice" for i in self.plan):
                    return
                qn, mine = q["name"], q.get("player") == p
            if qn == "SELECT_OPTION" and mine and set(q["options"]) <= {1213, 1214}:
                # Call of the Earthbound (`Redirect.free`): "attack directly" (1213) or "select an attack target"
                # (1214), then the monster
                want = 1213 if isinstance(t, dict) and t["kind"] == "alt" else 1214
                if want not in q["options"]:
                    raise Desync(f"the Lean choice {a['repr']} is not among ygopro's options {q['options']}")
                self.respond(q["options"].index(want))
                if want == 1213:
                    return
                self.advance()
                return
            if qn == "SELECT_POSITION" and mine and self.first_match(q):
                intent = next((i for i in self.plan if i["what"] == "choice"), None)
                if intent is None or intent["refs"][0][1] != q["code"]:
                    raise Desync(f"ygopro takes {self.ctx.name(q['code'])} by itself, the Lean side chooses "
                                 f"{a['repr']}")
                self.plan.remove(intent)
                self.chose_at = self.step_no
                self.answer_position(q)
                return
            if qn not in SELECTIONS and self.first_match_taken(a, s):
                return
            if qn not in SELECTIONS:
                raise Desync(f"the Lean side chooses a card, ygopro asks {describe(self.ctx, q)}")
            if not self.answer_from_plan(q):
                raise Desync(f"the Lean choice {a['repr']} is not among {describe(self.ctx, q)}")
            return
        if k == "trigger":
            code = self.ctx.code(s["pending"][a["idx"]]["name"])
            start = len(self.duel.log)
            if qn == "SELECT_CHAIN" and mine and any(e["code"] == code for e in q["chains"]):
                # of two monsters with the same name (two copies of Number 39: Utopia) the one the Lean side names
                at = self.seq_of(s["pending"][a["idx"]]["mon"])
                same = [i for i, e in enumerate(q["chains"]) if e["code"] == code]
                self.respond(next((i for i in same if at and at[1:] == (q["chains"][i]["at"]["loc"],
                                                                        q["chains"][i]["at"]["seq"])), same[0]))
                self.to_claim = (code, start)
            elif qn == "SELECT_EFFECTYN" and mine and q["code"] == code:
                # the activation this answer makes is this action's: a later copy of the same monster (Hero Kid
                # summoned by Hero Kid) must not take it for one ygopro made by itself
                self.respond(1)
                self.to_claim = (code, start)
            elif not self.claim_auto(a, s):
                raise Desync(f"{a['repr']}: ygopro does not offer it: {describe(self.ctx, q)}")
            return
        if qn == "SELECT_IDLECMD" and mine:
            if k in ("summon", "set"):
                lst, typ = (q["summon"], 0) if k == "summon" else (q["mset"], 3)
                i = self.entry(lst, self.ctx.code(s[s["actor"]]["hand"][a["idx"]]), HAND)
            elif k in ("activate", "activateSet", "ignite", "quick", "scale", "activateGrave",
                       "activateField", "rise"):
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["activate"], code, loc, seq, desc=self.mode_desc(a, s)), 5
            elif k == "changePosition":
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["repos"], code, MZONE, seq), 2
            elif k == "again":      # the Gemini Summon: the Normal Summon of a monster on the field
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["summon"], code, MZONE, seq), 0
            elif k == "extraSummon":
                i, typ = self.entry(q["spsummon"], self.ctx.code(s[s["actor"]]["extra"][a["idx"]]), EXTRA), 1
            elif k == "proc":
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["spsummon"], code, loc, seq), 1
            elif k == "pendulum":
                i, typ = next((j for j, e in enumerate(q["spsummon"]) if e["loc"] == SZONE), -1), 1
            elif k == "toBattle":
                i, typ = (0 if q["to_bp"] else -1), 6
            else:
                i, typ = -1, 0
            if i < 0:
                return self.no_counterpart(a, s, q)
            self.respond_to(a, s, typ if typ in (6, 7) else (i << 16) | typ)
        elif qn == "SELECT_BATTLECMD" and mine:
            if k in ("activate", "activateSet", "quick", "activateGrave", "activateField"):
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["activate"], code, loc, seq, desc=self.mode_desc(a, s)), 0
            elif k == "attack":
                code, loc, seq = self.where(a, s)
                i, typ = self.entry(q["attack"], code, MZONE, seq), 1
            elif k == "toMain2":
                i, typ = (0 if q["to_m2"] else -1), 2
            else:
                i, typ = -1, 0
            if i < 0:
                return self.no_counterpart(a, s, q)
            self.respond_to(a, s, typ if typ == 2 else (i << 16) | typ)
        elif qn == "SELECT_CHAIN" and mine and k in ("activate", "activateSet", "quick", "activateGrave",
                                                     "activateField"):
            code, loc, seq = self.where(a, s)
            i = self.entry(q["chains"], code, loc, seq, at=True, desc=self.mode_desc(a, s))
            if i < 0:
                return self.no_counterpart(a, s, q)
            self.respond_to(a, s, i)
        else:
            return self.no_counterpart(a, s, q)

    def respond_to(self, a: dict, s: dict, v: int) -> None:
        """Answer with the Lean action; an activation it makes is matched to the action."""
        start = len(self.duel.log)
        self.respond(v)
        if a["kind"] in ACTIVATIONS:
            # ygopro announces the activation after its cost and target: `step` claims it after `advance`, which
            # answers those
            self.to_claim = (self.where(a, s)[0], start)

    def no_counterpart(self, a: dict, s: dict, q: dict) -> None:
        if self.claim_auto(a, s):
            return
        raise Desync(f"{a['repr']} by {s['actor']} has no counterpart: ygopro asks {describe(self.ctx, q)}")

    # -- comparing --

    def compare_options(self) -> None:
        """Compare what the acting player may do, where both sides are asking that player."""
        s, q = self.s, self.q
        if q is None or s["resolving"]:
            return
        if s["window"] == "replay":
            return      # `start_replay`; the targets are compared when ygopro offers them (`attack_choices`)
        p = SIDE[s["actor"]]
        lean = lean_option_keys(s)
        if is_open(s):
            if q["name"] not in ("SELECT_IDLECMD", "SELECT_BATTLECMD") or q["player"] != p:
                return
            ygo, _ = ygo_option_keys(self.ctx, q)
        elif s["pending"] and s["pending"][0]["hand"]:
            # ygopro lists the triggers of cards in the hand together with the quick effects (`decline_hand`)
            if q["name"] == "SELECT_CHAIN" and q["player"] != p:
                return      # ygopro asks the other player about quick effects first
            if s["chain"] and self.chain_over():
                return      # ygopro asks about what triggered in the resolution already (`decline_hand`)
            hand = {pd["name"] for pd in s["pending"] if pd["hand"] and pd["who"] == s["actor"]}
            ygo = {("trigger", self.ctx.name(c["code"])) for c in q["chains"] if c["at"]["loc"] == HAND and
                   c["code"] not in self.hand_declined and self.ctx.name(c["code"]) in hand} \
                if q["name"] == "SELECT_CHAIN" else set()
        elif s["pending"]:
            if self.auto_pending(s):
                return      # ygopro has put a mandatory trigger on the chain by itself and asks about chaining to it
            if self.spent_first(s, q):
                return      # the Lean side only skips a trigger that cannot be activated any more
            if q["name"] in ("SELECT_CHAIN", "SELECT_EFFECTYN") and q["player"] == p:
                ygo, _ = ygo_option_keys(self.ctx, q, triggers=True)
            elif q["name"] == "SELECT_CHAIN":
                return
            else:
                ygo = set()
                lean = {k for k in lean if k[0] != "trigger" or
                        any(pd["name"] == k[1] and pd["optional"] for pd in s["pending"])}
        else:
            if q["name"] == "SELECT_CHAIN" and q["player"] == p and self.compatible(s, q):
                ygo, _ = ygo_option_keys(self.ctx, q)
                ygo -= {("activate", self.ctx.name(c), "hand") for c in self.hand_declined}
            elif q["name"] == "SELECT_CHAIN" or q["name"] in SELECTIONS or q["name"] == "SELECT_POSITION":
                return      # ygopro asks the other player first, at another timing, or is resolving already
            else:
                ygo = set()
                if not any(b["kind"] == "pass" for b in s["legal"]):
                    # a mandatory quick effect (Doomcaliber Knight), which ygopro activates by itself
                    lean = set()
        for key in sorted(lean - ygo):
            self.note("lean-only option", f"{key} (window {s['window']})")
        for key in sorted(ygo - lean):
            self.note("ygopro-only option", f"{key} (window {s['window']})")

    def compare_field(self) -> None:
        lean = lean_view(self.s)
        ygo = ygo_view(self.ctx, self.duel)
        for side in SIDE:
            for key in lean[side]:
                a, b = lean[side][key], ygo[side][key]
                if a == b:
                    continue
                if key == "deck" and sorted(a) == sorted(b):
                    self.note("deck order", f"{side}: Lean {a}, ygopro {b}")
                elif self.on_chain:
                    # a link targets a set Spell/Trap Card that is then activated on the chain: the model takes it off
                    # the field at once (the target is gone), ygopro keeps it there until the chain is over and the
                    # earlier link destroys it (Expendable Dai then draws; see README.md, a known simplification)
                    self.note("on the chain", f"{self.on_chain} is targeted and then activated on the chain, "
                              f"which the model takes off the field: {side} {key}: Lean {a}, ygopro {b}")
                    raise Desync(f"the field differs ({side} {key}): the target was activated on the chain")
                elif key == "grave" and Counter(b) - Counter(a) and set(Counter(b) - Counter(a)) <= self.activated:
                    # a later link destroys a Spell/Trap Card that stays on the field while it is being activated
                    # (Malice Dispersion chained to Gravity Bind): the same simplification, with no target
                    gone = "、".join(sorted((Counter(b) - Counter(a)).elements()))
                    self.note("on the chain", f"{gone} is activated on the chain and destroyed by a later link, "
                              f"which the model takes off the field: {side} {key}: Lean {a}, ygopro {b}")
                    raise Desync(f"the field differs ({side} {key}): a card activated on the chain was destroyed")
                else:
                    self.note("field", f"{side} {key}: Lean {a}, ygopro {b}")
                    raise Desync(f"the field differs ({side} {key})")

    def first_half(self, q: dict) -> int | None:
        """ygopro asks for one of the two targets of a `Target.duo`: the place of the first one among those offered."""
        if q["name"] != "SELECT_CARD" or q["max"] != 1 or len(q["cards"]) != 2:
            return None
        for refs in self.duos:
            if len(refs) == 2:
                at = [next((i for i, c in enumerate(q["cards"]) if self.matches(r, c)), None) for r in refs]
                if None not in at and at[0] != at[1]:
                    return at[0]
        return None

    def at_rest(self) -> None:
        """Both sides should be at rest now: compare the field."""
        s = self.s
        self.hand_declined = set()
        q = self.q
        while q is not None and (q["name"] in ("SELECT_CHAIN", "SELECT_EFFECTYN") or self.replay_question() or
                                 self.first_half(q) is not None):
            if self.first_half(q) is not None:
                # either target can be the first one: the script asks at resolution which of them it is (Trickstar
                # Bouquet), the Lean action has named it (`Target.duo`)
                self.respond([1, self.first_half(q)])
                self.advance()
                q = self.q
                continue
            if self.replay_question():
                self.note("replay", "ygopro offers a replay, in the model the attack is over")
                self.respond(0)
                self.advance()
                q = self.q
                continue
            # ygopro offers something where the Lean side is at rest
            if q["name"] == "SELECT_CHAIN" and any(c["forced"] for c in q["chains"]):
                self.note("ygopro-only option", f"{describe(self.ctx, q)} (Lean: at rest)")
                raise Desync("ygopro must activate an effect the model does not have")
            keys, _ = ygo_option_keys(self.ctx, q)
            if q["name"] == "SELECT_CHAIN" and q["player"] == 0 and keys <= lean_option_keys(s):
                pass    # the turn player's chance after something happened: the Lean side's open state offers it too
            elif q["name"] == "SELECT_CHAIN" and q["player"] == 1 and self.timing(q) & TIMING_CHAIN_END:
                self.note("ygopro-only option", f"{describe(self.ctx, q)}: the opponent may act after a chain "
                          "resolves (Lean: only the turn player acts in the open state)")
            else:
                self.note("ygopro-only option", f"{describe(self.ctx, q)} (Lean: at rest)")
            self.respond(-1 if q["name"] == "SELECT_CHAIN" else 0)
            self.advance()
            q = self.q
        if q is None:
            if self.duel.ended and self.duel.ended["player"] == 0 and not s["wins"]:
                self.note("result", "ygopro: the turn player won; Lean: not yet")
            return
        if q["name"] not in ("SELECT_IDLECMD", "SELECT_BATTLECMD"):
            if self.on_chain:
                # as in `compare_field`: the earlier link does destroy the card activated on the chain in ygopro, and
                # its effect goes on with a question (Dust Tornado: Set a card from the hand?)
                self.note("on the chain", f"{self.on_chain} is targeted and then activated on the chain, which the "
                          f"model takes off the field: ygopro asks {describe(self.ctx, q)}")
                raise Desync("the target was activated on the chain")
            raise Desync(f"Lean is at rest, ygopro asks {describe(self.ctx, q)}")
        self.compare_field()
        self.rest_mark = len(self.duel.log)

    def step(self, a: dict, after: dict) -> None:
        """Take Lean action `a` (from state `self.s`), whose result on the Lean side is `after`."""
        self.step_no += 1
        self.marks.append(len(self.duel.log))
        self.trail.append(f"{self.s['actor']}: {a['repr']}")
        if self.verbose:
            print(f"  [{self.step_no}] {self.s['actor']}: {a['repr']}   (ygopro: {describe(self.ctx, self.q)})")
        self.skip_unmodeled()
        if self.s["window"] == "replay":
            self.start_replay()
        self.compare_options()
        if not self.s["chain"]:
            self.chain_targets, self.on_chain, self.activated = {}, None, set()
        if a["kind"] == "activateSet":
            c = self.s[self.s["actor"]]["spellTraps"][a["idx"]]
            self.activated.add(c["name"])
            if c["id"] in self.chain_targets:
                self.on_chain = c["name"]
        if after["chain"] and not self.s["chain"]:
            # the window the chain is built in (`State.mainEnd` goes back to the Main Phase)
            self.chain_window = after["window"] if a.get("mainEnd") else self.s["window"]
        first = bool(after["chain"]) and not self.s["chain"]
        if not self.s["pending"]:
            self.deferred = set()
        claimed = set(self.claimed)
        self.risen = [x["rise"] for x in self.s["chain"] if x.get("rise")]
        self.apply(a)
        if len(after["pending"]) > len(self.s["pending"]):
            # the same card can trigger again on something else
            self.hand_declined -= {self.ctx.code(pd["name"]) for pd in after["pending"] if pd["hand"]}
        self.s = after
        self.advance()
        if self.to_claim:
            self.claim_own(*self.to_claim)
            self.to_claim = None
        unasked = next((i for i in self.plan if "way" in i), None)
        if unasked is not None:
            self.plan.remove(unasked)
            if len(unasked["card"]) > 1:
                self.note("way", f"ygopro treats the card without asking, the Lean side allows the ways "
                                 f"{sorted(unasked['card'])}")
        if first:
            self.chain_start = min(self.claimed - claimed, default=None)
        if self.with_effect and not self.asked_with:
            raise Desync(f"{a['repr']}: ygopro activates the card without asking whether to use its effect")
        self.with_effect = False
        self.refresh_ids()
        if after["wins"]:
            if self.q is not None:
                self.note("result", f"Lean: the turn player has won; ygopro goes on: {describe(self.ctx, self.q)}")
                raise Desync("the result differs")
            if self.winner() != 0:
                self.note("result", f"Lean: the turn player has won; ygopro: the winner is {self.winner()}")
                raise Desync("the result differs")
            return
        if self.q is None:
            return          # ygopro is over; `finish` checks that the Lean side gets there too
        if is_open(after):
            self.at_rest()

    def check_illegal(self, a: dict) -> str:
        """The Lean side forbids action `a` here: ygopro should not allow it either."""
        self.step_no += 1
        self.trail.append(f"{self.s['actor']}: {a['repr']} (illegal in Lean)")
        if self.verbose:
            print(f"  [{self.step_no}] {self.s['actor']}: {a['repr']} -- illegal in Lean "
                  f"(ygopro: {describe(self.ctx, self.q)})")
        if self.s["window"] == "replay":
            self.start_replay()
        q = self.q
        p = SIDE[self.s["actor"]]
        if self.s["window"] == "replay" and a["kind"] == "pass" and q and not self.replay_question():
            return "illegal on both sides (this monster must attack: ygopro asks for a target at once)"
        if a["kind"] == "pass" and not self.replay_question() and \
                not (q and q.get("player") == p and q["name"] in ("SELECT_CHAIN", "SELECT_EFFECTYN")):
            return "illegal in Lean, inconclusive in ygopro (no question to pass on)"
        same = next((b for b in self.s["legal"] if reordered(a, b)), None)
        if same:
            # the model lists each set of targets once (equal conditions in increasing order, `ascSame`); ygopro
            # takes the targets as a set
            return f"illegal on both sides (the same targets as {one_line(same['repr'])}, in another order)"
        t = a.get("target")
        if a["kind"] == "choose" and isinstance(t, dict) and t["kind"] == "discard" and q and \
                q["name"] == "ANNOUNCE_NUMBER":
            # Big Eye: the model always sorts as many cards as it can, fewer cards are the order that leaves the rest
            legal = [b["target"]["hand"] for b in self.s["legal"] if isinstance(b.get("target"), dict) and
                     b["target"]["kind"] == "discard"]
            if any(len(x) > len(t["hand"]) and x == t["hand"] + list(range(len(t["hand"]), len(x))) for x in legal):
                return "illegal on both sides (the same order as one of all the cards, which the model lists)"
        if a["kind"] == "trigger" and a.get("costKind") in ("self", "exile") and a["cost"] != [a["payer"]]:
            # a trigger effect that Tributes or banishes its own monster (X-Saber Uruz): ygopro does so without asking
            return "illegal on both sides (the cost is the monster itself, the Lean action names something else)"
        if a["kind"] == "trigger" and 0 < a["idx"] < len(self.s["pending"]) and self.auto_pending(self.s) and \
                not self.s["pending"][0]["optional"] and self.s["pending"][a["idx"]]["optional"]:
            return "illegal on both sides (the mandatory effect goes first: ygopro has activated it by itself)"
        start = len(self.duel.log)
        claimed = len(self.claimed)
        self.with_effect = self.asked_with = False
        try:
            code = self.where(a, self.s)[0] if a["kind"] in ("activate", "activateSet", "ignite", "quick",
                                                             "activateGrave", "activateField", "rise") else None
        except (IndexError, KeyError):
            code = None
        self.position_asked = False
        self.checking_illegal, self.cost_refused, self.partial_target = True, None, False
        # nobody could chain to the Chain Links, so ygopro has resolved them without asking; the Lean side is still
        # waiting for the players to pass
        links = [m["name"] for m in self.duel.log if m["name"] in ("CHAINING", "CHAIN_END")]
        resolved = bool(self.s["chain"]) and bool(links) and links[-1] == "CHAIN_END"
        try:
            self.apply(a)
            self.advance()
        except Desync as e:
            # a long Lean action (several targets) prints over several lines
            return f"illegal on both sides ({one_line(str(e))})"
        except (IndexError, KeyError):
            return "illegal on both sides (the action names a card that is not there)"
        finally:
            self.checking_illegal = False
        if self.cost_refused and self.q and self.q["name"] in SELECTIONS:
            return f"illegal on both sides ({self.cost_refused})"
        if any(i["refs"] for i in self.plan) and self.q and self.q["name"] in SELECTIONS:
            return "illegal on both sides (ygopro does not offer the card the Lean action names)"
        if a["kind"] == "extraSummon" and any(i["what"] == "materials" and i["refs"] for i in self.plan):
            return "illegal on both sides (ygopro takes fewer materials than the Lean action names)"
        if any(i["what"] == "materials (fusion)" and i["refs"] for i in self.plan):
            return "illegal on both sides (ygopro takes fewer Fusion Materials than the Lean action names)"
        if any(i["what"] == "materials (ritual)" and i["refs"] for i in self.plan):
            # Gishki Photomirror (`Rite.toll`): the Ritual Summon takes no monsters
            return "illegal on both sides (ygopro Tributes fewer monsters than the Lean action names)"
        if isinstance(a.get("target"), dict) and a["target"]["kind"] == "fusion" and self.q and \
                self.q["name"] in SELECTIONS and self.q.get("player") == p and \
                not any(m["name"] == "SPSUMMONING" for m in self.duel.log[start:]):
            return "illegal on both sides (ygopro wants more Fusion Materials than the Lean action names)"
        if self.partial_target and any(i["what"] == "target" and i["refs"] for i in self.plan):
            # several targets in one selection (Twin Twisters): ygopro took the ones it offers, never the rest
            return "illegal on both sides (ygopro does not offer every card the Lean action names as a target)"
        if self.with_effect and not self.asked_with:
            return "illegal on both sides (ygopro activates the Set card, without its effect)"
        chained = len(self.claimed) > claimed or code is not None and any(
            m["name"] == "CHAINING" and m["code"] == code for m in self.duel.log[start:])
        if chained and any(i["what"] == "target" and i["refs"] for i in self.plan):
            # ygopro has activated the card and never asked for the target: a trigger whose script returns true for
            # chk==0 (Shadow Tamer) activates with no target when nothing qualifies, which the model does not do
            # (`State.canTrigger`; see README.md); an effect chosen from several (`Card.alt`) that takes no target
            # (Poison of the Old Man) has no target in ygopro either. Neither side takes this target.
            return "illegal on both sides (ygopro never offers the target; it activates the effect without one)"
        aimed = [(x["con"], x["loc"], x["seq"]) for m in self.duel.log[start:] if m["name"] == "BECOME_TARGET"
                 for x in m["targets"]]
        if aimed and any(i["what"] == "target" and any(r[0] == "at" and r[1:] not in aimed for r in i["refs"])
                         for i in self.plan):
            # an effect with a fixed target (VWXYZ-Dragon Catapult Cannon: the attack target): ygopro sets it itself,
            # and the Lean action names another card
            return "illegal on both sides (ygopro targets another card without asking)"
        if (a.get("sentIds") == [] or a.get("pick") == []) and self.q and self.q.get("player") == p and \
                self.q["name"] in ("SELECT_CARD", "SELECT_UNSELECT_CARD") and self.q["min"] > 0:
            # `Cost.sendST` or `Cost.pick` with no card (Emergency Provisions; one at a time: Gungnir, Dragon of the Ice
            # Barrier): ygopro asks for the cards and wants at least one
            return f"illegal on both sides (ygopro wants at least {self.q['min']} cards, the Lean action names none)"
        if self.picking and self.q and self.q["name"] == "SELECT_UNSELECT_CARD" and self.q.get("player") == p and \
                not self.q["finishable"]:
            # cards chosen one at a time (`Group.SelectSubGroup`: Krawler Axon summons exactly 2 monsters with different
            # names): ygopro has taken those of the Lean action and still wants more
            return "illegal on both sides (ygopro wants more cards than the Lean action names)"
        if a.get("pick") and self.q and self.q["name"] in SELECTIONS and self.q.get("player") == p and \
                not any(m["name"] in ("CHAINED", "SPSUMMONING") for m in self.duel.log[start:]):
            # `Cost.pick` with too few cards: ygopro, which asks for them one at a time (Brotherhood of the Fire Fist -
            # Buffalo), still wants another one before the activation is complete (MSG_CHAINED), or before the monster
            # is Special Summoned by its procedure (MSG_SPSUMMONING: Gate Guardian)
            return "illegal on both sides (ygopro wants more cards for the cost than the Lean action names)"
        if a.get("pickAll") and len(a["pick"]) != len(self.s[self.s["actor"]]["monsters"]):
            return "illegal on both sides (ygopro Tributes all monsters of the player without asking)"
        if a["kind"] == "proc" and not a["cost"] and a["costKind"] != "none" and self.q and \
                self.q["name"] in SELECTIONS and self.q.get("player") == p and \
                not any(m["name"] == "SPSUMMONING" for m in self.duel.log[start:]):
            # a summon procedure with no card for its cost (Dark Grepher): ygopro still asks for the card
            return "illegal on both sides (ygopro wants more cards for the cost than the Lean action names)"
        if not a.get("pickAll") and any(i["what"] == "pick cost" and i["refs"] for i in self.plan) or \
                a["kind"] == "proc" and any(i["what"] in ("hand cost", "GY cost", "tribute cost") and i["refs"]
                                            for i in self.plan):
            return "illegal on both sides (ygopro takes fewer cards for the cost than the Lean action names)"
        paid = a.get("cost") or a.get("tributes") or a.get("mats") or a.get("discard") or []
        if chained and any(i["what"] in ("hand cost", "tribute cost") and 0 < len(i["refs"]) < len(paid)
                           for i in self.plan):
            # more cards than the cost takes (Gem-Knight Ruby, Star Seraph Sword): ygopro has activated
            # the effect with only some of them
            return "illegal on both sides (ygopro takes fewer cards for the cost than the Lean action names)"
        if a["kind"] == "trigger" and any(i["what"] == "detach cost" and 0 < len(i["refs"]) < len(a["cost"])
                                          for i in self.plan):
            # more Xyz Materials than the cost of the trigger effect (Grenosaurus): ygopro has taken only some of them
            return "illegal on both sides (ygopro takes fewer cards for the cost than the Lean action names)"
        if not paid and (a["kind"] in ("rise", "activateField", "activateGrave", "trigger", "ignite", "quick") and
                         a["costKind"] != "none" or a.get("tributeCost") and not a.get("sentIds")) and \
                self.q and self.q["name"] == "SELECT_CARD" and self.q.get("player") == p and self.q["min"] > 0:
            # `Action.rise`, `Action.activateField`, `Action.activateGrave`, `Action.trigger`, `Action.ignite` with no
            # card for its cost (Galaxy Soldier; Number 56: Gold Rat, which detaches one of its two materials), a Spell
            # or Trap whose cost is a Tribute (Barrier Wave): ygopro asks for the cards
            return f"illegal on both sides (ygopro wants at least {self.q['min']} cards, the Lean action names none)"
        t = a.get("target")
        if isinstance(t, dict) and (t.get("kind") == "graves" and not (t["mine"] or t["opp"]) or
                                    t.get("kind") == "cards" and not t["spots"] or
                                    t.get("kind") == "duo" and not all(h["spots"] or h["mine"] or h["opp"]
                                                                       for h in t["halves"])) and self.q and \
                self.q["name"] == "SELECT_CARD" and self.q.get("player") == p and self.q["min"] > 0:
            # `Target.graves`, `Target.cards`, a half of `Target.duo` with no card: ygopro asks for the targets and
            # wants at least one
            return f"illegal on both sides (ygopro wants at least {self.q['min']} targets, the Lean action names none)"
        if isinstance(t, dict) and t.get("kind") == "cards" and self.q and self.q["name"] == "SELECT_CARD" and \
                self.q.get("player") == p and self.q["min"] > 0 and \
                not any(m["name"] == "CHAINED" for m in self.duel.log[start:]):
            # `Target.cards` with too few cards: ygopro has taken them and asks for the next target before the
            # activation is complete (Mektimed Blast: 1 "Meklord" monster, then 1 card the opponent controls)
            return "illegal on both sides (ygopro wants more targets than the Lean action names)"
        if isinstance(t, dict) and t.get("kind") == "many" and not self.position_asked:
            # copies summoned in a fixed position (Giant Germ in Attack Position, Nimble Momonga face-down): ygopro
            # asks no position, so a Lean action that wants the other one has no counterpart
            fixed = {bool(m["to"]["pos"] & 0xC) for m in self.duel.log[start:]
                     if m["name"] == "MOVE" and m["to"]["loc"] == MZONE}
            if len(fixed) == 1 and any(x["defense"] not in fixed for x in t["picks"]):
                return (f"illegal on both sides (ygopro summons them in "
                        f"{'Defense' if fixed.pop() else 'Attack'} Position without asking)")
        if isinstance(t, dict) and t.get("defense") is False and not self.position_asked and any(
                m["name"] == "MOVE" and m["to"]["loc"] == MZONE and m["to"]["pos"] & 0xC
                for m in self.duel.log[start:]):
            return "illegal on both sides (ygopro summons it in Defense Position without asking)"
        if isinstance(t, dict) and t.get("defense") is True and not self.position_asked and any(
                m["name"] == "MOVE" and m["to"]["loc"] == MZONE and not m["to"]["pos"] & 0xC
                for m in self.duel.log[start:]):
            # the other way round: Mystic Potato summons from the Deck with `POS_FACEUP_ATTACK` and asks no position
            return "illegal on both sides (ygopro summons it in Attack Position without asking)"
        if a["kind"] == "trigger" and a.get("defense"):
            # a monster that Special Summons itself in Defense Position (`Pend.lies`): ygopro asks for the position when
            # the chain resolves, or not at all (Speedroid Menko only in Attack Position)
            for _ in range(20):
                if self.position_asked or not self.q or self.q["name"] != "SELECT_CHAIN" or \
                        any(c["forced"] for c in self.q["chains"]):
                    break
                self.respond(-1)
                self.advance()
            moved = [m for m in self.duel.log[start:] if m["name"] == "MOVE" and m["to"]["loc"] == MZONE]
            if moved and not self.position_asked:
                return (f"illegal on both sides (ygopro summons it in "
                        f"{'Defense' if moved[-1]['to']['pos'] & 0xC else 'Attack'} Position without asking)")
        if a["kind"] == "proc" and not self.position_asked:
            # a summon procedure with a fixed position (`SPSUM_PARAM`: Chronomaly Moai only in Defense Position,
            # Ancient Gear only in Attack Position) asks for no position: the Lean action in the other position
            # has no counterpart
            moved = [m for m in self.duel.log[start:] if m["name"] == "MOVE" and m["to"]["loc"] == MZONE]
            if moved and bool(moved[-1]["to"]["pos"] & 0xC) != a["defense"]:
                return (f"illegal on both sides (ygopro summons it in "
                        f"{'Defense' if moved[-1]['to']['pos'] & 0xC else 'Attack'} Position without asking)")
        if t is None and self.q and self.q["name"] in SELECTIONS and self.q.get("player") == p and any(
                b["kind"] == a["kind"] and b.get("idx") == a.get("idx") and b.get("target") is not None
                for b in self.s["legal"]):
            # the model names the target in the activation (`Action.trigger i (some t)`); ygopro activates first
            # and asks for the target after it (Panzer Dragon): an activation with no target has no counterpart
            return "illegal on both sides (the effect takes a target: ygopro asks for it after activating)"
        unasked = next((i for i in self.plan if "way" in i), None)
        if unasked is not None:
            # `More.either`: only one way is possible for this card, ygopro takes it without asking
            done = {{HAND: "add", GRAVE: "send", MZONE: "call"}.get(m["to"]["loc"]) for m in self.duel.log[start:]
                    if m["name"] == "MOVE"}
            if unasked["way"] not in done:
                return "illegal on both sides (ygopro treats the card in the only possible way without asking)"
        if a["kind"] == "attack" and a["target"] is not None:
            # a monster that can only attack directly (Inaba White Rabbit, EFFECT_CANNOT_SELECT_BATTLE_TARGET on every
            # monster): ygopro takes the attack and never asks for a target; MSG_ATTACK names no target
            hits = [m for m in self.duel.log[start:] if m["name"] == "ATTACK"]
            if hits and not any(hits[0]["raw"][4:]):
                return "illegal on both sides (ygopro attacks directly without asking for a target)"
        if resolved:
            return "illegal in Lean, inconclusive in ygopro (it has resolved the chain already without asking)"
        if any(i["what"] == "tributes" for i in self.plan):
            # Charging Gaia the Fierce Knight with 1 monster: ygopro summons it without asking for tributes
            return "illegal on both sides (ygopro asks for no tributes, the Lean action names some)"
        self.note("lean-only rule", f"Lean forbids {a['repr']}; ygopro allows it")
        return "illegal in Lean only"

    def winner(self) -> int | None:
        return self.duel.ended["player"] if self.duel.ended else None

    def finish(self) -> None:
        """The line is over: the results must agree. A line that only checks the state halfway (`(s.run line).map
        ...`) can stop before the attack's damage, which ygopro deals by itself when nobody has a choice: the Lean
        side then goes on passing (on its own copy) and has to win that way."""
        if self.s["lost"]:
            # both players at 0 life points at once (Tremendous Fire): a draw, winner 2; `State.wins` is false too
            want = 2 if self.s["opp"]["lp"] == 0 else 1
            if self.q is not None or self.winner() != want:
                self.note("result", "Lean: the turn player has lost; ygopro: " +
                          (f"goes on: {describe(self.ctx, self.q)}" if self.q else f"the winner is {self.winner()}"))
            return
        if self.q is not None or self.s["wins"]:
            return
        if self.winner() == 1:
            self.note("result", "ygopro: the turn player has lost; Lean: the turn player has not lost")
            return
        s, k = self.s, 0
        while not s["wins"] and k < 20 and any(a["kind"] == "pass" for a in s["legal"]):
            s = self.ctx.lean.step(next(j for j, a in enumerate(s["legal"]) if a["kind"] == "pass"))
            k += 1
        if not s["wins"]:
            self.note("result", f"ygopro: the duel is over (winner {self.winner()}); Lean: the turn player has not won"
                      f"{f' (not after {k} more passes either)' if k else ''}")

    def close(self) -> None:
        self.duel.close()


# ---------------------------------------------------------------------------------------------------------------

def reordered(a: dict, b: dict) -> bool:
    """Are `a` and `b` the same activation with the same several targets (`Target.cards`, `Target.graves`, a half of
    `Target.duo`) in another order?"""
    ta, tb = a.get("target"), b.get("target")
    if isinstance(ta, dict) and isinstance(tb, dict) and ta.get("kind") == tb.get("kind") == "many":
        # copies summoned from the Deck or the hand (`Target.many`): the model takes the numbers in increasing order
        picks = lambda t: sorted((x["idx"], x["defense"]) for x in t["picks"])
        return a["kind"] == b["kind"] and ta["picks"] != tb["picks"] and picks(ta) == picks(tb)
    keys = ("kind", "idx", "discard")
    if isinstance(ta, dict) and isinstance(tb, dict) and ta.get("kind") == tb.get("kind") == "graves":
        gys = lambda t: (sorted(t["mine"]), sorted(t["opp"]))
        return ta != tb and gys(ta) == gys(tb) and all(a.get(k) == b.get(k) for k in keys)
    if isinstance(ta, dict) and isinstance(tb, dict) and ta.get("kind") == tb.get("kind") == "duo":
        half = lambda h: (sorted((x["side"], x["monster"], x["idx"]) for x in h["spots"]), sorted(h["mine"]),
                          sorted(h["opp"]), h["zone"])
        # the two halves the other way round (Mystic Box: the opponent's monster is the first target, the player's own
        # the second): `make_plan` gives each question of ygopro the half that it offers
        one, other = [half(h) for h in ta["halves"]], [half(h) for h in tb["halves"]]
        return ta != tb and other in (one, one[::-1]) and all(a.get(k) == b.get(k) for k in keys)
    if not (isinstance(ta, dict) and isinstance(tb, dict) and ta.get("kind") == tb.get("kind") == "cards"):
        return False
    spots = lambda t: sorted((x["side"], x["monster"], x["idx"]) for x in t["spots"])
    return ta["spots"] != tb["spots"] and spots(ta) == spots(tb) and all(a.get(k) == b.get(k) for k in keys)


def one_line(s: str) -> str:
    return " ".join(s.split())


def run_line(ctx: Context, i: int, name: str, verbose: bool) -> tuple[list[Finding], str]:
    state, line = ctx.lean.load(i)
    try:
        r = Run(ctx, name, state, verbose)
    except Unsupported as e:
        return [], f"skipped: {e}"
    except Desync as e:
        return [Finding("setup", str(e), name, 0)], "setup failed"
    status = "ok"
    try:
        r.compare_field()
        for j, a in enumerate(line):
            # the same action as listed in the state, which also says what the numbers of a cost mean ("tributeCost")
            a = next((b for b in r.s["legal"] if b["repr"] == a["repr"]), a)
            try:
                after = ctx.lean.line(j)
            except LeanError as e:
                if str(e) != "illegal":
                    raise
                # an illegal action is not among the legal ones: the Lean side writes it for this state instead
                # (what the numbers of a summon procedure's cost mean, "costKind")
                status = r.check_illegal(e.action or a)
                break
            r.step(a, after)
        else:
            r.finish()
    except Desync as e:
        status = f"stopped at step {r.step_no}: {e}"
        if not any(f.kind in ("field", "result", "on the chain") for f in r.findings):
            r.note("desync", str(e))
    finally:
        r.close()
    return r.findings, status


def run_random(ctx: Context, i: int, name: str, rng: random.Random, steps: int,
               verbose: bool) -> tuple[list[Finding], str]:
    state, _ = ctx.lean.load(i)
    try:
        r = Run(ctx, name, state, verbose)
    except (Unsupported, Desync) as e:
        return [], f"skipped: {e}"
    status = "ok"
    try:
        for _ in range(steps):
            legal = r.s["legal"]
            if not legal or r.s["wins"]:
                break
            k = rng.randrange(len(legal))
            a = legal[k]
            after = ctx.lean.step(k)
            r.step(a, after)
        r.finish()
    except Desync as e:
        status = f"stopped at step {r.step_no}: {e}"
        if not any(f.kind in ("field", "result", "on the chain") for f in r.findings):
            r.note("desync", str(e))
    finally:
        r.close()
    return r.findings, status


def run_actions(ctx: Context, i: int, name: str, actions: list[str], verbose: bool) -> tuple[list[Finding], str]:
    """Replay a playout given by its actions (as the trails of the findings print them: `mine: YuGiOh.Action...`
    or just `YuGiOh.Action...`)."""
    state, _ = ctx.lean.load(i)
    try:
        r = Run(ctx, name, state, verbose)
    except (Unsupported, Desync) as e:
        return [], f"skipped: {e}"
    status = "ok"
    try:
        for want in actions:
            want = want.split(": ", 1)[-1].removesuffix(" (illegal in Lean)").strip()
            legal = r.s["legal"]
            k = next((j for j, a in enumerate(legal) if a["repr"] == want), None)
            if k is None:
                status = f"stopped: {want} is not legal in Lean"
                break
            after = ctx.lean.step(k)
            r.step(legal[k], after)
        else:
            r.finish()
    except Desync as e:
        status = f"stopped at step {r.step_no}: {e}"
        if not any(f.kind in ("field", "result", "on the chain") for f in r.findings):
            r.note("desync", str(e))
    finally:
        r.close()
    return r.findings, status


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--case", action="append", help="only cases whose name starts with this (repeatable)")
    ap.add_argument("--random", type=int, default=0, help="random playouts per case")
    ap.add_argument("--steps", type=int, default=60, help="the longest random playout")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--json", help="write every finding to this file")
    ap.add_argument("--play", nargs="+", metavar="ACTION",
                    help="replay these actions (as findings print them) from the first case --case picks")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    ctx = Context()
    cases = ctx.lean.cases()
    all_findings: list[Finding] = []
    statuses = Counter()
    for i, c in enumerate(cases):
        if args.case and not any(c["name"].startswith(x) for x in args.case):
            continue
        # every case has its own random numbers: adding cases does not change the playouts of the others
        rng = random.Random(f"{args.seed} {c['name']}")
        runs = []
        if args.play:
            runs.append(("play", lambda: run_actions(ctx, i, c["name"], args.play, args.verbose)))
        elif c["hasLine"]:
            runs.append(("line", lambda: run_line(ctx, i, c["name"], args.verbose)))
        for k in range(args.random):
            runs.append((f"random {k}", lambda: run_random(ctx, i, c["name"], rng, args.steps, args.verbose)))
        for label, f in runs:
            if args.verbose:
                print(f"== {c['name']} ({label})")
            try:
                found, status = f()
            except LeanError as e:
                found, status = [Finding("lean", str(e), c["name"])], "lean error"
            statuses[status.split(":")[0]] += 1
            all_findings += found
            if args.verbose or (label in ("line", "play") and status != "ok"):
                print(f"{c['name']} ({label}): {status}" + (f", {len(found)} findings" if found else ""))
        if args.play:
            break
    ctx.lean.close()

    print()
    print("runs:", dict(statuses))
    groups: dict[tuple[str, str], list[Finding]] = {}
    for f in all_findings:
        groups.setdefault((f.kind, f.detail), []).append(f)
    print(f"{len(all_findings)} findings, {len(groups)} distinct")
    for (kind, detail), fs in sorted(groups.items(), key=lambda kv: (kv[0][0], -len(kv[1]))):
        cases_hit = sorted({f.case for f in fs})
        print(f"- [{kind}] {detail}  x{len(fs)}  ({', '.join(cases_hit[:4])}{', ...' if len(cases_hit) > 4 else ''})")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fp:
            json.dump([f.__dict__ for f in all_findings], fp, ensure_ascii=False, indent=1)


if __name__ == "__main__":
    sys.exit(main())

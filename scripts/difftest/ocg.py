"""A thin driver for ygopro-core (the engine built by setup.sh): set up a position, run the engine until it asks a
player something, answer, and read the field.

Message and response formats follow ygopro-core's playerop.cpp (what the engine writes and reads) and
ygopro's gframe/single_mode.cpp (the length of every message)."""

from __future__ import annotations

import ctypes
import os
import sqlite3
import struct
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VENDOR = ROOT / ".difftest"

# common.h
LOCATION_DECK, LOCATION_HAND, LOCATION_MZONE, LOCATION_SZONE = 0x01, 0x02, 0x04, 0x08
LOCATION_GRAVE, LOCATION_REMOVED, LOCATION_EXTRA, LOCATION_OVERLAY = 0x10, 0x20, 0x40, 0x80
POS_FACEUP_ATTACK, POS_FACEDOWN_ATTACK, POS_FACEUP_DEFENSE, POS_FACEDOWN_DEFENSE = 0x1, 0x2, 0x4, 0x8
POS_FACEUP, POS_FACEDOWN = 0x5, 0xA
TYPE_MONSTER, TYPE_SPELL, TYPE_TRAP, TYPE_LINK, TYPE_FIELD = 0x1, 0x2, 0x4, 0x4000000, 0x80000
TYPE_FUSION, TYPE_SYNCHRO, TYPE_XYZ, TYPE_TOKEN = 0x40, 0x2000, 0x800000, 0x4000
ARTWORK_OFFSET = 20  # alternative artworks have passcodes less than 20 away from the main one
QUERY_CODE, QUERY_POSITION, QUERY_LEVEL, QUERY_ATTACK, QUERY_DEFENSE = 0x1, 0x2, 0x10, 0x100, 0x200
QUERY_OVERLAY_CARD, QUERY_EQUIP_CARD, QUERY_STATUS = 0x10000, 0x4000, 0x80000
DUEL_ATTACK_FIRST_TURN, DUEL_PSEUDO_SHUFFLE = 0x02, 0x10
PROCESSOR_BUFFER_LEN, PROCESSOR_WAITING, PROCESSOR_END = 0x0FFFFFFF, 0x10000000, 0x20000000
PHASES = {0x01: "draw", 0x02: "standby", 0x04: "main1", 0x08: "battle_start", 0x10: "battle_step",
          0x20: "damage", 0x40: "damage_cal", 0x80: "battle", 0x100: "main2", 0x200: "end"}

MSG = dict(RETRY=1, HINT=2, WIN=5, SELECT_BATTLECMD=10, SELECT_IDLECMD=11, SELECT_EFFECTYN=12, SELECT_YESNO=13,
           SELECT_OPTION=14, SELECT_CARD=15, SELECT_CHAIN=16, SELECT_PLACE=18, SELECT_POSITION=19,
           SELECT_TRIBUTE=20, SELECT_COUNTER=22, SELECT_SUM=23, SELECT_DISFIELD=24, SORT_CARD=25,
           SELECT_UNSELECT_CARD=26, CONFIRM_DECKTOP=30, CONFIRM_CARDS=31, SHUFFLE_DECK=32, SHUFFLE_HAND=33,
           REFRESH_DECK=34, SWAP_GRAVE_DECK=35, SHUFFLE_SET_CARD=36, REVERSE_DECK=37, DECK_TOP=38,
           SHUFFLE_EXTRA=39, NEW_TURN=40, NEW_PHASE=41, CONFIRM_EXTRATOP=42, MOVE=50, POS_CHANGE=53, SET=54,
           SWAP=55, FIELD_DISABLED=56, SUMMONING=60, SUMMONED=61, SPSUMMONING=62, SPSUMMONED=63,
           FLIPSUMMONING=64, FLIPSUMMONED=65, CHAINING=70, CHAINED=71, CHAIN_SOLVING=72, CHAIN_SOLVED=73,
           CHAIN_END=74, CHAIN_NEGATED=75, CHAIN_DISABLED=76, CARD_SELECTED=80, RANDOM_SELECTED=81,
           BECOME_TARGET=83, DRAW=90, DAMAGE=91, RECOVER=92, EQUIP=93, LPUPDATE=94, UNEQUIP=95, CARD_TARGET=96,
           CANCEL_TARGET=97, PAY_LPCOST=100, ADD_COUNTER=101, REMOVE_COUNTER=102, ATTACK=110, BATTLE=111,
           ATTACK_DISABLED=112, DAMAGE_STEP_START=113, DAMAGE_STEP_END=114, MISSED_EFFECT=120, TOSS_COIN=130,
           TOSS_DICE=131, ROCK_PAPER_SCISSORS=132, HAND_RES=133, ANNOUNCE_RACE=140, ANNOUNCE_ATTRIB=141,
           ANNOUNCE_CARD=142, ANNOUNCE_NUMBER=143, CARD_HINT=160, TAG_SWAP=161, RELOAD_FIELD=162, AI_NAME=163,
           SHOW_HINT=164, PLAYER_HINT=165, MATCH_KILL=170)
MSG_NAME = {v: k for k, v in MSG.items()}
DECISIONS = {MSG[k] for k in ("SELECT_BATTLECMD", "SELECT_IDLECMD", "SELECT_EFFECTYN", "SELECT_YESNO",
                              "SELECT_OPTION", "SELECT_CARD", "SELECT_CHAIN", "SELECT_PLACE", "SELECT_POSITION",
                              "SELECT_TRIBUTE", "SELECT_COUNTER", "SELECT_SUM", "SELECT_DISFIELD", "SORT_CARD",
                              "SELECT_UNSELECT_CARD", "ANNOUNCE_RACE", "ANNOUNCE_ATTRIB", "ANNOUNCE_CARD",
                              "ANNOUNCE_NUMBER", "ROCK_PAPER_SCISSORS")}


class CardData(ctypes.Structure):
    _fields_ = [("code", ctypes.c_uint32), ("alias", ctypes.c_uint32), ("setcode", ctypes.c_uint16 * 16),
                ("type", ctypes.c_uint32), ("level", ctypes.c_uint32), ("attribute", ctypes.c_uint32),
                ("race", ctypes.c_uint32), ("attack", ctypes.c_int32), ("defense", ctypes.c_int32),
                ("lscale", ctypes.c_uint32), ("rscale", ctypes.c_uint32), ("link_marker", ctypes.c_uint32),
                ("rule_code", ctypes.c_uint32)]


SCRIPT_READER = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_int))
CARD_READER = ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(CardData))
MESSAGE_HANDLER = ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32)


class Engine:
    """The loaded library, the card database and the scripts (one per process)."""

    def __init__(self) -> None:
        lib = ctypes.CDLL(str(VENDOR / "libocgcore.so"))
        lib.create_duel_v2.restype = ctypes.c_void_p
        lib.create_duel_v2.argtypes = [ctypes.POINTER(ctypes.c_uint32)]
        for name in ("start_duel", "end_duel", "set_player_info", "get_log_message", "get_message", "process",
                     "new_card", "query_field_card", "query_field_info", "set_responsei", "set_responseb",
                     "preload_script", "query_field_count"):
            getattr(lib, name).argtypes = None
        lib.start_duel.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        lib.end_duel.argtypes = [ctypes.c_void_p]
        lib.set_player_info.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
                                        ctypes.c_int32]
        lib.get_log_message.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        lib.get_message.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        lib.get_message.restype = ctypes.c_int32
        lib.process.argtypes = [ctypes.c_void_p]
        lib.process.restype = ctypes.c_uint32
        lib.query_field_card.argtypes = [ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint8, ctypes.c_uint32,
                                         ctypes.c_void_p, ctypes.c_int32]
        lib.query_field_card.restype = ctypes.c_int32
        lib.query_field_info.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        lib.query_field_info.restype = ctypes.c_int32
        lib.set_responsei.argtypes = [ctypes.c_void_p, ctypes.c_int32]
        lib.set_responseb.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        lib.preload_script.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        lib.preload_script.restype = ctypes.c_int32
        self.lib = lib
        self.db = sqlite3.connect(str(VENDOR / "cards.cdb"))
        self.scripts_dir = VENDOR / "ygopro-scripts"
        self.virtual: dict[str, bytes] = {}   # generated scripts (the position to set up), by name
        self._buffers: list = []              # script buffers handed to the engine stay alive here
        self.errors: list[str] = []
        self._script_reader = SCRIPT_READER(self._read_script)
        self._card_reader = CARD_READER(self._read_card)
        self._message_handler = MESSAGE_HANDLER(self._handle_message)
        lib.set_script_reader(self._script_reader)
        lib.set_card_reader(self._card_reader)
        lib.set_message_handler(self._message_handler)
        self.names = {code: name for code, name in self.db.execute("select id, name from texts")}

    def card_string(self, desc: int) -> str:
        """The string `aux.Stringid(code, k)` of a card (`desc` = 16 * code + k)."""
        row = self.db.execute(f"select str{(desc & 15) + 1} from texts where id = ?", (desc >> 4,)).fetchone()
        return row[0] if row else ""

    def _read_script(self, name: bytes, length) -> int:
        base = os.path.basename(name.decode())
        data = self.virtual.get(base)
        if data is None:
            path = self.scripts_dir / base
            if not path.exists():
                length[0] = 0
                return 0
            data = path.read_bytes()
        buf = ctypes.create_string_buffer(data, len(data))
        self._buffers.append(buf)
        if len(self._buffers) > 4096:
            del self._buffers[:2048]
        length[0] = len(data)
        return ctypes.addressof(buf)

    def _read_card(self, code: int, out) -> int:
        row = self.db.execute("select id, alias, setcode, type, atk, def, level, race, attribute from datas "
                              "where id = ?", (code,)).fetchone()
        d = out.contents
        ctypes.memset(ctypes.addressof(d), 0, ctypes.sizeof(CardData))
        if row is None:
            return 0
        cid, alias, setcode, ctype, atk, dfn, level, race, attr = row
        # An alias is the main passcode of an alternative artwork (the numbers are close together: the core then loads
        # that card's script), or the card this one "is always treated as" (Harpie Lady 1). The second kind is the
        # `rule_code`: the card keeps its own script. Tokens keep their alias (the four Sheep Tokens).
        if alias and abs(alias - cid) >= ARTWORK_OFFSET and not ctype & TYPE_TOKEN:
            d.rule_code, alias = alias, 0
        d.code, d.alias, d.type, d.attack = cid, alias, ctype, atk
        i = 0
        setcode &= (1 << 64) - 1
        while setcode and i < 16:
            if setcode & 0xFFFF:
                d.setcode[i] = setcode & 0xFFFF
                i += 1
            setcode >>= 16
        if ctype & TYPE_LINK:
            d.link_marker, d.defense = dfn, 0
        else:
            d.defense = dfn
        d.level = level & 0xFF
        d.lscale, d.rscale = (level >> 24) & 0xFF, (level >> 16) & 0xFF
        d.race, d.attribute = race, attr
        return 0

    def _handle_message(self, pduel, msg_type: int) -> int:
        buf = ctypes.create_string_buffer(1024)
        self.lib.get_log_message(pduel, buf)
        self.errors.append(buf.value.decode(errors="replace"))
        return 0

    def card_type(self, code: int) -> int:
        row = self.db.execute("select type from datas where id = ?", (code,)).fetchone()
        return row[0] if row else 0


class Reader:
    def __init__(self, data: bytes, pos: int = 0) -> None:
        self.data, self.pos = data, pos

    def u8(self) -> int:
        v = self.data[self.pos]
        self.pos += 1
        return v

    def u16(self) -> int:
        v = struct.unpack_from("<H", self.data, self.pos)[0]
        self.pos += 2
        return v

    def u32(self) -> int:
        v = struct.unpack_from("<I", self.data, self.pos)[0]
        self.pos += 4
        return v

    def i32(self) -> int:
        v = struct.unpack_from("<i", self.data, self.pos)[0]
        self.pos += 4
        return v

    def skip(self, n: int) -> None:
        self.pos += n


def loc_info(v: int) -> dict:
    """A packed location (`card::get_info_location`): controller, location, sequence, position."""
    return {"con": v & 0xFF, "loc": (v >> 8) & 0xFF, "seq": (v >> 16) & 0xFF, "pos": (v >> 24) & 0xFF}


def parse_messages(data: bytes) -> list[dict]:
    """Split an engine buffer into messages. The ones the harness looks at are decoded; the others are skipped
    by their length."""
    r = Reader(data)
    out = []
    while r.pos < len(data):
        t = r.u8()
        m: dict = {"type": t, "name": MSG_NAME.get(t, str(t))}
        if t == MSG["RETRY"]:
            pass
        elif t == MSG["HINT"]:
            m.update(hint=r.u8(), player=r.u8(), data=r.u32())
        elif t == MSG["WIN"]:
            m.update(player=r.u8(), reason=r.u8())
        elif t == MSG["SELECT_BATTLECMD"]:
            m["player"] = r.u8()
            m["activate"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), desc=r.u32())
                             for _ in range(r.u8())]
            m["attack"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), direct=r.u8())
                           for _ in range(r.u8())]
            m.update(to_m2=r.u8(), to_ep=r.u8())
        elif t == MSG["SELECT_IDLECMD"]:
            m["player"] = r.u8()
            for key in ("summon", "spsummon", "repos", "mset", "sset"):
                m[key] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8()) for _ in range(r.u8())]
            m["activate"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), desc=r.u32())
                             for _ in range(r.u8())]
            m.update(to_bp=r.u8(), to_ep=r.u8(), shuffle=r.u8())
        elif t == MSG["SELECT_EFFECTYN"]:
            m.update(player=r.u8(), code=r.u32(), at=loc_info(r.u32()), desc=r.u32())
        elif t == MSG["SELECT_YESNO"]:
            m.update(player=r.u8(), desc=r.u32())
        elif t == MSG["SELECT_OPTION"]:
            m["player"] = r.u8()
            m["options"] = [r.u32() for _ in range(r.u8())]
        elif t in (MSG["SELECT_CARD"],):
            m.update(player=r.u8(), cancelable=r.u8(), min=r.u8(), max=r.u8())
            m["cards"] = [dict(code=r.u32(), **loc_info(r.u32())) for _ in range(r.u8())]
        elif t == MSG["SELECT_TRIBUTE"]:
            m.update(player=r.u8(), cancelable=r.u8(), min=r.u8(), max=r.u8())
            m["cards"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), release=r.u8())
                          for _ in range(r.u8())]
        elif t == MSG["SELECT_UNSELECT_CARD"]:
            m.update(player=r.u8(), finishable=r.u8(), cancelable=r.u8(), min=r.u8(), max=r.u8())
            m["cards"] = [dict(code=r.u32(), **loc_info(r.u32())) for _ in range(r.u8())]
            m["unselect"] = [dict(code=r.u32(), **loc_info(r.u32())) for _ in range(r.u8())]
        elif t == MSG["SELECT_CHAIN"]:
            m["player"] = r.u8()
            n = r.u8()
            m.update(spe=r.u8(), hint0=r.u32(), hint1=r.u32())
            m["chains"] = [dict(edesc=r.u8(), forced=r.u8(), code=r.u32(), at=loc_info(r.u32()), desc=r.u32())
                           for _ in range(n)]
        elif t in (MSG["SELECT_PLACE"], MSG["SELECT_DISFIELD"]):
            m.update(player=r.u8(), count=r.u8(), flag=r.u32())
        elif t == MSG["SELECT_POSITION"]:
            m.update(player=r.u8(), code=r.u32(), positions=r.u8())
        elif t == MSG["SELECT_COUNTER"]:
            m.update(player=r.u8(), ctype=r.u16(), count=r.u16())
            m["cards"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), n=r.u16()) for _ in range(r.u8())]
        elif t == MSG["SELECT_SUM"]:
            m.update(mode=r.u8(), player=r.u8(), sum=r.u32(), min=r.u8(), max=r.u8())
            m["must"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), param=r.u32())
                         for _ in range(r.u8())]
            m["cards"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8(), param=r.u32())
                          for _ in range(r.u8())]
        elif t == MSG["SORT_CARD"]:
            m["player"] = r.u8()
            m["cards"] = [dict(code=r.u32(), con=r.u8(), loc=r.u8(), seq=r.u8()) for _ in range(r.u8())]
        elif t in (MSG["CONFIRM_DECKTOP"], MSG["CONFIRM_EXTRATOP"]):
            r.u8()
            r.skip(r.u8() * 7)
        elif t == MSG["CONFIRM_CARDS"]:
            r.skip(2)
            r.skip(r.u8() * 7)
        elif t in (MSG["SHUFFLE_DECK"], MSG["SWAP_GRAVE_DECK"], MSG["NEW_TURN"], MSG["REFRESH_DECK"],
                   MSG["CHAINED"], MSG["CHAIN_SOLVING"], MSG["CHAIN_SOLVED"], MSG["CHAIN_NEGATED"],
                   MSG["CHAIN_DISABLED"], MSG["HAND_RES"], MSG["ROCK_PAPER_SCISSORS"]):
            m["player"] = r.u8()
        elif t in (MSG["SHUFFLE_HAND"], MSG["SHUFFLE_EXTRA"], MSG["CARD_SELECTED"], MSG["RANDOM_SELECTED"],
                   MSG["DRAW"]):
            m["player"] = r.u8()
            m["codes"] = [r.u32() for _ in range(r.u8())]
        elif t == MSG["REVERSE_DECK"]:
            pass
        elif t == MSG["DECK_TOP"]:
            r.skip(6)
        elif t == MSG["SHUFFLE_SET_CARD"]:
            r.u8()
            r.skip(r.u8() * 8)
        elif t == MSG["NEW_PHASE"]:
            m["phase"] = PHASES.get(r.u16())
        elif t == MSG["MOVE"]:
            m.update(code=r.u32(), frm=loc_info(r.u32()), to=loc_info(r.u32()), reason=r.u32())
        elif t == MSG["POS_CHANGE"]:
            r.skip(9)
        elif t in (MSG["SET"], MSG["SUMMONING"], MSG["SPSUMMONING"], MSG["FLIPSUMMONING"], MSG["EQUIP"],
                   MSG["CARD_TARGET"], MSG["CANCEL_TARGET"], MSG["ATTACK"], MSG["MISSED_EFFECT"]):
            m["raw"] = r.data[r.pos:r.pos + 8]
            r.skip(8)
        elif t == MSG["SWAP"]:
            r.skip(16)
        elif t in (MSG["FIELD_DISABLED"], MSG["UNEQUIP"], MSG["MATCH_KILL"]):
            r.skip(4)
        elif t in (MSG["SUMMONED"], MSG["SPSUMMONED"], MSG["FLIPSUMMONED"], MSG["CHAIN_END"],
                   MSG["ATTACK_DISABLED"], MSG["DAMAGE_STEP_START"], MSG["DAMAGE_STEP_END"]):
            pass
        elif t == MSG["CHAINING"]:
            m.update(code=r.u32(), at=loc_info(r.u32()), con=r.u8(), loc=r.u8(), seq=r.u8(), desc=r.u32(),
                     chain=r.u8())
        elif t == MSG["BECOME_TARGET"]:
            m["targets"] = [loc_info(r.u32()) for _ in range(r.u8())]
        elif t in (MSG["DAMAGE"], MSG["RECOVER"], MSG["LPUPDATE"], MSG["PAY_LPCOST"]):
            m.update(player=r.u8(), amount=r.u32())
        elif t in (MSG["ADD_COUNTER"], MSG["REMOVE_COUNTER"]):
            r.skip(7)
        elif t == MSG["BATTLE"]:
            r.skip(26)
        elif t in (MSG["TOSS_COIN"], MSG["TOSS_DICE"]):
            r.u8()
            r.skip(r.u8())
        elif t in (MSG["ANNOUNCE_RACE"], MSG["ANNOUNCE_ATTRIB"]):
            m["player"] = r.u8()
            r.skip(5)
        elif t == MSG["ANNOUNCE_NUMBER"]:
            m["player"] = r.u8()
            m["options"] = [r.u32() for _ in range(r.u8())]
        elif t == MSG["ANNOUNCE_CARD"]:
            m["player"] = r.u8()
            r.skip(4 * r.u8())
        elif t == MSG["CARD_HINT"]:
            r.skip(9)
        elif t == MSG["PLAYER_HINT"]:
            r.skip(6)
        elif t == MSG["TAG_SWAP"]:
            d = r.data
            r.pos += d[r.pos + 2] * 4 + d[r.pos + 4] * 4 + 9
        elif t == MSG["RELOAD_FIELD"]:
            r.u8()
            for _ in range(2):
                r.skip(4)
                for _ in range(7):
                    if r.u8():
                        r.skip(2)
                for _ in range(8):
                    if r.u8():
                        r.skip(1)
                r.skip(6)
            r.skip(r.u8() * 15)
        elif t in (MSG["AI_NAME"], MSG["SHOW_HINT"]):
            r.skip(r.u16() + 1)
        else:
            raise ValueError(f"unknown message {t} at {r.pos - 1}: {data[r.pos - 1:r.pos + 16].hex()}")
        out.append(m)
    return out


@dataclass
class FieldCard:
    code: int
    name: str
    con: int
    loc: int
    seq: int
    pos: int = 0
    atk: int | None = None
    defense: int | None = None
    overlay: list[int] = field(default_factory=list)
    equip: dict | None = None
    level: int | None = None


class Duel:
    """One duel. `script` is the Lua text that sets up the position (Debug.AddCard ...)."""

    def __init__(self, engine: Engine, script: str, seed: int = 0) -> None:
        self.e = engine
        seeds = (ctypes.c_uint32 * 8)(*[(seed * 2654435761 + i) & 0xFFFFFFFF for i in range(8)])
        self.p = engine.lib.create_duel_v2(seeds)
        engine.virtual["difftest_position.lua"] = script.encode()
        engine.errors.clear()
        if not engine.lib.preload_script(self.p, b"./script/difftest_position.lua"):
            raise RuntimeError("the position script did not load: " + "; ".join(engine.errors))
        self.log: list[dict] = []
        self.ended: dict | None = None
        self.buf = ctypes.create_string_buffer(0x20000)

    def start(self, options: int) -> None:
        self.e.lib.start_duel(self.p, options)

    def close(self) -> None:
        self.e.lib.end_duel(self.p)

    def run(self) -> dict | None:
        """Process until the engine asks for a decision (returned) or the duel ends (None). Every other message is
        appended to `self.log`."""
        idle = 0
        while True:
            res = self.e.lib.process(self.p)
            n = res & PROCESSOR_BUFFER_LEN
            msgs = []
            if n:
                if n > len(self.buf):
                    self.buf = ctypes.create_string_buffer(n * 2)
                self.e.lib.get_message(self.p, self.buf)
                msgs = parse_messages(self.buf.raw[:n])
            decision = None
            for m in msgs:
                if m["type"] == MSG["WIN"]:
                    self.ended = m
                if m["type"] in DECISIONS or m["type"] == MSG["RETRY"]:
                    decision = m
                else:
                    self.log.append(m)
            if decision is not None and decision["type"] == MSG["RETRY"]:
                raise RuntimeError("the engine rejected the last response")
            if self.ended is not None:
                return None
            if res & PROCESSOR_END:
                return None
            if decision is not None:
                return decision
            if res & PROCESSOR_WAITING and not msgs:
                # PROCESSOR_WAIT: a pause the client uses for animations (after confirming cards, ...); it needs
                # no answer
                idle += 1
                if idle > 1000:
                    raise RuntimeError("the engine keeps waiting, but sends no question")

    def respond_int(self, v: int) -> None:
        self.e.lib.set_responsei(self.p, v)

    def respond_bytes(self, values: list[int]) -> None:
        b = (ctypes.c_uint8 * 256)(*values)
        self.e.lib.set_responseb(self.p, b)

    def query(self, player: int, location: int) -> list[FieldCard]:
        flag = (QUERY_CODE | QUERY_POSITION | QUERY_LEVEL | QUERY_ATTACK | QUERY_DEFENSE | QUERY_EQUIP_CARD
                | QUERY_OVERLAY_CARD)
        buf = ctypes.create_string_buffer(0x10000)
        n = self.e.lib.query_field_card(self.p, player, location, flag, buf, 0)
        r = Reader(buf.raw[:n])
        out = []
        seq = 0
        while r.pos < n:
            start = r.pos
            length = r.i32()
            if length <= 4:
                seq += 1
                continue
            qflag = r.u32()
            code = r.u32() if qflag & QUERY_CODE else 0
            info = loc_info(r.u32()) if qflag & QUERY_POSITION else {}
            level = r.i32() if qflag & QUERY_LEVEL else None
            atk = r.i32() if qflag & QUERY_ATTACK else None
            dfn = r.i32() if qflag & QUERY_DEFENSE else None
            equip = loc_info(r.u32()) if qflag & QUERY_EQUIP_CARD else None
            overlay = [r.u32() for _ in range(r.i32())] if qflag & QUERY_OVERLAY_CARD else []
            r.pos = start + length
            out.append(FieldCard(code, self.e.names.get(code, str(code)), player, location,
                                 info.get("seq", seq), info.get("pos", 0), atk, dfn, overlay, equip, level))
            seq += 1
        return out

    def lp(self) -> tuple[int, int]:
        buf = ctypes.create_string_buffer(0x2000)
        self.e.lib.query_field_info(self.p, buf)
        r = Reader(buf.raw)
        r.skip(2)   # MSG_RELOAD_FIELD, duel rule
        lps = []
        for _ in range(2):
            lps.append(r.i32())
            for _ in range(7):
                if r.u8():
                    r.skip(2)
            for _ in range(8):
                if r.u8():
                    r.skip(1)
            r.skip(6)
        return lps[0], lps[1]

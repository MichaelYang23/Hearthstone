"""The Lean side of the differential test: the `ygodiff` program (DiffTest/Main.lean) and the card codes.

`ygodiff` reads one JSON command per line and answers with one JSON line; see DiffTest/Main.lean.
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXE = ROOT / ".lake" / "build" / "bin" / "ygodiff"


class LeanError(RuntimeError):
    def __init__(self, msg: str, action: dict | None = None) -> None:
        super().__init__(msg)
        self.action = action    # `line` answering `illegal`: the action as the current state writes it


class LeanSide:
    def __init__(self, exe: Path = EXE) -> None:
        if not exe.exists():
            raise FileNotFoundError(f"{exe} is missing: run `lake build ygodiff` first")
        self.p = subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                                  bufsize=1)

    def ask(self, cmd: dict) -> dict:
        assert self.p.stdin and self.p.stdout
        self.p.stdin.write(json.dumps(cmd) + "\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise LeanError("ygodiff exited")
        r = json.loads(line)
        if "error" in r:
            raise LeanError(r["error"], r.get("action"))
        if "state" in r:
            r["state"]["mine"] = r["state"].pop("me")   # the sides by the names `Side` gives them
        return r

    def cases(self) -> list[dict]:
        return self.ask({"cmd": "cases"})["cases"]

    def load(self, i: int) -> tuple[dict, list[dict]]:
        """The case's initial state and line. The state's `fakeCards` lists the hypothetical cards in it."""
        r = self.ask({"cmd": "load", "case": i})
        r["state"]["fakeCards"] = r.get("fakeCards", [])
        return r["state"], r["line"]

    def step(self, k: int) -> dict:
        """Take the `k`-th legal action of the current state."""
        return self.ask({"cmd": "step", "legal": k})["state"]

    def line(self, j: int) -> dict:
        """Take the `j`-th action of the case's line."""
        return self.ask({"cmd": "line", "j": j})["state"]

    def close(self) -> None:
        if self.p.stdin:
            self.p.stdin.close()
        self.p.wait(timeout=10)


def card_codes(known: set[int] | None = None,
               paths: tuple[Path, ...] = (ROOT / "YuGiOh" / "RealCards.lean",
                                          *sorted((ROOT / "YuGiOh" / "Puzzles").glob("*.lean"))),
               ) -> dict[str, int]:
    """Card name -> passcode, read from the doc comments of RealCards.lean (`... · 密码 NNN ...`) and the
    `name := "..."` that follows each of them; Puzzles/*.lean have a few such comments too, on the real cards they
    write out themselves (`DiffTest.standIns`). A card with several passcodes (`密码 36996508 / 46986414`) gets
    the first one in `known` (the codes of the card database), if given."""
    out: dict[str, int] = {}
    codes: list[int] = []
    lines = [line for path in paths for line in path.read_text(encoding="utf-8").splitlines()]
    for line in lines:
        m = re.search(r"密码 (\d+(?: / \d+)*)", line)
        if m:
            codes = [int(c) for c in m.group(1).split(" / ")]
        m = re.search(r'name := "([^"]+)"', line)
        if m and codes:
            good = [c for c in codes if known is None or c in known]
            out.setdefault(m.group(1), (good or codes)[0])
            codes = []
    return out

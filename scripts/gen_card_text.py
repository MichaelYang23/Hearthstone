"""生成 `Hearthstone/CardText.lean`：十六套牌（`pool16`）里用到的卡牌（和英雄技能）的中文描述，给 `lake exe play` 显示用。

用法：`python3 -I scripts/gen_card_text.py`（在仓库根目录运行）。

描述取自 `Hearthstone/RealCards.lean` 里每张牌的文档注释（「中文名 · English name（……）」下面一行
「中文描述 / English text」的前半），用到哪些牌取自 `Hearthstone/Sim.lean` 里出现的定义名。
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REAL = ROOT / "Hearthstone" / "RealCards.lean"
SIM = ROOT / "Hearthstone" / "Sim.lean"
OUT = ROOT / "Hearthstone" / "CardText.lean"

DOC_DEF = re.compile(
    r"/-- (?P<zh>[^\n·]+?) · [^\n]*\n\n(?P<body>.*?)-/\s*\ndef (?P<ident>\w+) : (?P<ty>Card|HeroPower) :=",
    re.S,
)


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def main() -> None:
    real = REAL.read_text(encoding="utf-8")
    defs: dict[str, tuple[str, str]] = {}
    for m in DOC_DEF.finditer(real):
        body = m.group("body").strip()
        first = body.split("\n\n")[0]
        # 「中文描述 / English text」；没有描述的（白板随从）只有卡牌 id 一段
        if first.startswith("卡牌 id"):
            zh_text = ""
        else:
            zh_text = first.split(" / ")[0].strip().replace("\n", " ")
        defs[m.group("ident")] = (m.group("zh").strip(), zh_text)
    sim = SIM.read_text(encoding="utf-8")
    used = set(re.findall(r"\b([a-z]\w*)\b", sim)) & set(defs)
    table: dict[str, str] = {}
    for ident in sorted(used):
        zh, text = defs[ident]
        if zh in table and table[zh] != text:
            sys.exit(f"同名的牌描述不一样：{zh}")
        table[zh] = text
    lines = [
        "/-!",
        "# 卡牌描述（自动生成，给 `lake exe play` 显示用）",
        "",
        "**这个文件由 `scripts/gen_card_text.py` 生成，请不要手动修改。**",
        "十六套牌（`pool16`）里用到的卡牌和英雄技能的中文描述，取自 `RealCards.lean` 的文档注释。",
        "-/",
        "",
        "namespace Hearthstone",
        "",
        "def cardText : List (String × String) :=",
    ]
    items = sorted(table.items())
    for k, (zh, text) in enumerate(items):
        pre = "  [ " if k == 0 else "    "
        post = " ]" if k + 1 == len(items) else ","
        lines.append(f"{pre}({lean_str(zh)}, {lean_str(text)}){post}")
    lines += ["", "end Hearthstone", ""]
    OUT.write_text("\n".join(lines), encoding="utf-8")
    print(f"{len(items)} 张牌 → {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()

"""扩卡池的「迁移」系数：原来八套牌的系数不变，新加的八套牌用原来八套牌的系数的平均（不训练）。

用法：`python3 -I scripts/pool_transfer.py 输入.tsv 输出.tsv`（在仓库根目录运行），
比如 `python3 -I scripts/pool_transfer.py data/models/g1-5401.full.tsv data/models/t16.full.tsv`
（`g1-5401.full.tsv` 和 `ValueModels.lean` 的 `pairedFull`，也就是 `pfull-look` 的系数，逐个相同）。

输入、输出都是 `ModelSet` 的格式（`Hearthstone/Agents.lean`）：`B 牌组 atEnd atStart`，系数是乘过 10⁶ 的整数。
平均按「刚打完」（atEnd）和「对手刚打完」（atStart）分开，每个系数取八个数的平均再四舍五入（.5 往远离 0 的方向）。
新牌组的名字从 `Hearthstone/Sim.lean` 的 `newDecks` 读。
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def new_deck_names() -> list[str]:
    sim = (ROOT / "Hearthstone" / "Sim.lean").read_text(encoding="utf-8")
    m = re.search(r"def newDecks : List Deck :=\s*\[([^\]]*)\]", sim)
    if not m:
        raise SystemExit("Sim.lean 里找不到 newDecks")
    names = []
    for ident in (x.strip() for x in m.group(1).split(",")):
        d = re.search(rf"def {ident} : Deck where\s*name := \"([^\"]+)\"", sim)
        if not d:
            raise SystemExit(f"Sim.lean 里找不到牌组 {ident}")
        names.append(d.group(1))
    return names


def round_half_away(num: int, den: int) -> int:
    q, r = divmod(abs(num), den)
    if 2 * r >= den:
        q += 1
    return q if num >= 0 else -q


def main() -> None:
    src, dst = Path(sys.argv[1]), Path(sys.argv[2])
    base: list[tuple[str, list[int], list[int]]] = []
    for line in src.read_text(encoding="utf-8").splitlines():
        f = line.split("\t")
        if f[0] == "B":
            base.append((f[1], [int(x) for x in f[2].split(",")], [int(x) for x in f[3].split(",")]))
        elif line.strip():
            raise SystemExit(f"{src}：只支持每套牌的系数（B 行），读到：{line[:40]}")
    if len(base) != 8:
        raise SystemExit(f"{src}：应该正好有八套牌，有 {len(base)} 套")
    new = new_deck_names()
    if set(new) & {d for d, _, _ in base}:
        raise SystemExit("新牌组的名字和原来的重复")
    k = len(base)
    avg = [[round_half_away(sum(b[ph][i] for b in base), k) for i in range(len(base[0][ph]))] for ph in (1, 2)]
    rows = [f"B\t{d}\t{','.join(map(str, e))}\t{','.join(map(str, s))}" for d, e, s in base]
    rows += [f"B\t{d}\t{','.join(map(str, avg[0]))}\t{','.join(map(str, avg[1]))}" for d in new]
    dst.write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(f"{dst}：原来的 {k} 套牌 + 新的 {len(new)} 套牌（{'、'.join(new)}）用平均的系数")


if __name__ == "__main__":
    main()

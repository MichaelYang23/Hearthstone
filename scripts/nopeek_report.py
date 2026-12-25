"""汇总「证明 AI 没有偷看」的预注册实验（`data/bench/PREREG-nopeek.md`）。

用法：`python3 -I scripts/nopeek_report.py [目录 [检查的种子 检查的局数 对局的种子 对局的局数]]`（在仓库根目录运行；默认是正式的
`data/bench/nopeek`、20261250、2、20261251、40；冒烟测试时换成别的）。

* 重新发牌的检查：读 `leak/AI号-段号.txt` 的 `L` 行。每个 AI 的比例是「改变了的决策点 / 全部决策点」；
  「多改变」是「换牌又换随机数」减「只换随机数」，95% 区间按局聚类（同一局的决策点不独立）。
* 对局：从 `parts/组名-*.txt` 的 `GAME` 行逐副算（同一个开局 A 和 B 各坐一次先手，得分除以 4），
  95% 区间是平均分 ± 1.96 × 标准误差；符号翻转检验（双侧、精确）和 Holm 校正和第 13 到 17 条一样。
"""

import math
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
A = sys.argv[1:]
DIR = Path(A[0]) if A else ROOT / "data" / "bench" / "nopeek"
SEED_LEAK, N_LEAK, SEED, N = A[1:5] if len(A) > 1 else ("20261250", "2", "20261251", "40")
XS = ["xh-xp-ev3-q-look:12:8:4:vr", "xh-xp-ei3-q-look", "xh-xp-q-look"]
AS = ["xm-" + x for x in XS] + XS + ["ph-" + x for x in XS]


def ratio(rows, num):
    """按局聚类的比例和标准误差"""
    n = sum(r[0] for r in rows)
    m = sum(num(r) for r in rows) / n
    g = len(rows)
    return m, math.sqrt(sum((num(r) - m * r[0]) ** 2 for r in rows) * g / (g - 1)) / n


def leak():
    print("## 重新发牌的检查\n")
    print("比较的是整个计划（括号里是第一个动作）。「多改变」是换牌又换随机数减只换随机数，95% 区间按局聚类。\n")
    print("| AI | 局 | 决策点 | 只换看不到的牌 | 只换随机数 | 都换 | 多改变（计划） | 多改变（第一个动作） | 不满足前提 |")
    print("|---|---|---|---|---|---|---|---|---|")
    for i, a in enumerate(AS):
        rows, keys = [], set()
        for k in range(16):
            f = DIR / "leak" / f"{i}-{k}.txt"
            if not f.exists():
                raise SystemExit(f"{f} 还没跑")
            for line in f.read_text(encoding="utf-8").splitlines():
                x = line.split("\t")
                if x[0] == "LEAK":
                    assert x[1:] == [str(k), "16", a, XS[i % 3], SEED_LEAK, N_LEAK, "89"], (f, x)
                if x[0] == "L":
                    assert tuple(x[1:5]) not in keys
                    keys.add(tuple(x[1:5]))
                    rows.append([int(v) for v in x[5:]])
        assert len(rows) == 512 * int(N_LEAK), (a, len(rows))
        n = sum(r[0] for r in rows)
        tot = [sum(r[j] for r in rows) for j in range(8)]
        c = lambda j: f"{tot[j + 3]}（{tot[j]}）" if j == 1 else f"{100 * tot[j + 3] / n:.2f}%（{100 * tot[j] / n:.2f}%）"
        d = []
        for x, y in ((6, 5), (3, 2)):
            m, e = ratio(rows, lambda r: r[x] - r[y])
            d.append(f"{100 * m:+.2f} [{100 * (m - 1.96 * e):+.2f}, {100 * (m + 1.96 * e):+.2f}]")
        first = c(1) if tot[1] + tot[4] == 0 else f"{100 * tot[4] / n:.2f}%（{100 * tot[1] / n:.2f}%）"
        print(f"| `{a}` | {len(rows)} | {n} | {first} | {c(2)} | {c(3)} | {d[0]} | {d[1]} | {tot[7]} |")
    print()


def signflip(us):
    us = [u for u in us if u]
    if not us:
        return 1.0
    dist = {0: 1}
    for m, n in Counter(abs(u) for u in us).items():
        grp = {m * (2 * b - n): math.comb(n, b) for b in range(n + 1)}
        nd = Counter()
        for t, c in dist.items():
            for v, w in grp.items():
                nd[t + v] += c * w
        dist = nd
    obs = abs(sum(us))
    return sum(c for t, c in dist.items() if abs(t) >= obs) / 2 ** len(us)


def match():
    print("## 对局：盖住再想（A，`xm-`）和不盖住（B）\n")
    print("| 组 | B | 局 | A 的得分率 | 逐副 95% 区间 | 两局不一样的副（A 占便宜 / 吃亏） | 符号翻转检验 p | 差不到 1 个百分点？ |")
    print("|---|---|---|---|---|---|---|---|")
    ps = {}
    for w, b in zip(("M1", "M2", "M3"), XS):
        pts, seen = {}, set()
        for k in range(32):
            f = DIR / "parts" / f"{w}-{k}.txt"
            if not f.exists():
                raise SystemExit(f"{f} 还没跑")
            for line in f.read_text(encoding="utf-8").splitlines():
                x = line.split("\t")
                if x[0] == "PART":
                    assert x[3:8] == ["xm-" + b, b, SEED, N, "89"], (f, x)
                if x[0] == "GAME":
                    i, j, first, g, v = int(x[1]), int(x[2]), x[3], int(x[4]), int(x[5])
                    assert (i, j, first, g) not in seen
                    seen.add((i, j, first, g))
                    key = (i, j, g) if first == "1" else (j, i, g)
                    pts[key] = pts.get(key, 0) + v
        assert len(seen) == 512 * int(N), (w, len(seen))
        xs = [v / 4 for v in pts.values()]
        n = len(xs)
        m = sum(xs) / n
        se = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1) / n)
        lo, hi = 100 * (m - 1.96 * se), 100 * (m + 1.96 * se)
        p = signflip([v - 2 for v in pts.values()])
        ps[w] = (p, m)
        up, down = sum(x > 0.5 for x in xs), sum(x < 0.5 for x in xs)
        print(f"| {w} | `{b}` | {len(seen)} | {100 * m:.2f}% | [{lo:.2f}, {hi:.2f}] | {up + down}（{up} / {down}） | {p:.3g} | "
              f"{'是' if lo > 49 and hi < 51 else '说不准'} |")
    print("\n### Holm（α = 0.05，M1 到 M3）\n")
    stop = False
    for r, w in enumerate(sorted(ps, key=lambda w: ps[w][0])):
        p, m = ps[w]
        stop = stop or p >= 0.05 / (3 - r)
        print(f"- {w}：p = {p:.3g}，门槛 {0.05 / (3 - r):.4f}，{'不显著' if stop else ('显著，盖住再想更好' if m > 0.5 else '显著，盖住再想更差')}")


leak()
match()

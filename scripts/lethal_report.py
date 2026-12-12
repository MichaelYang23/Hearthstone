"""汇总「把证明过完备的斩杀判定接进对局」的预注册实验（`data/bench/PREREG-lethal.md`）。

用法：`python3 -I scripts/lethal_report.py [目录]`（在仓库根目录运行；目录默认 `data/bench/lethal`）。

* 对局 H1 到 H3：读 `组名.txt` 里 `BENCH` 开头的一行（Wilson 区间，描述），再从 `parts/组名-*.txt` 的 `GAME` 行逐副算：
  一副牌是同样的开局让 A 和 B 各坐一次先手；这副牌 A 的得分 = 两局 A 的得分之和 / 4（0、1/4、1/2、3/4、1）。
  **判断用逐副的区间**：所有副的平均分 ± 1.96 × 标准误差（标准差 / √副数），p 值用正态近似（双侧），H1 到 H3 一起做 Holm 校正。
  也列出两局结果不一样的副有几个、A 占便宜的和吃亏的各几个（描述）。
* 斩杀检查 M1、M2（描述）：读 `parts/M1-*.txt`、`parts/M2-*.txt` 的 `TURN` 行（`lake exe lethal` 的输出）。
"""

import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "lethal"

CAP = "89"
_S = "20261241"
# 组：A、B、每一格每种先后手的局数、基准种子
GROUPS = {"H1": ("xl-ev3-q-look:12:8:4:vr", "ev3-q-look:12:8:4:vr", "20", _S),
          "H2": ("xl-ei3-q-look", "ei3-q-look", "20", _S),
          "H3": ("xl-q-look", "q-look", "20", _S)}
TESTED = ["H1", "H2", "H3"]
# 斩杀检查：两边的 AI
MEASURES = {"M1": "ev3-q-look:12:8:4:vr", "M2": "xl-ev3-q-look:12:8:4:vr"}


def phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def pval(m, se):
    return 2 * (1 - phi(abs(m - 0.5) / se)) if se > 0 else (0.0 if m != 0.5 else 1.0)


def fmt_p(p):
    return f"{p:.3g}" if p >= 1e-4 else f"{p:.1e}"


def read_bench(w):
    path = DIR / f"{w}.txt"
    t = path.read_text(encoding="utf-8")
    a_, b_, n_, seed_ = GROUPS[w]
    if "牌池：16 套牌" not in t:
        raise SystemExit(f"{path}：牌池不对")
    for line in t.splitlines():
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert (f[1], f[2], f[3], f[4], f[5]) == (a_, b_, seed_, n_, CAP), (path, f[1:6])
            secs = re.search(r"耗时 (\d+) 秒", t)
            return int(f[6]), int(f[7]), int(f[8]), float(f[10]), float(f[11]), int(secs.group(1)) if secs else None
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def deals(w):
    """一组的每一副牌：(先手的牌组, 后手的牌组, 局号) → A 在两个座位上的得分之和（赢 2、平 1、输 0）"""
    pts = {}
    for f in sorted((DIR / "parts").glob(f"{w}-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "GAME":
                key = (int(x[1]), int(x[2]), x[3], int(x[4]))
                assert key not in pts, (w, key)
                pts[key] = int(x[5])
    assert len(pts) == 16 * 16 * 2 * int(GROUPS[w][2]), (w, len(pts))
    d, seen = {}, Counter()
    for (i, j, f, k), v in pts.items():
        key = (i, j, k) if f == "1" else (j, i, k)
        d[key] = d.get(key, 0) + v
        seen[key] += 1
    assert set(seen.values()) == {2}, w
    return d


def bench_part():
    print("## 对局\n")
    print("| 组 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间（描述） | 逐副：平均 | 逐副 95% 区间 | 双侧 p | 两局不一样的副（A 占便宜 / 吃亏） | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    ps = {}
    for w in GROUPS:
        if not (DIR / f"{w}.txt").exists():
            print(f"| {w} | 还没跑 |")
            continue
        wi, lo_, dr, wlo, whi, secs = read_bench(w)
        d = deals(w)
        xs = [v / 4 for v in d.values()]
        n = len(xs)
        m = sum(xs) / n
        sd = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1))
        se = sd / math.sqrt(n)
        p = pval(m, se)
        ps[w] = (p, m, m - 1.96 * se, m + 1.96 * se)
        up = sum(1 for x in xs if x > 0.5)
        down = sum(1 for x in xs if x < 0.5)
        rate = (2 * wi + dr) / (2 * (wi + lo_ + dr))
        print(f"| {w} | `{GROUPS[w][0]}` | `{GROUPS[w][1]}` | {wi} / {lo_} / {dr} | {100 * rate:.2f}% | [{wlo}, {whi}] | "
              f"{100 * m:.2f}% | [{100 * (m - 1.96 * se):.2f}, {100 * (m + 1.96 * se):.2f}] | {fmt_p(p)} | "
              f"{up + down}（{up} / {down}） | {secs} 秒 |")
    print()
    tested = [w for w in TESTED if w in ps]
    if tested:
        print("### Holm（α = 0.05，H1 到 H3，用逐副的 p）\n")
        order = sorted(tested, key=lambda w: ps[w][0])
        stop = False
        for r, w in enumerate(order):
            thr = 0.05 / (len(TESTED) - r)
            p, m, lo, hi = ps[w]
            ok = (not stop) and p < thr
            if not ok:
                stop = True
            verdict = ("显著，A 更好" if m > 0.5 else "显著，A 更差") if ok else "不显著"
            print(f"- {w}：p = {fmt_p(p)}，门槛 {thr:.4f}，{verdict}")
        print()


def measure_part():
    for w, ai in MEASURES.items():
        files = sorted((DIR / "parts").glob(f"{w}-*.txt"))
        if not files:
            print(f"## 斩杀检查 {w}（`{ai}` 自己打自己）：还没跑\n")
            continue
        rows, gameset = [], set()
        for f in files:
            for line in f.read_text(encoding="utf-8").splitlines():
                x = line.split("\t")
                if x[0] == "LETHAL":
                    assert x[3] == ai and x[4] == ai, (f, x[3:5])
                if x[0] != "TURN":
                    continue
                gameset.add(tuple(x[1:5]))
                rows.append(dict(hp=int(x[7]), tb=int(x[8]), te=int(x[9]), tn=int(x[10]),
                                 db=int(x[11]), de=int(x[12]), dn=int(x[13]), won=int(x[14])))
        games = len(gameset)
        chk = [r for r in rows if r["te"] != 3]
        print(f"## 斩杀检查 {w}（`{ai}` 自己打自己，描述）\n")
        print(f"{games} 局，{len(rows)} 个回合开始，对手的生命加护甲不超过 30、查过的 {len(chk)} 个\n")
        print("| 局面 | 完整的判定：有斩杀 | 没有 | 不知道（试满 10 万个） | 有斩杀时 `findLethalAI` 也找到 | 有斩杀、这回合赢了 | 有斩杀、这回合没赢 | 试的局面：中位 / 90% / 平均 |")
        print("|---|---|---|---|---|---|---|---|")
        for side, name in [("d", "补全的局面（AI 看到的）"), ("t", "真实的局面")]:
            c = Counter(r[side + "e"] for r in chk)
            found = [r for r in chk if r[side + "e"] == 1]
            ns = sorted(r[side + "n"] for r in chk)
            q = lambda p_: ns[min(len(ns) - 1, int(p_ * len(ns)))]
            print(f"| {name} | {c[1]} | {c[0]} | {c[2]} | {sum(r[side + 'b'] for r in found)} | "
                  f"{sum(r['won'] for r in found)} | {sum(1 - r['won'] for r in found)} | {q(.5)} / {q(.9)} / {sum(ns) / len(ns):.0f} |")
        won = sum(r["won"] for r in rows)
        print(f"\n这回合赢了的回合开始 {won} 个；其中补全的局面上完整的判定说有斩杀的 {sum(1 for r in rows if r['won'] and r['de'] == 1)} 个。\n")
        miss = sum(1 for r in chk if r["de"] == 1 and not r["won"])
        print(f"补全的局面上有斩杀、这回合没赢的回合开始：{miss} 个，平均每局 {miss / games:.3f} 个\n")


def main():
    bench_part()
    measure_part()


if __name__ == "__main__":
    main()

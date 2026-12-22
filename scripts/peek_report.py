"""汇总「偷看对手的手牌值多少」的预注册实验（`data/bench/PREREG-peek.md`）。

用法：`python3 -I scripts/peek_report.py [目录 [种子 局数]]`（在仓库根目录运行；目录默认 `data/bench/peek`，
种子和每一格每种先后手的局数默认是正式的 20261249 和 20，冒烟测试时换成别的）。

三组对局：A 是 `ph-xh-xp-X`（补全时对手的手牌用真的，会偷看，只用来测量），B 是同一个 AI 不偷看（`xh-xp-X`）；
X 是三种 AI（1：网络加推演，2：只用网络，3：`q-look`）。十六套牌的全部组合。

* 每组读 `组名.txt` 里 `BENCH` 开头的一行（Wilson 区间，描述），再从 `parts/组名-*.txt` 的 `GAME` 行逐副算：
  一副牌是同样的开局让 A 和 B 各坐一次先手；这副牌 A 的得分 = 两局 A 的得分之和 / 4（0、1/4、1/2、3/4、1）。
  **判断用逐副的精确符号翻转检验**（双侧）：每副牌的得分减 1/2，把每一副的正负号随机翻转，
  算「总和的绝对值不小于实际的」的概率（所有 2^k 种翻转，k 是两局结果不一样的副数；精确地数，不用近似）。
  三组一起做 Holm 校正。
* 描述：逐副的平均分 ± 1.96 × 标准误差；按牌组分开（有这套牌的副上 A 的平均分）；
  按有没有奥秘猜不准的牌组（控制法师、奥秘猎人）分开；每组的耗时。
"""

import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "peek"
SEED = sys.argv[2] if len(sys.argv) > 2 else "20261249"
N = sys.argv[3] if len(sys.argv) > 3 else "20"

CAP = "89"
AIS = {"1": "xh-xp-ev3-q-look:12:8:4:vr", "2": "xh-xp-ei3-q-look", "3": "xh-xp-q-look"}
AI_NAME = {"1": "网络加推演", "2": "只用网络", "3": "q-look"}
GROUPS = {"P" + x: ("ph-" + AIS[x], AIS[x], N, SEED) for x in "123"}
TESTED = ["P1", "P2", "P3"]
# 十六套牌的名字（`pool16` 的顺序）
DECKS = ["快攻猎人", "控制法师", "中速战士", "圣盾骑士", "奥秘猎人", "节奏法师", "控制战士", "快攻骑士",
         "快攻德鲁伊", "控制牧师", "节奏潜行者", "动物园术士", "控制德鲁伊", "节奏牧师", "控制潜行者", "控制术士"]
UNSURE = {1, 4}
PAIRS = [(i, j) for i in range(16) for j in range(16)]


def fmt_p(p):
    return f"{p:.3g}" if p >= 1e-4 else f"{p:.1e}"


def signflip(us):
    """精确的符号翻转检验（双侧）：`us` 是每副的整数分（0 不算）。按绝对值分组，每组的和是二项分布，再卷积起来；
    和逐个翻转的结果完全一样，只是快得多"""
    us = [u for u in us if u != 0]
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
    hit = sum(c for t, c in dist.items() if abs(t) >= obs)
    return hit / 2 ** len(us)


def signflip_p(xs):
    """每副的得分（0、1/4、…、1）减 1/2 的符号翻转检验"""
    return signflip([round(4 * (x - 0.5)) for x in xs])


def read_bench(w):
    path = DIR / f"{w}.txt"
    t = path.read_text(encoding="utf-8")
    a_, b_, n_, seed_ = GROUPS[w]
    if "牌池：16 套牌" not in t or "只打至少一边用" in t:
        raise SystemExit(f"{path}：牌池或者组合不对")
    for line in t.splitlines():
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert (f[1], f[2], f[3], f[4], f[5]) == (a_, b_, seed_, n_, CAP), (path, f[1:6])
            secs = re.search(r"耗时 (\d+) 秒", t)
            return int(f[6]), int(f[7]), int(f[8]), float(f[10]), float(f[11]), int(secs.group(1)) if secs else None
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def games(w):
    """一组的每一局：(A 的牌组, B 的牌组, A 是不是先手, 局号) → A 的得分（赢 2、平 1、输 0）"""
    pts = {}
    a_, b_, n_, seed_ = GROUPS[w]
    for f in sorted((DIR / "parts").glob(f"{w}-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "PART":
                assert (x[3], x[4], x[5], x[6], x[7]) == (a_, b_, seed_, n_, CAP), (f, x[3:8])
            if x[0] == "GAME":
                key = (int(x[1]), int(x[2]), x[3], int(x[4]))
                assert key not in pts, (w, key)
                pts[key] = int(x[5])
    assert len(pts) == len(PAIRS) * 2 * int(N), (w, len(pts))
    return pts


def deals(pts):
    """每一副牌：(先手的牌组, 后手的牌组, 局号) → A 在两个座位上的得分之和"""
    d, seen = {}, Counter()
    for (i, j, f, k), v in pts.items():
        key = (i, j, k) if f == "1" else (j, i, k)
        d[key] = d.get(key, 0) + v
        seen[key] += 1
    assert set(seen.values()) == {2}
    return d


def main():
    print(f"目录 {DIR}，种子 {SEED}，每一格每种先后手 {N} 局\n")
    print("## 对局\n")
    print("| 组 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间（描述） | 逐副 95% 区间（描述） | "
          "两局不一样的副（A 占便宜 / 吃亏） | 符号翻转检验 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    ps, gs = {}, {}
    for w in GROUPS:
        if not (DIR / f"{w}.txt").exists():
            print(f"| {w} | 还没跑 |")
            continue
        wi, lo_, dr, wlo, whi, secs = read_bench(w)
        pts = games(w)
        gs[w] = pts
        d = deals(pts)
        xs = [v / 4 for v in d.values()]
        n = len(xs)
        m = sum(xs) / n
        sd = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1))
        se = sd / math.sqrt(n)
        p = signflip_p(xs)
        ps[w] = (p, m)
        up = sum(1 for x in xs if x > 0.5)
        down = sum(1 for x in xs if x < 0.5)
        rate = (2 * wi + dr) / (2 * (wi + lo_ + dr))
        print(f"| {w} | `{GROUPS[w][0]}` | `{GROUPS[w][1]}` | {wi} / {lo_} / {dr} | {100 * rate:.2f}% | [{wlo}, {whi}] | "
              f"[{100 * (m - 1.96 * se):.2f}, {100 * (m + 1.96 * se):.2f}] | "
              f"{up + down}（{up} / {down}） | {fmt_p(p)} | {secs} 秒 |")
    print()
    tested = [w for w in TESTED if w in ps]
    if tested:
        print("### Holm（α = 0.05，P1 到 P3，用符号翻转检验的 p）\n")
        if len(tested) < len(TESTED):
            print(f"（还没跑完：只有 {'、'.join(tested)}）\n")
        order = sorted(tested, key=lambda w: ps[w][0])
        stop = False
        for r, w in enumerate(order):
            thr = 0.05 / (len(TESTED) - r)
            p, m = ps[w]
            ok = (not stop) and p < thr
            if not ok:
                stop = True
            verdict = ("显著，A 更好" if m > 0.5 else "显著，A 更差") if ok else "不显著"
            print(f"- {w}：p = {fmt_p(p)}，门槛 {thr:.4f}，{verdict}")
        print()
    if not gs:
        return

    print("## 按牌组分开（描述）\n")
    print("一副牌里 A 和 B 都用过这两套牌（各坐一次先手），所以牌组本身的强弱抵消了。下面是有这套牌的副上 A 的平均分"
          "（两套牌一样的副只算一次）。\n")
    ds = {w: deals(pts) for w, pts in gs.items()}
    print("| 牌组 | " + " | ".join(ds) + " |")
    print("|---|" + "---|" * len(ds))
    for j in range(16):
        cells = []
        for w, d in ds.items():
            vs = [v for (p_, q_, k), v in d.items() if j in (p_, q_)]
            cells.append(f"{100 * sum(vs) / (4 * len(vs)):.2f}%")
        print(f"| {DECKS[j]} | " + " | ".join(cells) + " |")
    print()

    print("### 按有没有奥秘猜不准的牌组分开（描述）\n")
    print("| 组 | 有控制法师或奥秘猎人的副 | 别的副 |")
    print("|---|---|---|")
    for w, d in ds.items():
        a = [v for (p_, q_, k), v in d.items() if {p_, q_} & UNSURE]
        b = [v for (p_, q_, k), v in d.items() if not {p_, q_} & UNSURE]
        print(f"| {w} | {100 * sum(a) / (4 * len(a)):.2f}%（{len(a)} 副） | {100 * sum(b) / (4 * len(b)):.2f}%（{len(b)} 副） |")
    print()

if __name__ == "__main__":
    main()

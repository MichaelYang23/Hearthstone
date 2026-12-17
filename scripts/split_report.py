"""汇总「第 15 条的提升从哪来」的预注册实验（`data/bench/PREREG-split.md`）。

用法：`python3 -I scripts/split_report.py [目录 [种子 局数]]`（在仓库根目录运行；目录默认 `data/bench/split`，
种子和每一格每种先后手的局数默认是正式的 20261248 和 80，冒烟测试时换成别的）。

九组对局，B 都是不加前缀的 AI（`xp-X`），A 在它前面加一个前缀：
`xhd-`（D 组，只在补全时用记录）、`xhl-`（L 组，只在找斩杀时用记录）、`xh-`（F 组，两处都用，第 15 条的 AI）；
X 是三种 AI（1：网络加推演，2：只用网络，3：`q-look`）。

* 每组读 `组名.txt` 里 `BENCH` 开头的一行（Wilson 区间，描述），再从 `parts/组名-*.txt` 的 `GAME` 行逐副算：
  一副牌是同样的开局让 A 和 B 各坐一次先手；这副牌 A 的得分 = 两局 A 的得分之和 / 4（0、1/4、1/2、3/4、1）。
  **判断用逐副的精确符号翻转检验**（双侧）：每副牌的得分减 1/2，把每一副的正负号随机翻转，
  算「总和的绝对值不小于实际的」的概率（所有 2^k 种翻转，k 是两局结果不一样的副数；精确地数，不用近似）。
* 主要的六组（D1 到 D3、L1 到 L3）一起做 Holm 校正；F1 到 F3（复现第 15 条）另外一起做 Holm 校正。
* 九组用同一个种子，开局一样，B 也一样，所以同一种 AI 的三组可以逐副对照（描述）：
  每组的净多赢的副数（A 占便宜的副数减吃亏的），D、L 占 F 的几成；同一副牌上 F 和 D（F 和 L）的得分一不一样，
  F 减 D 的逐副差的符号翻转检验（只作描述）。
"""

import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "split"
SEED = sys.argv[2] if len(sys.argv) > 2 else "20261248"
N = sys.argv[3] if len(sys.argv) > 3 else "80"

CAP = "89"
AIS = {"1": "xp-ev3-q-look:12:8:4:vr", "2": "xp-ei3-q-look", "3": "xp-q-look"}
AI_NAME = {"1": "网络加推演", "2": "只用网络", "3": "q-look"}
PREFIX = {"D": "xhd-", "L": "xhl-", "F": "xh-"}
KIND = {"D": "只在补全时用记录", "L": "只在找斩杀时用记录", "F": "两处都用（第 15 条）"}
GROUPS = {k + x: (PREFIX[k] + AIS[x], AIS[x], N, SEED) for k in "DLF" for x in "123"}
PRIMARY = ["D1", "D2", "D3", "L1", "L2", "L3"]
REPLICATE = ["F1", "F2", "F3"]
# 十六套牌的名字（`pool16` 的顺序）
DECKS = ["快攻猎人", "控制法师", "中速战士", "圣盾骑士", "奥秘猎人", "节奏法师", "控制战士", "快攻骑士",
         "快攻德鲁伊", "控制牧师", "节奏潜行者", "动物园术士", "控制德鲁伊", "节奏牧师", "控制潜行者", "控制术士"]
# 奥秘有不止一种可能的两套牌：控制法师（寒冰护体、寒冰屏障）、奥秘猎人（爆炸陷阱、毒蛇陷阱、狙击）
MAGE, HUNTER = 1, 4
UNSURE = {MAGE, HUNTER}
# 对局只打至少一边用这两套牌之一的组合（`bench … decks=1,4`）：16 × 16 − 14 × 14 = 60 种
SEL_LINE = "只打至少一边用这几套牌之一的组合：控制法师、奥秘猎人"
PAIRS = [(i, j) for i in range(16) for j in range(16) if {i, j} & UNSURE]


def phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def pval(m, se):
    return 2 * (1 - phi(abs(m - 0.5) / se)) if se > 0 else (0.0 if m != 0.5 else 1.0)


def fmt_p(p):
    return f"{p:.3g}" if p >= 1e-4 else f"{p:.1e}"


def signflip(us):
    """精确的符号翻转检验（双侧）：`us` 是每副的整数分（0 不算）"""
    us = [u for u in us if u != 0]
    if not us:
        return 1.0
    dist = {0: 1}
    for u in us:
        nd = Counter()
        for t, c in dist.items():
            nd[t + u] += c
            nd[t - u] += c
        dist = nd
    obs = abs(sum(us))
    return sum(c for t, c in dist.items() if abs(t) >= obs) / 2 ** len(us)


def signflip_p(xs):
    """每副的得分（0、1/4、…、1）减 1/2 的符号翻转检验"""
    return signflip([round(4 * (x - 0.5)) for x in xs])


def read_bench(w):
    path = DIR / f"{w}.txt"
    t = path.read_text(encoding="utf-8")
    a_, b_, n_, seed_ = GROUPS[w]
    if "牌池：16 套牌" not in t or SEL_LINE not in t:
        raise SystemExit(f"{path}：牌池或者组合不对")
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
    assert all((i, j) in PAIRS for (i, j, _f, _k) in pts), w
    d, seen = {}, Counter()
    for (i, j, f, k), v in pts.items():
        key = (i, j, k) if f == "1" else (j, i, k)
        d[key] = d.get(key, 0) + v
        seen[key] += 1
    assert set(seen.values()) == {2}, w
    return d


def holm(names, ps, title):
    tested = [w for w in names if w in ps]
    if not tested:
        return
    print(f"### Holm（α = 0.05，{title}，用符号翻转检验的 p）\n")
    if len(tested) < len(names):
        print(f"（还没跑完：只有 {'、'.join(tested)}）\n")
    order = sorted(tested, key=lambda w: ps[w][0])
    stop = False
    for r, w in enumerate(order):
        thr = 0.05 / (len(names) - r)
        p, m = ps[w]
        ok = (not stop) and p < thr
        if not ok:
            stop = True
        verdict = ("显著，A 更好" if m > 0.5 else "显著，A 更差") if ok else "不显著"
        print(f"- {w}：p = {fmt_p(p)}，门槛 {thr:.4f}，{verdict}")
    print()


def which(key):
    i, j, _k = key
    s = {i, j} & UNSURE
    return "两套都有" if s == UNSURE else ("只有奥秘猎人" if HUNTER in s else "只有控制法师")


def main():
    print(f"目录 {DIR}，种子 {SEED}，每一格每种先后手 {N} 局\n")
    print("## 对局\n")
    print("| 组 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间（描述） | 逐副 95% 区间（描述） | "
          "两局不一样的副（A 占便宜 / 吃亏） | 符号翻转检验 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    ps, ds = {}, {}
    for w in GROUPS:
        if not (DIR / f"{w}.txt").exists():
            print(f"| {w} | 还没跑 |")
            continue
        wi, lo_, dr, wlo, whi, secs = read_bench(w)
        d = deals(w)
        ds[w] = d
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
    holm(PRIMARY, ps, "主要的六组 D1 到 D3、L1 到 L3")
    holm(REPLICATE, ps, "复现第 15 条的三组 F1 到 F3")

    print("## 逐副对照（描述）\n")
    print("同一种 AI 的三组开局一样、B 一样。净多赢 = A 占便宜的副数 − 吃亏的副数（每副的得分 1 或 3/4 算占便宜）。\n")
    print("| AI | F 净多赢 | D 净多赢（占 F） | L 净多赢（占 F） | F 和 D 得分一样的副 | F 和 L 得分一样的副 | "
          "F − D 逐副差的符号翻转 p | F − L 逐副差的符号翻转 p |")
    print("|---|---|---|---|---|---|---|---|")
    for x in "123":
        f, dd, ll = (ds.get(k + x) for k in "FDL")
        if f is None or dd is None or ll is None:
            print(f"| {AI_NAME[x]} | 还没跑完 |")
            continue
        assert f.keys() == dd.keys() == ll.keys()

        def net(d):
            return sum(1 for v in d.values() if v > 2) - sum(1 for v in d.values() if v < 2)

        nf, nd, nl = net(f), net(dd), net(ll)
        share = (lambda v: f"{v}（{v / nf:.0%}）" if nf else f"{v}")
        same_d = sum(1 for k in f if f[k] == dd[k])
        same_l = sum(1 for k in f if f[k] == ll[k])
        p_fd = signflip([f[k] - dd[k] for k in f])
        p_fl = signflip([f[k] - ll[k] for k in f])
        print(f"| {AI_NAME[x]} | {nf} | {share(nd)} | {share(nl)} | {same_d} / {len(f)} | {same_l} / {len(f)} | "
              f"{fmt_p(p_fd)} | {fmt_p(p_fl)} |")
    print()

    print("### 按哪套牌有不确定的奥秘分开（描述，A 占便宜 / 吃亏的副数）\n")
    cats = ["只有奥秘猎人", "只有控制法师", "两套都有"]
    print("| 组 | " + " | ".join(cats) + " |")
    print("|---|" + "---|" * len(cats))
    for w, d in ds.items():
        c = Counter()
        for k, v in d.items():
            if v > 2:
                c[(which(k), "+")] += 1
            elif v < 2:
                c[(which(k), "-")] += 1
        print(f"| {w} | " + " | ".join(f"{c[(t, '+')]} / {c[(t, '-')]}" for t in cats) + " |")
    print()

    print("### L 组两局结果不一样的副（描述）\n")
    print("| 组 | 先手的牌组 | 后手的牌组 | 局号 | 这副牌 A 的得分 | 同一副牌 F 组 A 的得分 |")
    print("|---|---|---|---|---|---|")
    for x in "123":
        w = "L" + x
        if w not in ds:
            continue
        for (i, j, k), v in sorted(ds[w].items()):
            if v != 2:
                fv = ds.get("F" + x, {}).get((i, j, k))
                print(f"| {w} | {DECKS[i]} | {DECKS[j]} | {k} | {v / 4:g} | {'' if fv is None else f'{fv / 4:g}'} |")
    print()


if __name__ == "__main__":
    main()

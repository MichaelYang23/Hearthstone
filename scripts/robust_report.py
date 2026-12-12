"""汇总「不管对手是哪个奥秘都能斩杀」的预注册实验（`data/bench/PREREG-robust.md`）。

用法：`python3 -I scripts/robust_report.py [目录]`（在仓库根目录运行；目录默认 `data/bench/robust`）。

* 对局 H1 到 H3：读 `组名.txt` 里 `BENCH` 开头的一行（Wilson 区间，描述），再从 `parts/组名-*.txt` 的 `GAME` 行逐副算：
  一副牌是同样的开局让 A 和 B 各坐一次先手；这副牌 A 的得分 = 两局 A 的得分之和 / 4（0、1/4、1/2、3/4、1）。
  **判断用逐副的精确符号翻转检验**（双侧）：每副牌的得分减 1/2，把每一副的正负号随机翻转，
  算「总和的绝对值不小于实际的」的概率（所有 2^k 种翻转，k 是两局结果不一样的副数；精确地数，不用近似）。
  H1 到 H3 一起做 Holm 校正。
  逐副的平均分 ± 1.96 × 标准误差（第 12 条用的正态近似）照样列出来，只作描述。
  也列出两局结果不一样的副有几个、A 占便宜的和吃亏的各几个，和其中有没有控制法师或奥秘猎人（描述）。
* 奥秘猜不准时的斩杀检查 M（描述）：读 `parts/M-*.txt` 的 `SEC` 行（`lake exe secrets` 的输出）。
  自己打自己时，`(i, j, 先手, k)` 和 `(j, i, 后手, k)` 是同一局，所以只数先手那一份（`f = 1`）。
"""

import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "robust"

CAP = "89"
_S = "20261243"
_N = "80"
# 组：A、B、每一格每种先后手的局数、基准种子
GROUPS = {"H1": ("xs-ev3-q-look:12:8:4:vr", "xl-ev3-q-look:12:8:4:vr", _N, _S),
          "H2": ("xs-ei3-q-look", "xl-ei3-q-look", _N, _S),
          "H3": ("xs-q-look", "xl-q-look", _N, _S)}
TESTED = ["H1", "H2", "H3"]
# 斩杀检查：两边的 AI、种子、每一格每种先后手的局数
MEASURE = ("xl-ev3-q-look:12:8:4:vr", "20261242", "5")
# 十六套牌的名字（`pool16` 的顺序）
DECKS = ["快攻猎人", "控制法师", "中速战士", "圣盾骑士", "奥秘猎人", "节奏法师", "控制战士", "快攻骑士",
         "快攻德鲁伊", "控制牧师", "节奏潜行者", "动物园术士", "控制德鲁伊", "节奏牧师", "控制潜行者", "控制术士"]
# 奥秘有不止一种可能的两套牌：控制法师（寒冰护体、寒冰屏障）、奥秘猎人（爆炸陷阱、毒蛇陷阱、狙击）
UNSURE = {1, 4}
# 对局只打至少一边用这两套牌之一的组合（`bench … decks=1,4`）：16 × 16 − 14 × 14 = 60 种
SEL_LINE = "只打至少一边用这几套牌之一的组合：控制法师、奥秘猎人"
PAIRS = [(i, j) for i in range(16) for j in range(16) if {i, j} & UNSURE]


def phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def pval(m, se):
    return 2 * (1 - phi(abs(m - 0.5) / se)) if se > 0 else (0.0 if m != 0.5 else 1.0)


def fmt_p(p):
    return f"{p:.3g}" if p >= 1e-4 else f"{p:.1e}"


def signflip_p(xs):
    """精确的符号翻转检验（双侧）：`xs` 是每副的得分（0、1/4、…、1）"""
    us = [round(4 * (x - 0.5)) for x in xs if x != 0.5]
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
    for f in sorted((DIR / "parts").glob(f"{w}-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "GAME":
                key = (int(x[1]), int(x[2]), x[3], int(x[4]))
                assert key not in pts, (w, key)
                pts[key] = int(x[5])
    assert len(pts) == len(PAIRS) * 2 * int(GROUPS[w][2]), (w, len(pts))
    assert all((i, j) in PAIRS for (i, j, _f, _k) in pts), w
    d, seen = {}, Counter()
    for (i, j, f, k), v in pts.items():
        key = (i, j, k) if f == "1" else (j, i, k)
        d[key] = d.get(key, 0) + v
        seen[key] += 1
    assert set(seen.values()) == {2}, w
    return d


def bench_part():
    print("## 对局\n")
    print("| 组 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间（描述） | 逐副：平均 | 逐副 95% 区间（描述） | 正态近似 p（描述） | 两局不一样的副（A 占便宜 / 吃亏） | 符号翻转检验 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    ps, diff = {}, {}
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
        pn = pval(m, se)
        p = signflip_p(xs)
        ps[w] = (p, m, m - 1.96 * se, m + 1.96 * se)
        up = sum(1 for x in xs if x > 0.5)
        down = sum(1 for x in xs if x < 0.5)
        diff[w] = [(key, v / 4) for key, v in d.items() if v != 2]
        rate = (2 * wi + dr) / (2 * (wi + lo_ + dr))
        print(f"| {w} | `{GROUPS[w][0]}` | `{GROUPS[w][1]}` | {wi} / {lo_} / {dr} | {100 * rate:.2f}% | [{wlo}, {whi}] | "
              f"{100 * m:.2f}% | [{100 * (m - 1.96 * se):.2f}, {100 * (m + 1.96 * se):.2f}] | {fmt_p(pn)} | "
              f"{up + down}（{up} / {down}） | {fmt_p(p)} | {secs} 秒 |")
    print()
    tested = [w for w in TESTED if w in ps]
    if tested:
        print("### Holm（α = 0.05，H1 到 H3，用符号翻转检验的 p）\n")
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
    if diff:
        print("### 两局结果不一样的副（描述）\n")
        print("| 组 | 先手的牌组 | 后手的牌组 | 局号 | 这副牌 A 的得分 |")
        print("|---|---|---|---|---|")
        for w, ds in diff.items():
            for (i, j, k), x in sorted(ds):
                print(f"| {w} | {DECKS[i]} | {DECKS[j]} | {k} | {x:g} |")
        print()


def measure_part():
    ai, seed, n = MEASURE
    files = sorted((DIR / "parts").glob("M-*.txt"))
    if not files:
        print(f"## 奥秘猜不准时的斩杀检查 M（`{ai}` 自己打自己）：还没跑\n")
        return
    rows, secs = [], 0
    for f in files:
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "SECRETS":
                assert (x[3], x[4], x[5], x[6]) == (ai, ai, seed, n), (f, x[3:7])
            if line.startswith("耗时"):
                secs += int(re.search(r"(\d+)", line).group(1))
            if x[0] != "SEC" or x[3] != "1":
                continue
            i, j, first = int(x[1]), int(x[2]), int(x[6])
            rows.append(dict(opp=j if first == 1 else i, hp=int(x[7]), nw=int(x[8]), tin=int(x[9]), src=int(x[10]),
                             rob=int(x[11]), tru=int(x[12]), r=int(x[13]), rn=int(x[14]), te=int(x[15]), won=int(x[16])))
    games = 16 * 16 * int(n)
    print(f"## 奥秘猜不准时的斩杀检查 M（`{ai}` 自己打自己，描述）\n")
    print(f"{games} 局（每一局只数一次），对手的生命加护甲不超过 30、对手的奥秘有不止一种可能的回合开始 {len(rows)} 个；"
          f"对手真正的奥秘在可能的世界里的 {sum(r['tin'] for r in rows)} 个。16 段加起来 {secs} 秒。\n")
    c = Counter(DECKS[r["opp"]] for r in rows)
    print("对手的牌组：" + "，".join(f"{k} {v}" for k, v in c.most_common()) + "\n")
    print("| | 回合开始 | 这回合赢了 |")
    print("|---|---|---|")
    line = [r for r in rows if r["src"] > 0]
    notrob = [r for r in line if r["rob"] == 0]
    nosafe = [r for r in notrob if r["r"] != 1]
    groups = [
        ("`xl-` 会打一串斩杀（补全的局面上）", line),
        ("　其中 `findLethalAI` 找到的", [r for r in line if r["src"] == 1]),
        ("　其中 `exactLethal` 找到的", [r for r in line if r["src"] == 2]),
        ("　这一串在每个可能的世界里都是斩杀（`xr-`、`xs-` 也打它）", [r for r in line if r["rob"] == 1]),
        ("　不是，但有万全之策（`xr-`、`xs-` 改打万全之策）", [r for r in notrob if r["r"] == 1]),
        ("　　其中换上真正的奥秘，`xl-` 那一串也是斩杀", [r for r in notrob if r["r"] == 1 and r["tru"] == 1]),
        ("　不是，也找不到万全之策（`xr-` 照样打；`xs-` 不走捷径，照常搜索）", nosafe),
        ("　　其中换上真正的奥秘还是斩杀", [r for r in nosafe if r["tru"] == 1]),
        ("　　其中换上真正的奥秘就不是斩杀了", [r for r in nosafe if r["tru"] == 0]),
        ("　　　其中换上真正的奥秘，这回合怎么打都斩杀不了", [r for r in nosafe if r["tru"] == 0 and r["te"] == 0]),
        ("　　　其中换上真正的奥秘，有没有斩杀不知道（试满 10 万个）", [r for r in nosafe if r["tru"] == 0 and r["te"] == 2]),
        ("`xl-` 没有斩杀可打", [r for r in rows if r["src"] == 0]),
        ("　其中换上真正的奥秘有斩杀", [r for r in rows if r["src"] == 0 and r["te"] == 1]),
        ("　其中有万全之策（`xr-`、`xs-` 会打它）", [r for r in rows if r["src"] == 0 and r["r"] == 1]),
    ]
    for name, rs in groups:
        print(f"| {name} | {len(rs)} | {sum(r['won'] for r in rs)} |")
    print()
    cr = Counter(r["r"] for r in rows)
    ns = sorted(r["rn"] for r in rows)
    if ns:
        q = lambda p_: ns[min(len(ns) - 1, int(p_ * len(ns)))]
        print(f"万全之策：有 {cr[1]}、没有 {cr[0]}、不知道（试满 10 万次）{cr[2]}；"
              f"试的次数：中位 {q(.5)}、90% {q(.9)}、平均 {sum(ns) / len(ns):.0f}、最多 {ns[-1]}。")
        cw = Counter(r["nw"] for r in rows)
        print("世界数：" + "，".join(f"{k} 个世界 {v} 次" for k, v in sorted(cw.items())) + "\n")


if __name__ == "__main__":
    print("# 「不管对手是哪个奥秘都能斩杀」的汇总\n")
    bench_part()
    measure_part()

"""汇总「对手的奥秘跟着对局的经过更新」的预注册实验（`data/bench/PREREG-hist.md`）。

用法：`python3 -I scripts/hist_report.py [目录]`（在仓库根目录运行；目录默认 `data/bench/hist`）。

* 对局 H1 到 H3（A 是加了 `xh-` 的 AI，B 是同一个 AI 不加）：读 `组名.txt` 里 `BENCH` 开头的一行（Wilson 区间，描述），
  再从 `parts/组名-*.txt` 的 `GAME` 行逐副算：一副牌是同样的开局让 A 和 B 各坐一次先手；
  这副牌 A 的得分 = 两局 A 的得分之和 / 4（0、1/4、1/2、3/4、1）。
  **判断用逐副的精确符号翻转检验**（双侧）：每副牌的得分减 1/2，把每一副的正负号随机翻转，
  算「总和的绝对值不小于实际的」的概率（所有 2^k 种翻转，k 是两局结果不一样的副数；精确地数，不用近似）。
  H1 到 H3 一起做 Holm 校正。逐副的平均分 ± 1.96 × 标准误差照样列出来，只作描述。
  也列出两局结果不一样的副有几个、A 占便宜的和吃亏的各几个（描述）。
* 奥秘猜不准时的斩杀检查 M（描述）：读 `parts/M-*.txt` 的 `SEC` 行（`lake exe secrets … prob=1 hist=1` 的输出）。
  自己打自己时，`(i, j, 先手, k)` 和 `(j, i, 后手, k)` 是同一局，所以只数先手那一份（`f = 1`）。
"""

import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "hist"

CAP = "89"
_S = "20261247"
_N = "80"
# 组：A、B、每一格每种先后手的局数、基准种子
GROUPS = {"H1": ("xh-xp-ev3-q-look:12:8:4:vr", "xp-ev3-q-look:12:8:4:vr", _N, _S),
          "H2": ("xh-xp-ei3-q-look", "xp-ei3-q-look", _N, _S),
          "H3": ("xh-xp-q-look", "xp-q-look", _N, _S)}
TESTED = ["H1", "H2", "H3"]
# 斩杀检查：两边的 AI、种子、每一格每种先后手的局数
MEASURE = ("xh-xp-ev3-q-look:12:8:4:vr", "20261246", "5")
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
                assert (x[3], x[4], x[5], x[6]) == (ai, ai, seed, n) and x[-2:] == ["prob=1", "hist=1"], (f, x[3:7])
            if line.startswith("耗时"):
                secs += int(re.search(r"(\d+)", line).group(1))
            if x[0] != "SEC" or x[3] != "1":
                continue
            assert len(x) == 24, (f, len(x))
            i, j, first = int(x[1]), int(x[2]), int(x[6])
            rows.append(dict(opp=j if first == 1 else i, hp=int(x[7]), nw=int(x[8]), tin=int(x[9]), src=int(x[10]),
                             rob=int(x[11]), tru=int(x[12]), r=int(x[13]), rn=int(x[14]), te=int(x[15]),
                             tot=int(x[16]), pc=int(x[17]), pv=int(x[18]), pn=int(x[19]), xw=int(x[20]),
                             nall=int(x[21]), inb=int(x[22]), won=int(x[23])))
    games = 16 * 16 * int(n)
    print(f"## 奥秘猜不准时的斩杀检查 M（`{ai}` 自己打自己，描述）\n")
    print(f"{games} 局（每一局只数一次），对手的生命加护甲不超过 30、按以前的办法对手的奥秘有不止一种可能的回合开始 {len(rows)} 个。"
          f"16 段加起来 {secs} 秒。\n")
    c = Counter(DECKS[r["opp"]] for r in rows)
    print("对手的牌组：" + "，".join(f"{k} {v}" for k, v in c.most_common()) + "\n")
    print(f"**记录没有去掉真正的奥秘**（证明说的事，这里在对局里再数一遍）：对手真正的奥秘在记着的组里的 "
          f"{sum(r['inb'] for r in rows)} 个，在筛过的世界里的 {sum(r['tin'] for r in rows)} 个。\n")
    cw = Counter((r["nall"], r["nw"]) for r in rows)
    print("| 以前的世界数 | 筛过以后的世界数 | 回合开始 |")
    print("|---|---|---|")
    for (a, b), v in sorted(cw.items()):
        print(f"| {a} | {b} | {v} |")
    print()
    one = [r for r in rows if r["nw"] == 1]
    fewer = [r for r in rows if r["nw"] < r["nall"]]
    print(f"筛过以后世界变少的 {len(fewer)} 个，其中只剩一个世界（对手的奥秘猜准了）的 {len(one)} 个。\n")
    multi = [r for r in rows if r["nw"] > 1]
    known = [r for r in multi if r["pc"] == 1]
    unk = [r for r in multi if r["pc"] == 2]
    full = [r for r in known if r["pv"] == r["tot"]]
    part = [r for r in known if 0 < r["pv"] < r["tot"]]
    zero = [r for r in known if r["pv"] == 0]
    one_x = [r for r in one if r["src"] > 0]
    print("| 筛过以后 | 回合开始 | 这回合赢了 |")
    print("|---|---|---|")
    groups = [
        ("只剩一个世界", one),
        ("　其中 `xl-` 有一串可打", one_x),
        ("　其中这一串换上真正的奥秘还是斩杀", [r for r in one_x if r["tru"] == 1]),
        ("还有不止一个世界、斩杀成功的概率最大是 1（万全之策）", full),
        ("还有不止一个世界、概率在 0 和 1 之间", part),
        ("　其中换上真正的奥秘有斩杀", [r for r in part if r["te"] == 1]),
        ("还有不止一个世界、概率是 0", zero),
        ("还有不止一个世界、不知道（试满 10 万次）", unk),
    ]
    for name, rs in groups:
        print(f"| {name} | {len(rs)} | {sum(r['won'] for r in rs)} |")
    print()
    print("**按记录算的概率准不准**（描述）：\n")
    if part:
        print(f"* 概率在 0 和 1 之间的 {len(part)} 个：按权重算的平均 {100 * sum(r['pv'] / r['tot'] for r in part) / len(part):.1f}%，"
              f"换上真正的奥秘以后这回合有斩杀的 {sum(r['te'] == 1 for r in part)} 个。")
    blind = [r for r in rows if r["src"] > 0 and r["rob"] == 0]
    if blind:
        print(f"* `xl-` 有一串、不是在每个（筛过的）世界里都斩杀的 {len(blind)} 个：那一串按权重算的平均 "
              f"{100 * sum(r['xw'] / r['tot'] for r in blind) / len(blind):.1f}%，换上真正的奥秘以后真的斩杀的 {sum(r['tru'] for r in blind)} 个。")
    print()
    ns = sorted(r["pn"] for r in rows)
    if ns:
        q = lambda p_: ns[min(len(ns) - 1, int(p_ * len(ns)))]
        print(f"概率最大的打法试的次数：中位 {q(.5)}、90% {q(.9)}、平均 {sum(ns) / len(ns):.0f}、最多 {ns[-1]}。\n")


if __name__ == "__main__":
    print("# 「对手的奥秘跟着对局的经过更新」的汇总\n")
    bench_part()
    measure_part()

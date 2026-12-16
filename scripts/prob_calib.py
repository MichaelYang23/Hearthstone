"""事后加看的（不在预注册里，只作描述）：第 14 条的斩杀检查 M 里，按权重算的「斩杀成功的概率」准不准。

用法：`python3 -I scripts/prob_calib.py [目录]`（在仓库根目录运行；目录默认 `data/bench/prob`）。

读 `parts/M-*.txt` 的 `SEC` 行（格式见 `Secrets.lean` 开头，`prob=1`），只数先手那一份（自己打自己时镜像的两局是同一局）。
世界的权重是 `Sim.secretWeights`：对手还没亮出来的牌里每种奥秘有几张，就按张数成正比地抽（和补全时一样）。比两件事：

* 概率最大的打法的概率在 0 和 1 之间的回合：这个概率的平均，和「换上对手真正的奥秘以后这回合有斩杀」的比例；
* `xl-` 有一串可打、又不是万全之策的回合：这一串不看结果地打的概率（斩杀的世界的权重之和 / 全部权重）的平均，
  和换上真正的奥秘以后这一串还是斩杀的比例。

都按对手的牌组分开列。
"""

import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "bench" / "prob"
DECKS = ["快攻猎人", "控制法师", "中速战士", "圣盾骑士", "奥秘猎人", "节奏法师", "控制战士", "快攻骑士",
         "快攻德鲁伊", "控制牧师", "节奏潜行者", "动物园术士", "控制德鲁伊", "节奏牧师", "控制潜行者", "控制术士"]


def rows():
    out = []
    for f in sorted((DIR / "parts").glob("M-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] != "SEC" or x[3] != "1":
                continue
            assert len(x) == 22, (f, len(x))
            i, j, first = int(x[1]), int(x[2]), int(x[6])
            out.append(dict(opp=j if first == 1 else i, src=int(x[10]), rob=int(x[11]), tru=int(x[12]), te=int(x[15]),
                            tot=int(x[16]), pc=int(x[17]), pv=int(x[18]), xw=int(x[20])))
    return out


def table(title, rs, p, hit, hit_name):
    print(f"### {title}\n")
    print(f"| 对手的牌组 | 回合开始 | 按权重算的概率（平均） | {hit_name} |")
    print("|---|---|---|---|")
    by = defaultdict(list)
    for r in rs:
        by[DECKS[r["opp"]]].append(r)
    for name, g in sorted(by.items()) + [("合计", rs)]:
        if g:
            print(f"| {name} | {len(g)} | {100 * sum(p(r) for r in g) / len(g):.1f}% | "
                  f"{sum(hit(r) for r in g)}（{100 * sum(hit(r) for r in g) / len(g):.1f}%） |")
    print()


if __name__ == "__main__":
    rs = rows()
    print("# 按权重算的斩杀成功的概率准不准（事后加看的，描述）\n")
    part = [r for r in rs if r["pc"] == 1 and 0 < r["pv"] < r["tot"]]
    table("概率最大的打法的概率在 0 和 1 之间的回合", part, lambda r: r["pv"] / r["tot"],
          lambda r: r["te"] == 1, "换上真正的奥秘以后这回合有斩杀")
    blind = [r for r in rs if r["src"] > 0 and r["rob"] == 0]
    table("`xl-` 有一串可打、这一串不是在每个世界里都斩杀的回合", blind, lambda r: r["xw"] / r["tot"],
          lambda r: r["tru"] == 1, "换上真正的奥秘以后这一串还是斩杀")

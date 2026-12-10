#!/bin/bash
# 「用特权信息造训练标签」和随机数、偷看的审计的预注册实验（data/bench/PREREG-priv.md）里的每一步。在仓库根目录运行：
#   scripts/run_priv.sh a1            审计：fgreedy 对 greedy（贪心的随机数泄漏）
#   scripts/run_priv.sh a2            审计：value-look:1:1 对 value-search（偷看自己牌库的顺序和对手的奥秘）
#   scripts/run_priv.sh train 种子    自我对战（和第 1 代同一批对局），再用特权标签学
#   scripts/run_priv.sh f1 种子 h     特权标签（往后看 h 轮）对同一个种子的第 1 代
#   scripts/run_priv.sh f2 种子 h     特权老师 对 公开老师（同一个 h）
# 环境变量 REC 是一个目录时，训练的对局记录也存一份（dump=，可以以后重新学，不进仓库）。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
M=data/models
SEED=20261210
mkdir -p "$M" data/learn/priv data/bench/priv
start=$(date +%s)
case $1 in
  a1)
    out=data/bench/priv/A1.txt
    "$BIN/bench" fgreedy greedy 40 $SEED > "$out.part" ;;
  a2)
    out=data/bench/priv/A2.txt
    "$BIN/bench" value-look:1:1 value-search 40 $SEED > "$out.part" ;;
  train)
    S=$2
    dump=()
    if [ -n "${REC:-}" ]; then dump=("dump=$REC/priv-$S.txt"); fi
    out=data/learn/priv/p-$S.txt
    "$BIN/learn" value-search 100 "$S" 1000 paired priv "save=$M/p-$S" "${dump[@]}" > "$out.part" ;;
  f1)
    S=$2; H=$3
    out=data/bench/priv/F1-$S.txt
    "$BIN/bench" pt-look g1-look 40 $SEED "models=pt:$M/p-$S.priv$H.tsv,g1:$M/g1-$S.full.tsv" > "$out.part" ;;
  f2)
    S=$2; H=$3
    out=data/bench/priv/F2-$S.txt
    "$BIN/bench" pt-look ot-look 40 $SEED "models=pt:$M/p-$S.priv$H.tsv,ot:$M/p-$S.obs$H.tsv" > "$out.part" ;;
  *) echo "不认识：$1" >&2; exit 2 ;;
esac
echo "耗时 $(( $(date +%s) - start )) 秒" >> "$out.part"
mv "$out.part" "$out"
tail -2 "$out"

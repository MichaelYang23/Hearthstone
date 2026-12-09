#!/bin/bash
# 探索（跑完 PREREG-paired.md 的对局以后加的，不是预注册的一部分，见 README）：
# 方向按对手分开、换算成胜率的倍数和常数项用每套牌的（`Learn.lean` 的 `mcal`）。在仓库根目录运行：
#   REC=记录的目录 scripts/run_mcal.sh fit 种子   用 `run_paired.sh train1` 存下的对局记录重新学（不再打对局），
#                                                 检查每套牌的和按对手分开的系数和第 1 代逐字节相同，存 data/models/g1-种子.mcal.tsv
#   scripts/run_mcal.sh bench 种子               m2-look 对 g1-look（和 E2 同一个基准种子、同样的局数）
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
S=$2
M=data/models
start=$(date +%s)
case $1 in
  fit)
    tmp=$(mktemp -d)
    out=data/learn/paired/mcal-$S.txt
    "$BIN/learn" value-search 100 "$S" 1000 paired matchup "from=${REC:?}/train1-$S.txt" "save=$tmp/x" > "$out.part"
    for k in base global full mfull; do cmp "$tmp/x.$k.tsv" "$M/g1-$S.$k.tsv"; done
    mv "$tmp/x.mcal.tsv" "$M/g1-$S.mcal.tsv"
    rm -r "$tmp" ;;
  bench)
    out=data/bench/paired/X-$S.txt
    "$BIN/bench" m2-look g1-look 40 20261209 "models=m2:$M/g1-$S.mcal.tsv,g1:$M/g1-$S.full.tsv" > "$out.part" ;;
  *) echo "不认识：$1" >&2; exit 2 ;;
esac
echo "耗时 $(( $(date +%s) - start )) 秒" >> "$out.part"
mv "$out.part" "$out"
tail -2 "$out"

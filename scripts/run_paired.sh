#!/bin/bash
# 「把成对学习做完整」的预注册实验（data/bench/PREREG-paired.md）里的每一步。在仓库根目录运行：
#   scripts/run_paired.sh train1 种子   第 1 代：value-search 的自我对战，成对的数据（也按对手分开学）
#   scripts/run_paired.sh train2 种子   第 2 代：用这个种子的第 1 代（每套牌、全部特征）打自我对战，数据种子是 种子 + 100
#   scripts/run_paired.sh e1|e2|e3 种子 评估（见 PREREG-paired.md）
# 环境变量 REC 是一个目录时，对局的记录也存一份（dump=，可以以后重新学，不进仓库）。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
S=$2
M=data/models
mkdir -p "$M" data/learn/paired data/bench/paired
dump=()
if [ -n "${REC:-}" ]; then dump=("dump=$REC/$1-$S.txt"); fi
start=$(date +%s)
case $1 in
  train1)
    out=data/learn/paired/g1-$S.txt
    "$BIN/learn" value-search 100 "$S" 1000 paired matchup "save=$M/g1-$S" "${dump[@]}" > "$out.part" ;;
  train2)
    out=data/learn/paired/g2-$S.txt
    "$BIN/learn" g1-search 100 $((S + 100)) 1000 paired matchup "save=$M/g2-$S" "models=g1:$M/g1-$S.full.tsv" "${dump[@]}" > "$out.part" ;;
  e1)
    out=data/bench/paired/E1-$S.txt
    "$BIN/bench" g1-look mvalue-look 40 20261209 "models=g1:$M/g1-$S.full.tsv" > "$out.part" ;;
  e2)
    out=data/bench/paired/E2-$S.txt
    "$BIN/bench" m1-look g1-look 40 20261209 "models=m1:$M/g1-$S.mfull.tsv,g1:$M/g1-$S.full.tsv" > "$out.part" ;;
  e3)
    out=data/bench/paired/E3-$S.txt
    "$BIN/bench" g2-look g1-look 40 20261209 "models=g2:$M/g2-$S.full.tsv,g1:$M/g1-$S.full.tsv" > "$out.part" ;;
  *) echo "不认识：$1" >&2; exit 2 ;;
esac
echo "耗时 $(( $(date +%s) - start )) 秒" >> "$out.part"
mv "$out.part" "$out"
tail -2 "$out"

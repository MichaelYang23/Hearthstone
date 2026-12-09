#!/bin/bash
# 「扩卡池」的预注册实验（data/bench/PREREG-pool.md）的每一步。在仓库根目录运行，先 lake build learn bench：
#   scripts/run_pool.sh train          十六套牌上的成对学习（value-search 自我对战，每一对牌组每种先后手 50 局，种子 5601），
#                                      系数存在 data/models/q16-5601.*.tsv，输出在 data/learn/pool/q16-5601.txt
#   scripts/run_pool.sh transfer       迁移的系数：原来八套牌用 pfull 的（g1-5401.full.tsv），新的八套牌用它们的平均，
#                                      存在 data/models/t16.full.tsv
#   scripts/run_pool.sh K1|K2|K3|K4    一组对局，分 16 段跑，每段存在 data/bench/pool/parts/，被打断以后再运行就接着跑，
#                                      16 段都在时合起来（bench from=…），和一次跑完逐字节相同
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
TRAIN_SEED=5601
TRAIN_N=50
SEED16=20261217
SEED8=20261218
M=16
Q=data/models/q16-$TRAIN_SEED.full.tsv
T=data/models/t16.full.tsv

case ${1:-} in
  train)
    mkdir -p data/learn/pool
    out=data/learn/pool/q16-$TRAIN_SEED.txt
    start=$(date +%s)
    "$BIN/learn" value-search $TRAIN_N $TRAIN_SEED 1000 paired pool=16 "save=data/models/q16-$TRAIN_SEED" > "$out.part"
    echo "耗时 $(( $(date +%s) - start )) 秒" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  transfer)
    python3 -I scripts/pool_transfer.py data/models/g1-5401.full.tsv "$T"
    ;;
  K1|K2|K3|K4)
    case $1 in
      K1) A=q-look; B=pfull-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q") ;;
      K2) A=t-look; B=pfull-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=t:$T") ;;
      K3) A=q-look; B=t-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q,t:$T") ;;
      K4) A=q-look; B=pfull-look; N=80; S=$SEED8; EXTRA=("models=q:$Q") ;;
    esac
    P=data/bench/pool/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" $N $S "${EXTRA[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=data/bench/pool/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_pool.sh train|transfer|K1|K2|K3|K4" >&2; exit 2 ;;
esac

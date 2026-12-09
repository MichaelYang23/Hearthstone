#!/bin/bash
# 「小网络给候选计划打分」的预注册实验（data/bench/PREREG-net.md）的每一步。在仓库根目录运行，先 lake build rl bench：
#   scripts/run_net.sh teacher   老师（pfull-look:12:8）自我对战造蒸馏的数据，分 16 段、4 段同时跑，
#                                存在 data/nets/teacher/（太大，不进 git）；已经跑完的段跳过
#   scripts/run_net.sh distill   蒸馏，输出在 data/nets/dst/
#   scripts/run_net.sh ppo       PPO，输出在 data/nets/ppo/；每次迭代存检查点，被打断以后再运行就接着跑
#   scripts/run_net.sh N1|N2|N3  一组对局，分 16 段跑，每段存在 data/bench/net/parts/，被打断以后再运行就接着跑，
#                                16 段都在时合起来（bench from=…），和一次跑完逐字节相同
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
TEACHER_SEED=20261214
TEACHER_GAMES=9600
PPO_SEED=20261215
PPO_ITERS=PPOITERS
PPO_GAMES=768
BENCH_SEED=20261216
M=16
T=data/nets/teacher

case ${1:-} in
  teacher)
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || echo "$K"; done |
      xargs -r -P 4 -I{} "$BIN/rl" teacher $TEACHER_SEED $TEACHER_GAMES "part={}/$M" "out=$T/t{}"
    echo "老师的数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  distill)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || { echo "缺 $T/t$K" >&2; exit 2; }; done
    python3 -I scripts/netlearn.py distill data/nets/dst $(for K in $(seq 0 $((M - 1))); do echo "$T/t$K"; done)
    ;;
  ppo)
    python3 -I scripts/netlearn.py ppo data/nets/ppo data/nets/dst $PPO_SEED $PPO_ITERS $PPO_GAMES
    ;;
  N1|N2|N3)
    case $1 in
      N1) A=dst-pfull-look; B=pfull-look; NETS=nets=dst:data/nets/dst/policy.tsv ;;
      N2) A=dst-pfull-look; B=pfull-look:12:8; NETS=nets=dst:data/nets/dst/policy.tsv ;;
      N3) A=ppo-pfull-look; B=dst-pfull-look; NETS=nets=dst:data/nets/dst/policy.tsv,ppo:data/nets/ppo/policy.tsv ;;
    esac
    P=data/bench/net/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" 80 $BENCH_SEED "$NETS" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=data/bench/net/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_net.sh teacher|distill|ppo|N1|N2|N3" >&2; exit 2 ;;
esac

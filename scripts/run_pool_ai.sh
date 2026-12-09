#!/bin/bash
# 「推断对手的 AI 和小网络扩到十六套牌」的预注册实验（data/bench/PREREG-pool-ai.md）的每一步。
# 在仓库根目录运行，先 lake build rl bench simulate：
#   scripts/run_pool_ai.sh guess     十六套牌上推断对手卡组有多快（描述），输出在 data/sim/guess-search-100-4101-all16.txt
#   scripts/run_pool_ai.sh teacher   老师（q-look:12:8，十六套牌）自我对战造蒸馏的数据，分 16 段、4 段同时跑，
#                                    存在 data/nets/p16-teacher/（太大，不进 git）；已经跑完的段跳过
#   scripts/run_pool_ai.sh distill   蒸馏，输出在 data/nets/p16-dst/
#   scripts/run_pool_ai.sh ppo       PPO，输出在 data/nets/p16-ppo/；每次迭代存检查点，被打断以后再运行就接着跑
#   scripts/run_pool_ai.sh P1|…|P6   一组对局，分 16 段跑，每段存在 data/bench/pool-ai/parts/，被打断以后再运行就接着跑，
#                                    16 段都在时合起来（bench from=…），和一次跑完逐字节相同
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
TEACHER_SEED=20261219
TEACHER_GAMES=10240
PPO_SEED=20261220
PPO_ITERS=200
PPO_GAMES=768
SEED16=20261221
SEED8=20261222
M=16
Q=data/models/q16-5601.full.tsv
T=data/nets/p16-teacher
BASE=(pool=16 base=q-look "models=q:$Q")
DST=data/nets/p16-dst/policy.tsv
PPO=data/nets/p16-ppo/policy.tsv

case ${1:-} in
  guess)
    out=data/sim/guess-search-100-4101-all16.txt
    "$BIN/simulate" guess search 100 4101 all16 > "$out.part"; mv "$out.part" "$out"; head -12 "$out"
    ;;
  teacher)
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || echo "$K"; done |
      xargs -r -P 4 -I{} "$BIN/rl" teacher $TEACHER_SEED $TEACHER_GAMES "${BASE[@]}" "part={}/$M" "out=$T/t{}"
    echo "老师的数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  distill)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || { echo "缺 $T/t$K" >&2; exit 2; }; done
    start=$(date +%s)
    python3 -I scripts/netlearn.py distill data/nets/p16-dst $(for K in $(seq 0 $((M - 1))); do echo "$T/t$K"; done)
    echo "蒸馏：$(( $(date +%s) - start )) 秒"
    ;;
  ppo)
    start=$(date +%s)
    python3 -I scripts/netlearn.py ppo data/nets/p16-ppo data/nets/p16-dst $PPO_SEED $PPO_ITERS $PPO_GAMES "${BASE[@]}"
    echo "PPO：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  P1|P2|P3|P4|P5|P6)
    case $1 in
      P1) A=infer-q-look; B=q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q") ;;
      P2) A=infer-q-look; B=prior-q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q") ;;
      P3) A=p16dst-q-look; B=q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16dst:$DST") ;;
      P4) A=p16ppo-q-look; B=q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16ppo:$PPO") ;;
      P5) A=p16ppo-q-look; B=p16dst-q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16dst:$DST,p16ppo:$PPO") ;;
      P6) A=p16ppo-q-look; B=ppo-pfull-look; N=80; S=$SEED8
          EXTRA=("models=q:$Q" "nets=p16ppo:$PPO,ppo:data/nets/ppo/policy.tsv") ;;
    esac
    P=data/bench/pool-ai/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" $N $S "${EXTRA[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=data/bench/pool-ai/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_pool_ai.sh guess|teacher|distill|ppo|P1|P2|P3|P4|P5|P6" >&2; exit 2 ;;
esac

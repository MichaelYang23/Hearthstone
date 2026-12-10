#!/bin/bash
# 「十六套牌的网络：每套牌的数据和第 4 条一样多」的预注册实验（data/bench/PREREG-pool-net.md）的每一步。
# 在仓库根目录运行，先 lake build rl bench：
#   scripts/run_pool_net.sh teacher   老师（q-look:12:8，十六套牌）自我对战造蒸馏的数据，19200 局，分 16 段，
#                                     同时跑的段数是 JOBS（默认 16；只影响快慢，不影响结果），
#                                     存在 data/nets/p16b-teacher/（太大，不进 git）；已经跑完的段跳过
#   scripts/run_pool_net.sh distill   蒸馏，输出在 data/nets/p16b-dst/
#   scripts/run_pool_net.sh ppo       PPO，输出在 data/nets/p16b-ppo/；每次迭代存检查点，被打断以后再运行就接着跑
#   scripts/run_pool_net.sh D1|…|D5   一组对局，分 16 段跑，每段存在 data/bench/pool-net/parts/，被打断以后再运行就接着跑，
#                                     16 段都在时合起来（bench from=…），和一次跑完逐字节相同
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
TEACHER_SEED=20261223
TEACHER_GAMES=19200
PPO_SEED=20261224
PPO_ITERS=200
PPO_GAMES=768
SEED16=20261225
SEED8=20261226
M=16
JOBS=${JOBS:-16}
# numpy 用 OpenBLAS 的线程数固定成 4（和原来的四核机器一样）。开发时 4 个线程和默认的线程数蒸馏出来的网络逐字节相同，固定只是为了保险
export OPENBLAS_NUM_THREADS=4
Q=data/models/q16-5601.full.tsv
T=data/nets/p16b-teacher
BASE=(pool=16 base=q-look "models=q:$Q")
DST=data/nets/p16b-dst/policy.tsv
PPO=data/nets/p16b-ppo/policy.tsv
OLDPPO=data/nets/p16-ppo/policy.tsv

case ${1:-} in
  teacher)
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || echo "$K"; done |
      xargs -r -P "$JOBS" -I{} "$BIN/rl" teacher $TEACHER_SEED $TEACHER_GAMES "${BASE[@]}" "part={}/$M" "out=$T/t{}"
    echo "老师的数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  distill)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/t$K.idx" ] || { echo "缺 $T/t$K" >&2; exit 2; }; done
    start=$(date +%s)
    python3 -I scripts/netlearn.py distill data/nets/p16b-dst $(for K in $(seq 0 $((M - 1))); do echo "$T/t$K"; done)
    echo "蒸馏：$(( $(date +%s) - start )) 秒"
    ;;
  ppo)
    start=$(date +%s)
    python3 -I scripts/netlearn.py ppo data/nets/p16b-ppo data/nets/p16b-dst $PPO_SEED $PPO_ITERS $PPO_GAMES "${BASE[@]}"
    echo "PPO：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  D1|D2|D3|D4|D5)
    case $1 in
      D1) A=p16bdst-q-look; B=q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16bdst:$DST") ;;
      D2) A=p16bppo-q-look; B=q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16bppo:$PPO") ;;
      D3) A=p16bppo-q-look; B=p16bdst-q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16bdst:$DST,p16bppo:$PPO") ;;
      D4) A=p16bppo-q-look; B=p16ppo-q-look; N=20; S=$SEED16; EXTRA=(pool=16 "models=q:$Q" "nets=p16bppo:$PPO,p16ppo:$OLDPPO") ;;
      D5) A=p16bppo-q-look; B=ppo-pfull-look; N=80; S=$SEED8
          EXTRA=("models=q:$Q" "nets=p16bppo:$PPO,ppo:data/nets/ppo/policy.tsv") ;;
    esac
    P=data/bench/pool-net/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" $N $S "${EXTRA[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=data/bench/pool-net/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_pool_net.sh teacher|distill|ppo|D1|D2|D3|D4|D5" >&2; exit 2 ;;
esac

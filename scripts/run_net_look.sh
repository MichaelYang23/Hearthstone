#!/bin/bash
# 「网络和少量推演结合」的预注册实验（data/bench/PREREG-net-look.md）的每一步。
# 在仓库根目录运行，先 lake build bench：
#   scripts/run_net_look.sh C1|…|C7   一组对局，分 16 段跑，每段存在 data/bench/net-look/parts/，被打断以后再运行就接着跑，
#                                     16 段都在时合起来（bench from=…），和一次跑完逐字节相同
#   scripts/run_net_look.sh time      每种 AI 自己打自己，用正式种子的第 0 段（640 局），记下耗时（只作描述）；
#                                     输出在 data/bench/net-look/time.txt，已经测过的跳过
# 网络和推演结合的 AI 叫 名字-…-look:计划数:世界数:k：网络给全部候选计划打分，留下分最高的 k 个，
# 再只把这 k 个放到几个补全的世界里推演（Hearthstone/Net.lean 的 netLookPlan）。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
SEED16=20261227
SEED8=20261228
M=16
Q=data/models/q16-5601.full.tsv
NET16=data/nets/p16b-ppo/policy.tsv
NET8=data/nets/ppo/policy.tsv
E16=(pool=16 "models=q:$Q" "nets=p16bppo:$NET16")
E8=("nets=ppo:$NET8")
D=data/bench/net-look

case ${1:-} in
  C1|C2|C3|C4|C5|C6|C7)
    case $1 in
      C1) A=p16bppo-q-look:12:8:4; B=q-look; N=20; S=$SEED16; EXTRA=("${E16[@]}") ;;
      C2) A=p16bppo-q-look:12:8:4; B=p16bppo-q-look; N=20; S=$SEED16; EXTRA=("${E16[@]}") ;;
      C3) A=p16bppo-q-look:12:8:4; B=q-look:12:8; N=20; S=$SEED16; EXTRA=("${E16[@]}") ;;
      C4) A=q-look:12:8; B=q-look; N=20; S=$SEED16; EXTRA=("${E16[@]}") ;;
      C5) A=p16bppo-q-look:12:8:2; B=q-look; N=20; S=$SEED16; EXTRA=("${E16[@]}") ;;
      C6) A=ppo-pfull-look:12:8:4; B=pfull-look; N=80; S=$SEED8; EXTRA=("${E8[@]}") ;;
      C7) A=ppo-pfull-look:12:8:4; B=ppo-pfull-look; N=80; S=$SEED8; EXTRA=("${E8[@]}") ;;
    esac
    P=$D/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" $N $S "${EXTRA[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=$D/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  time)
    mkdir -p "$D"; out=$D/time.txt; touch "$out"
    for spec in "16 q-look" "16 q-look:12:8" "16 p16bppo-q-look" "16 p16bppo-q-look:12:8:4" "16 p16bppo-q-look:12:8:2" \
                "8 pfull-look" "8 ppo-pfull-look" "8 ppo-pfull-look:12:8:4"; do
      set -- $spec; pool=$1; ag=$2
      grep -q "^TIME	$pool	$ag	" "$out" && continue
      if [ "$pool" = 16 ]; then args=(20 $SEED16 "${E16[@]}"); else args=(80 $SEED8 "${E8[@]}"); fi
      start=$(date +%s.%N)
      "$BIN/bench" "$ag" "$ag" "${args[@]}" "part=0/$M" > /dev/null
      secs=$(echo "$(date +%s.%N) - $start" | bc)
      printf 'TIME\t%s\t%s\t%.1f\n' "$pool" "$ag" "$secs" >> "$out"
      printf '%s（%s 套牌）自己打自己 640 局：%.1f 秒\n' "$ag" "$pool" "$secs"
    done
    ;;
  *) echo "用法：scripts/run_net_look.sh C1|C2|C3|C4|C5|C6|C7|time" >&2; exit 2 ;;
esac

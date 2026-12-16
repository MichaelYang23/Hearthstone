#!/bin/bash
# 「对手的奥秘跟着对局的经过更新」的预注册实验（data/bench/PREREG-hist.md）的每一步。在仓库根目录运行：
#   scripts/run_hist.sh M            奥秘猜不准时的斩杀检查（lake exe secrets prob=1 hist=1，描述）：xh-xp-ev3-q-look:12:8:4:vr 自己打自己
#                                    2560 局（十六套牌，每一格每种先后手 5 局）。分 16 段跑，每段存在 data/bench/hist/parts/，
#                                    被打断以后再运行就接着跑
#   scripts/run_hist.sh H1|H2|H3     一组对局（A 是加了 xh- 的 AI，B 是同一个 AI 不加），只打至少一边用控制法师或奥秘猎人的 60 种组合
#                                    （decks=1,4），每一格每种先后手 80 局，共 9600 局。分 16 段跑，每段存在 data/bench/hist/parts/，
#                                    被打断以后再运行就接着跑，最后合起来存成 data/bench/hist/组名.txt
# 汇总：python3 -I scripts/hist_report.py
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=.lake/build/bin
MSEED=20261246
SEED16=20261247
M=16
Q=data/models/q16-5601.full.tsv
E16=(pool=16 "models=q:$Q" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
D=data/bench/hist
P=$D/parts

case ${1:-} in
  M)
    A=xh-xp-ev3-q-look:12:8:4:vr
    mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/M-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/secrets" "$A" "$A" 5 $MSEED "${E16[@]}" prob=1 hist=1 "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "M 第 $K 段：$(tail -1 "$p")"
    done
    ;;
  H1|H2|H3)
    case $1 in
      H1) A=xh-xp-ev3-q-look:12:8:4:vr; B=xp-ev3-q-look:12:8:4:vr ;;
      H2) A=xh-xp-ei3-q-look; B=xp-ei3-q-look ;;
      H3) A=xh-xp-q-look; B=xp-q-look ;;
    esac
    mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" 80 $SEED16 "${E16[@]}" decks=1,4 "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=$D/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_hist.sh M|H1|H2|H3" >&2; exit 2 ;;
esac

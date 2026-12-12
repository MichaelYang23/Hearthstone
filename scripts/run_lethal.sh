#!/bin/bash
# 「把证明过完备的斩杀判定接进对局」的预注册实验（data/bench/PREREG-lethal.md）的每一步。在仓库根目录运行：
#   scripts/run_lethal.sh M1|M2        斩杀检查（lake exe lethal，描述）：同一个 AI 自己打自己 2560 局（十六套牌，每一格每种先后手 5 局），
#                                      每个回合开始在真实的局面和一个补全的局面上查斩杀；M1 是 ev3-q-look:12:8:4:vr，M2 是它加 xl-。
#                                      分 16 段跑，每段存在 data/bench/lethal/parts/，被打断以后再运行就接着跑
#   scripts/run_lethal.sh H1|H2|H3     一组对局（A 是加了 xl- 的 AI，B 是同一个 AI 不加），分 16 段跑，每段存在 data/bench/lethal/parts/，
#                                      被打断以后再运行就接着跑，最后合起来存成 data/bench/lethal/组名.txt
# 汇总：python3 -I scripts/lethal_report.py
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=.lake/build/bin
MSEED=20261240
SEED16=20261241
M=16
Q=data/models/q16-5601.full.tsv
E16=(pool=16 "models=q:$Q" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
D=data/bench/lethal
P=$D/parts

case ${1:-} in
  M1|M2)
    case $1 in
      M1) A=ev3-q-look:12:8:4:vr ;;
      M2) A=xl-ev3-q-look:12:8:4:vr ;;
    esac
    mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/lethal" "$A" "$A" 5 $MSEED "${E16[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    ;;
  H1|H2|H3)
    case $1 in
      H1) A=xl-ev3-q-look:12:8:4:vr; B=ev3-q-look:12:8:4:vr ;;
      H2) A=xl-ei3-q-look; B=ei3-q-look ;;
      H3) A=xl-q-look; B=q-look ;;
    esac
    mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" 20 $SEED16 "${E16[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=$D/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_lethal.sh M1|M2|H1|H2|H3" >&2; exit 2 ;;
esac

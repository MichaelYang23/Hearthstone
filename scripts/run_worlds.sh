#!/bin/bash
# 「加大补全的世界数」的预注册实验（data/bench/PREREG-worlds.md）里的一组对局。在仓库根目录运行：
#   scripts/run_worlds.sh W     pfull-look:12:W 对 pfull-look（12 个计划、3 个世界），W = 8、16、32
# 分 16 段跑（bench … part=K/16），每段存在 data/bench/worlds/parts/W<W>-<K>.txt。已经跑完的段跳过，
# 所以被打断以后再运行同一个命令就接着跑。16 段都在时合起来（bench from=…），和一次跑完逐字节相同
# （见 data/bench/DEVIATIONS-worlds.md）。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
SEED=20261211
M=16
W=$1
case $W in 8|16|32) ;; *) echo "W 只能是 8、16、32：$W" >&2; exit 2 ;; esac
P=data/bench/worlds/parts
mkdir -p "$P"
for K in $(seq 0 $((M - 1))); do
  p=$P/W$W-$K.txt
  [ -f "$p" ] && continue
  start=$(date +%s)
  "$BIN/bench" "pfull-look:12:$W" pfull-look 80 $SEED "part=$K/$M" > "$p.part"
  echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"
  mv "$p.part" "$p"
  echo "W$W 第 $K 段：$(tail -1 "$p")"
done
files=$(ls "$P"/W$W-*.txt | paste -sd, -)
out=data/bench/worlds/W$W.txt
"$BIN/bench" "from=$files" > "$out.part"
total=$(cat "$P"/W$W-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"
mv "$out.part" "$out"
tail -2 "$out"

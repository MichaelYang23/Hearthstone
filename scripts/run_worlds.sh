#!/bin/bash
# 「加大补全的世界数」的预注册实验（data/bench/PREREG-worlds.md）里的一组对局。在仓库根目录运行：
#   scripts/run_worlds.sh W     pfull-look:12:W 对 pfull-look（12 个计划、3 个世界），W = 8、16、32
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
SEED=20261211
W=$1
case $W in 8|16|32) ;; *) echo "W 只能是 8、16、32：$W" >&2; exit 2 ;; esac
mkdir -p data/bench/worlds
out=data/bench/worlds/W$W.txt
start=$(date +%s)
"$BIN/bench" "pfull-look:12:$W" pfull-look 80 $SEED > "$out.part"
echo "耗时 $(( $(date +%s) - start )) 秒" >> "$out.part"
mv "$out.part" "$out"
tail -2 "$out"

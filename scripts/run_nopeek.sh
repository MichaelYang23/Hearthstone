#!/bin/bash
# 「证明 AI 没有偷看」的预注册实验（data/bench/PREREG-nopeek.md）的每一步。在仓库根目录运行：
#   scripts/run_nopeek.sh leak AI号 段号   重新发牌的检查（lake exe leak）：AI 号 0 到 8（见下面的 AS），段号 0 到 15；
#                                          十六套牌的全部组合，每一格每种先后手 2 局，对手是同一个 AI（不加 xm-、ph-）；
#                                          存在 data/bench/nopeek/leak/AI号-段号.txt
#   scripts/run_nopeek.sh 组名 段号        一组对局。组名是 M1 到 M3：A 是 xm-xh-xp-X（盖住看不到的牌再想），B 是 xh-xp-X；
#                                          X 是 1：ev3-q-look:12:8:4:vr，2：ei3-q-look，3：q-look。十六套牌的全部组合，每一格每种先后手 40 局，
#                                          共 20480 局，分 32 段（段号 0 到 31），存在 data/bench/nopeek/parts/组名-段号.txt
#   scripts/run_nopeek.sh merge 组名       32 段都跑完以后合起来，存成 data/bench/nopeek/组名.txt
# 已经有的段不重跑（被打断以后再运行就接着跑）。在集群上分段同时跑：scripts/nopeek_slurm.sh。
# 汇总：python3 -I scripts/nopeek_report.py
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=${BIN:-.lake/build/bin}
SEED_LEAK=${SEED_LEAK:-20261250}
SEED=${SEED:-20261251}
N_LEAK=${N_LEAK:-2}
N=${N:-40}
M=32
D=${D:-data/bench/nopeek}
E16=(pool=16 "models=q:data/models/q16-5601.full.tsv" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
XS=(xh-xp-ev3-q-look:12:8:4:vr xh-xp-ei3-q-look xh-xp-q-look)
AS=("xm-${XS[0]}" "xm-${XS[1]}" "xm-${XS[2]}" "${XS[@]}" "ph-${XS[0]}" "ph-${XS[1]}" "ph-${XS[2]}")

save() { # 文件 命令…
  local p=$1 start; shift
  [ -f "$p" ] && return 0
  mkdir -p "$(dirname "$p")"; start=$(date +%s)
  "$@" > "$p.part"
  echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
}

case ${1:-} in
  leak) i=$2; k=$3; save "$D/leak/$i-$k.txt" "$BIN/leak" "${AS[$i]}" "${XS[$((i % 3))]}" "$N_LEAK" "$SEED_LEAK" "${E16[@]}" "part=$k/16" ;;
  M1|M2|M3) B=${XS[$((${1#M} - 1))]}; k=$2
    save "$D/parts/$1-$k.txt" "$BIN/bench" "xm-$B" "$B" "$N" "$SEED" "${E16[@]}" "part=$k/$M" ;;
  merge) G=$2; for k in $(seq 0 $((M - 1))); do [ -f "$D/parts/$G-$k.txt" ] || { echo "$G 第 $k 段还没跑完" >&2; exit 1; }; done
    "$BIN/bench" "from=$(ls "$D"/parts/"$G"-*.txt | paste -sd, -)" > "$D/$G.txt.part"
    echo "耗时 $(cat "$D"/parts/"$G"-*.txt | sed -n 's/^耗时 \([0-9]*\) 秒$/\1/p' | paste -sd+ - | bc) 秒" >> "$D/$G.txt.part"
    mv "$D/$G.txt.part" "$D/$G.txt" ;;
  *) echo "用法见文件开头" >&2; exit 2 ;;
esac

#!/bin/bash
# 在集群上分段同时跑「证明 AI 没有偷看」的预注册实验（data/bench/PREREG-nopeek.md），一段一个作业，每个 16 核，同时最多 32 个：
# 作业 0 到 143 是重新发牌的检查（第 i / 16 个 AI 的第 i % 16 段），144 到 239 是对局（M1 M2 M3，每组 32 段）。
# 用可以被抢占的 CPU 分区：被抢占时作业重新排队，重新开始时只重跑这一段。
# 在仓库根目录运行 scripts/nopeek_slurm.sh 提交；全部跑完以后对 M1 M2 M3 运行 scripts/run_nopeek.sh merge 组名。
# 每个作业的输出在 $D/slurm/（不进 git，跑完以后合成 run.log）。
#SBATCH --job-name=hs-nopeek
#SBATCH --partition=cpu-preempt
#SBATCH --requeue
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=24G
#SBATCH --time=04:00:00
#SBATCH --array=0-239%32
#SBATCH --open-mode=append
set -euo pipefail
export D=${D:-data/bench/nopeek}
if [ -z "${SLURM_ARRAY_TASK_ID:-}" ]; then
  cd "$(dirname "$0")/.."
  mkdir -p "$D/slurm"
  exec sbatch --output="$D/slurm/%a.out" scripts/nopeek_slurm.sh
fi
cd "$SLURM_SUBMIT_DIR"
i=$SLURM_ARRAY_TASK_ID
if [ "$i" -lt 144 ]; then W=(leak $((i / 16)) $((i % 16))); else j=$((i - 144)); W=(M$((j / 32 + 1)) $((j % 32))); fi
echo "${W[*]}：节点 $(hostname)，开始 $(date '+%F %T')（第 ${SLURM_RESTART_COUNT:-0} 次重新开始）"
scripts/run_nopeek.sh "${W[@]}"
echo "${W[*]}：结束 $(date '+%F %T')"

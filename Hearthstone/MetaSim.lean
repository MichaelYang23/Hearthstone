import Hearthstone.Meta

/-!
# 元博弈：模拟对局生成的对阵表

对阵表来自 `Sim.lean` 的模拟：四套牌两两对战，每一对 10000 局（各先手 5000 局），
双方都由同一个贪心 AI 操作（`lake exe simulate 5000 2026`，原始输出在 `data/sim/matchups-5000-2026.txt`）。
没有平局。

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 |
|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 71.43 | 34.30 | 26.49 |
| 1 | 控制法师 | 28.57 | 50 | 29.73 | 15.17 |
| 2 | 中速战士 | 65.70 | 70.27 | 50 | 27.91 |
| 3 | 圣盾骑士 | 73.51 | 84.83 | 72.09 | 50 |

**这张表是统计结论，不是证明**：它是有限次对局的频率，而且是「这个 AI 打这几套牌」的胜率。
下面的定理分两种：
* 关于这张表本身的结论（`sim_*`）：对这张表严格成立；
* 稳健的结论（`robust_*`）：只假设真实的对阵表和这张表每一格相差不超过 1/50，对所有这样的表都成立。
  「每一格相差不超过 1/50」本身是统计上的判断：每一格是 10000 局独立对局的平均，
  按 Hoeffding 不等式，一格的误差超过 1/50 的概率不超过 2·e^(−2·10000·(1/50)²) = 2e⁻⁸ ≈ 0.07%，
  六格（另外六格由 `W i j + W j i = 1` 决定）同时都在 1/50 以内的概率至少 99.5%。
  这一步没有在 Lean 里证明。
-/

namespace Hearthstone.MetaSim

open Hearthstone.Meta

/-- 牌组名称 -/
def names : List String := ["快攻猎人", "控制法师", "中速战士", "圣盾骑士"]

/-- 模拟出来的对阵表 -/
def simTable : Table :=
  [ [1/2, 7143/10000, 343/1000, 2649/10000],
    [2857/10000, 1/2, 2973/10000, 1517/10000],
    [657/1000, 7027/10000, 1/2, 2791/10000],
    [7351/10000, 8483/10000, 7209/10000, 1/2] ]

/-- 只带圣盾骑士 -/
def paladinOnly : Mix := pure 4 3

/-- 允许的误差 -/
def δ : Rat := 1 / 50

theorem sim_size : simTable.size = 4 := rfl

theorem sim_table : IsTable simTable := by decide +kernel

/-! ## 关于这张表本身 -/

/-- **圣盾骑士全面压制其他三套牌**：对每一套牌，圣盾骑士的胜率都更高 -/
theorem sim_paladin_dominates :
    Dominates simTable 3 0 ∧ Dominates simTable 3 1 ∧ Dominates simTable 3 2 := by decide +kernel

/-- 中速战士没有全面压制快攻猎人：快攻猎人打控制法师比中速战士还好一点（71.43% 对 70.27%） -/
theorem sim_warrior_not_dominates_hunter : ¬ Dominates simTable 2 0 := by decide +kernel

/-- 求解器给出的均衡：只带圣盾骑士 -/
theorem sim_solve : solve simTable = some [0, 0, 0, 1] := by decide +kernel

theorem sim_equilibrium : IsEquilibrium simTable paladinOnly := by decide +kernel

/-- 不带圣盾骑士的话（只看前三套牌），均衡是只带中速战士 -/
theorem sim_solve_without_paladin :
    solve ((simTable.take 3).map (·.take 3)) = some [0, 0, 1] := by decide +kernel

/-! ## 稳健的结论：真实的对阵表和模拟值每一格相差不超过 1/50 -/

section
variable {W : Table} (hs : W.size = 4) (hW : IsTable W) (hc : Close simTable.size δ simTable W)
include hs hc

/-- **圣盾骑士仍然全面压制其他三套牌**（最小的领先是对快攻猎人：73.51% 对 65.70%，远大于 2/50） -/
theorem robust_paladin_dominates : Dominates W 3 0 ∧ Dominates W 3 1 ∧ Dominates W 3 2 := by
  have hs' : W.size = simTable.size := hs
  refine ⟨?_, ?_, ?_⟩ <;>
    exact dominates_close hs' hc (by decide) (by decide) (by intro j hj; rw [sim_size] at hj; revert j; decide +kernel)

include hW in
/-- **唯一的均衡仍然是只带圣盾骑士**：任何均衡里，其他三套牌的占比都是 0 -/
theorem robust_unique {p : Mix} (hp : IsEquilibrium W p) :
    p.get 0 = 0 ∧ p.get 1 = 0 ∧ p.get 2 = 0 ∧ p.get 3 = 1 := by
  obtain ⟨d0, d1, d2⟩ := robust_paladin_dominates hs hc
  have h0 := dominated_unused hW hp (by omega) (by omega) d0
  have h1 := dominated_unused hW hp (by omega) (by omega) d1
  have h2 := dominated_unused hW hp (by omega) (by omega) d2
  have hsum := hp.1.2
  rw [hs] at hsum
  simp only [sumN] at hsum
  refine ⟨h0, h1, h2, ?_⟩
  grind

/-- **只带圣盾骑士，不管对手的环境是什么，期望胜率至少 1/2 − 1/50 = 48%** -/
theorem robust_guarantee {q : Mix} (hq : IsMix 4 q) : 1 / 2 - δ ≤ payoff W paladinOnly q :=
  equilibrium_close sim_table hs hc sim_equilibrium hq

end

end Hearthstone.MetaSim

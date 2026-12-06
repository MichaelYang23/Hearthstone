import Hearthstone.Meta

/-!
# 元博弈的例子（虚构数据）

**这里的胜率和天梯占比都是编的，不是真实统计**，只用来演示 `Meta.lean` 能回答什么问题。
换成真实数据（比如从 HSReplay 抄一张对阵表）时，只要改 `demo` 和 `ladder`，
再用 `#eval solve demo` 求出均衡，把下面的数字换掉、重新证明即可。

六套牌（编号从 0 开始）：

| 编号 | 牌组 | 对快攻 | 对中速 | 对控制 | 对组合技 | 对节奏 | 对平民快攻 |
|---|---|---|---|---|---|---|---|
| 0 | 快攻 | 50 | 55 | 40 | 70 | 60 | 55 |
| 1 | 中速 | 45 | 50 | 35 | 45 | 55 | 60 |
| 2 | 控制 | 60 | 65 | 50 | 40 | 55 | 65 |
| 3 | 组合技 | 30 | 55 | 60 | 50 | 50 | 35 |
| 4 | 节奏 | 40 | 45 | 45 | 50 | 50 | 45 |
| 5 | 平民快攻 | 45 | 40 | 35 | 65 | 55 | 50 |

（百分比，第 `i` 行第 `j` 列是第 `i` 套对第 `j` 套的胜率。）
快攻克组合技、组合技克控制、控制克快攻，是一个三角。平民快攻是快攻的缺卡版本，对谁都打得更差。

当前天梯的占比：快攻 30%、中速 20%、控制 15%、组合技 10%、节奏 20%、平民快攻 5%。

结论：

1. **没有「最强的牌组」**：每一套牌都有打不过的对手（`no_unbeatable`）；
   如果大家都去带克制当前最多那套的牌，环境会转圈：快攻 → 控制 → 组合技 → 快攻（`cycle`）。
2. **当前天梯带控制最好**，期望胜率 227/400 = 56.75%（`ladder_rates`、`ladder_best`），
   混着带也不会更好（`ladder_best_mix`）。
3. **均衡**：快攻 1/4、控制 1/2、组合技 1/4，其他牌 0（`stable_eq`、`solve_demo`），而且**唯一**（`stable_unique`）。
   这个环境里没有任何一套牌的胜率超过 50%；按这个比例选牌，对任何环境的期望胜率都至少 50%
   （`stable_guarantee`）。
4. **不该带的牌**：平民快攻被快攻全面压制，任何均衡里都不出现（`budget_unused`）；
   中速和节奏没有被哪一套牌全面压制（`mid_tempo_not_dominated`），但也不在均衡里——
   在均衡环境里它们的胜率只有 40% 和 45%（`stable_rates`）。
5. **对环境变化的敏感程度**：天梯里如果有比例 `t` 的玩家换成组合技，
   `t ≤ 1/11` 时控制仍然最好，`t ≥ 1/11` 时快攻最好（`surge_control`、`surge_aggro`）。
   `t = 1/11` 时组合技的占比是 2/11 ≈ 18.2%。
6. 均衡比例不是对当前天梯的最优选择：按均衡比例选牌，在当前天梯的期望胜率是 213/400 = 53.25%，
   比只带控制的 56.75% 低（`stable_vs_ladder`）。均衡是「保底」，最佳选择要看环境。
7. **统计数据的修正**：两个方向加起来不是 100% 的原始数据，取平均之后就是上面的对阵表（`raw_symmetrize`）。
-/

namespace Hearthstone.MetaExamples

open Hearthstone.Meta

/-- 百分比 -/
def pct (x : Nat) : Rat := (x : Rat) / 100

/-- 牌组名称 -/
def names : List String := ["快攻", "中速", "控制", "组合技", "节奏", "平民快攻"]

/-- 示例对阵表（虚构） -/
def demo : Table := [
  [50, 55, 40, 70, 60, 55],
  [45, 50, 35, 45, 55, 60],
  [60, 65, 50, 40, 55, 65],
  [30, 55, 60, 50, 50, 35],
  [40, 45, 45, 50, 50, 45],
  [45, 40, 35, 65, 55, 50]].map (·.map pct)

/-- 当前天梯的占比（虚构） -/
def ladder : Mix := [30, 20, 15, 10, 20, 5].map pct

/-- 均衡 -/
def stable : Mix := [1/4, 0, 1/2, 1/4, 0, 0]

theorem demo_size : demo.size = 6 := rfl

theorem demo_table : IsTable demo := by decide +kernel

theorem ladder_mix : IsMix 6 ladder := by decide +kernel

/-! ## 一、没有最强的牌组 -/

/-- **每一套牌都有打不过的对手** -/
theorem no_unbeatable : ∀ i, i < 6 → ∃ j, j < 6 ∧ demo.get i j < 1 / 2 := by decide +kernel

/-- **环境会转圈**：全是快攻时带控制最好，全是控制时带组合技最好，全是组合技时带快攻最好 -/
theorem cycle : IsBest demo (pure 6 0) 2 ∧ IsBest demo (pure 6 2) 3 ∧ IsBest demo (pure 6 3) 0 := by
  decide +kernel

/-! ## 二、当前天梯带什么 -/

/-- 各套牌在当前天梯的期望胜率 -/
theorem ladder_rates : (List.range 6).map (winRate demo ladder) =
    [43/80, 189/400, 227/400, 183/400, 9/20, 187/400] := by decide +kernel

/-- **当前天梯带控制最好** -/
theorem ladder_best : IsBest demo ladder 2 := by decide +kernel

/-- **混着带也不会比只带控制更好** -/
theorem ladder_best_mix {q : Mix} (hq : IsMix 6 q) : payoff demo q ladder ≤ 227 / 400 := by
  have := best_optimal ladder_best hq
  rwa [show winRate demo ladder 2 = 227 / 400 by decide +kernel] at this

/-! ## 三、均衡 -/

/-- **快攻 1/4、控制 1/2、组合技 1/4 是均衡** -/
theorem stable_eq : IsEquilibrium demo stable := by decide +kernel

/-- 求解器找到的就是它 -/
theorem solve_demo : solve demo = some stable := by decide +kernel

/-- 各套牌在均衡环境里的胜率：均衡里的三套牌都是 1/2，中速 2/5，节奏和平民快攻 9/20 -/
theorem stable_rates : (List.range 6).map (winRate demo stable) =
    [1/2, 2/5, 1/2, 1/2, 9/20, 9/20] := by decide +kernel

/-- **按均衡比例选牌，不管对手的环境是什么，期望胜率都至少 50%** -/
theorem stable_guarantee {q : Mix} (hq : IsMix 6 q) : 1 / 2 ≤ payoff demo stable q :=
  equilibrium_guarantee demo_table stable_eq hq

/-- 按均衡比例选牌，在当前天梯的期望胜率是 53.25%，比只带控制低 -/
theorem stable_vs_ladder :
    payoff demo stable ladder = 213 / 400 ∧ payoff demo stable ladder < winRate demo ladder 2 := by
  decide +kernel

/-! ## 四、均衡是唯一的 -/

/-- 第 `i` 套牌在环境 `q` 里的胜率，展开成具体的系数 -/
theorem demo_winRate (q : Mix) (i : Nat) :
    winRate demo q i = demo.get i 0 * q.get 0 + demo.get i 1 * q.get 1 + demo.get i 2 * q.get 2 +
      demo.get i 3 * q.get 3 + demo.get i 4 * q.get 4 + demo.get i 5 * q.get 5 := by
  simp only [winRate, demo_size, sumN]; grind

/-- **均衡唯一**：任何均衡都是快攻 1/4、控制 1/2、组合技 1/4 -/
theorem stable_unique {q : Mix} (hq : IsEquilibrium demo q) : ∀ i, i < 6 → q.get i = stable.get i := by
  -- 在 `stable` 环境里胜率不到 1/2 的中速、节奏、平民快攻，在 `q` 里的占比是 0
  have rate : ∀ i, i < 6 → winRate demo stable i = [1/2, 2/5, 1/2, 1/2, 9/20, 9/20].getD i 0 :=
    fun i hi => get_of_map_range stable_rates hi
  have z1 : q.get 1 = 0 :=
    equilibrium_cross demo_table stable_eq hq (by decide +kernel) (by rw [rate 1 (by decide +kernel)]; decide +kernel)
  have z4 : q.get 4 = 0 :=
    equilibrium_cross demo_table stable_eq hq (by decide +kernel) (by rw [rate 4 (by decide +kernel)]; decide +kernel)
  have z5 : q.get 5 = 0 :=
    equilibrium_cross demo_table stable_eq hq (by decide +kernel) (by rw [rate 5 (by decide +kernel)]; decide +kernel)
  -- 在 `stable` 里出现的快攻、控制、组合技，在 `q` 环境里的胜率都是 1/2
  have e0 := equilibrium_cross_support demo_table stable_eq hq (i := 0) (by decide +kernel) (by decide +kernel)
  have e2 := equilibrium_cross_support demo_table stable_eq hq (i := 2) (by decide +kernel) (by decide +kernel)
  have e3 := equilibrium_cross_support demo_table stable_eq hq (i := 3) (by decide +kernel) (by decide +kernel)
  have hs := hq.1.2
  rw [demo_winRate] at e0 e2 e3
  simp only [demo_size, sumN] at hs
  simp only [demo, pct, Table.get, List.map, List.getD_cons_zero, List.getD_cons_succ] at e0 e2 e3
  intro i hi
  match i, hi with
  | 0, _ => simp only [stable, Mix.get] at *; grind
  | 1, _ => simp only [stable, Mix.get] at *; grind
  | 2, _ => simp only [stable, Mix.get] at *; grind
  | 3, _ => simp only [stable, Mix.get] at *; grind
  | 4, _ => simp only [stable, Mix.get] at *; grind
  | 5, _ => simp only [stable, Mix.get] at *; grind

/-! ## 五、不该带的牌 -/

/-- 平民快攻被快攻全面压制 -/
theorem budget_dominated : Dominates demo 0 5 := by decide +kernel

/-- **平民快攻在任何均衡里都不出现** -/
theorem budget_unused {p : Mix} (hp : IsEquilibrium demo p) : p.get 5 = 0 :=
  dominated_unused demo_table hp (by decide +kernel) (by decide +kernel) budget_dominated

/-- 中速和节奏没有被哪一套牌全面压制（但也不在均衡里，见 `stable_unique`） -/
theorem mid_tempo_not_dominated :
    (∀ b, b < 6 → ¬ Dominates demo b 1) ∧ (∀ b, b < 6 → ¬ Dominates demo b 4) := by decide +kernel

/-! ## 六、环境变化时，最佳选择怎么变

天梯里有比例 `t` 的玩家换成组合技：环境是 `blend 6 t ladder (pure 6 3)`。
组合技的占比是 `(1 - t) · 10% + t`。 -/

/-- 天梯里有比例 `t` 的玩家换成了组合技 -/
def comboSurge (t : Rat) : Mix := blend demo.size t ladder (pure 6 3)

/-- 各套牌对组合技的胜率 -/
theorem combo_rates : (List.range 6).map (winRate demo (pure 6 3)) =
    [7/10, 9/20, 2/5, 1/2, 1/2, 13/20] := by decide +kernel

/-- 换成组合技的玩家比例为 `t` 时，第 `i` 套牌的胜率 -/
theorem surge_rate (t : Rat) {i : Nat} (hi : i < 6) :
    winRate demo (comboSurge t) i =
      (1 - t) * [43/80, 189/400, 227/400, 183/400, 9/20, 187/400].getD i 0 +
        t * [7/10, 9/20, 2/5, 1/2, 1/2, 13/20].getD i 0 := by
  rw [comboSurge, winRate_blend, get_of_map_range ladder_rates hi,
    get_of_map_range combo_rates hi]

/-- **`t ≤ 1/11` 时，控制仍然最好** -/
theorem surge_control {t : Rat} (ht : t ≤ 1 / 11) : IsBest demo (comboSurge t) 2 := by
  refine ⟨by decide +kernel, fun i hi => ?_⟩
  rw [surge_rate t hi, surge_rate t (by decide +kernel : 2 < 6)]
  rw [demo_size] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [List.getD_cons_zero, List.getD_cons_succ]; grind

/-- **`t ≥ 1/11` 时，快攻最好** -/
theorem surge_aggro {t : Rat} (ht : 1 / 11 ≤ t) (ht1 : t ≤ 1) : IsBest demo (comboSurge t) 0 := by
  refine ⟨by decide +kernel, fun i hi => ?_⟩
  rw [surge_rate t hi, surge_rate t (by decide +kernel : 0 < 6)]
  rw [demo_size] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [List.getD_cons_zero, List.getD_cons_succ]; grind

/-- `t = 1/11` 时组合技的占比是 2/11 -/
theorem surge_threshold_share : (comboSurge (1 / 11)).get 3 = 2 / 11 := by decide +kernel

/-! ## 七、统计数据的修正

统计出来的对阵表两个方向不一定加起来正好是 100%。比如下面这张「原始数据」里，
快攻对组合技 71%、组合技对快攻 31%（加起来 102%），中速对节奏 54%、节奏对中速 44%（加起来 98%）。
`Table.symmetrize` 取两个方向的平均，修正之后正好是上面的 `demo`。 -/

/-- 「原始统计数据」（虚构）：两处不常和 -/
def raw : Table := [
  [50, 55, 40, 71, 60, 55],
  [45, 50, 35, 45, 54, 60],
  [60, 65, 50, 40, 55, 65],
  [31, 55, 60, 50, 50, 35],
  [40, 44, 45, 50, 50, 45],
  [45, 40, 35, 65, 55, 50]].map (·.map pct)

theorem raw_not_table : ¬ IsTable raw := by decide +kernel

/-- **修正之后就是 `demo`** -/
theorem raw_symmetrize : raw.symmetrize = demo := by decide +kernel

end Hearthstone.MetaExamples

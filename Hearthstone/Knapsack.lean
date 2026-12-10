/-!
# 背包：下回合最多能打多少伤害、能花掉多少费

第五步的局面特征（`Value.lean`）里有两个「下回合」的量：手里的牌按下回合的费用最多能打出多少伤害（斩杀线），
最多能花掉多少费（曲线）。两个都是 **0/1 背包**：每样东西（一张牌）有费用和价值，选一部分，总费用不超过容量，
让总价值最大。

* `best`：规格，每样东西「选或不选」都试一遍；
* `best_optimal`、`best_achieved`：**它确实是最大值**：任何总费用不超过容量的选法，价值都不超过它；
  而且有一种选法正好达到它；
* `knapsack`：实际用的动态规划（一张表，第 `j` 格是容量 `j` 时的最优值，每加一样东西更新一次表），
  `knapsack_eq`：**和规格相等**。
-/

namespace Hearthstone.Knapsack

/-- 一组东西的总费用 -/
def cost (l : List (Nat × Nat)) : Nat := (l.map (·.1)).sum

/-- 一组东西的总价值 -/
def value (l : List (Nat × Nat)) : Nat := (l.map (·.2)).sum

/-- 规格：容量 `cap`，每样东西（费用，价值）选或不选，最多能拿到多少价值 -/
def best : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | cap, (c, v) :: rest => max (best cap rest) (if c ≤ cap then v + best (cap - c) rest else 0)

/-- **任何一种选法**（`items` 的子序列），总费用不超过容量，价值就不超过 `best` -/
theorem best_optimal {sub items : List (Nat × Nat)} (h : sub.Sublist items) :
    ∀ {cap : Nat}, cost sub ≤ cap → value sub ≤ best cap items := by
  induction h with
  | slnil => intro cap _; simp [value]
  | cons x _ ih =>
    intro cap hc
    obtain ⟨c, v⟩ := x
    simp only [best]
    exact Nat.le_trans (ih hc) (Nat.le_max_left _ _)
  | cons_cons x _ ih =>
    intro cap hc
    obtain ⟨c, v⟩ := x
    simp only [cost, value, List.map_cons, List.sum_cons] at hc ⊢
    have h1 : c ≤ cap := by omega
    have h2 := @ih (cap - c) (by simp only [cost]; omega)
    simp only [best, h1, ite_true]
    simp only [value] at h2
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- **有一种选法正好达到 `best`** -/
theorem best_achieved : ∀ (items : List (Nat × Nat)) (cap : Nat),
    ∃ sub, sub.Sublist items ∧ cost sub ≤ cap ∧ value sub = best cap items
  | [], cap => ⟨[], List.Sublist.slnil, by simp [cost], by simp [value, best]⟩
  | (c, v) :: rest, cap => by
    by_cases h : c ≤ cap ∧ best cap rest ≤ v + best (cap - c) rest
    · obtain ⟨sub, hs, hc, hv⟩ := best_achieved rest (cap - c)
      refine ⟨(c, v) :: sub, hs.cons_cons _, ?_, ?_⟩
      · simp only [cost, List.map_cons, List.sum_cons] at hc ⊢; omega
      · simp only [value, List.map_cons, List.sum_cons] at hv ⊢
        simp only [best, h.1, ite_true]
        have := h.2
        omega
    · obtain ⟨sub, hs, hc, hv⟩ := best_achieved rest cap
      refine ⟨sub, hs.cons _, hc, ?_⟩
      simp only [best]
      by_cases hc' : c ≤ cap
      · simp only [hc', ite_true]
        have : ¬ best cap rest ≤ v + best (cap - c) rest := fun h' => h ⟨hc', h'⟩
        omega
      · simp only [hc', ite_false]
        omega

/-! ## 动态规划 -/

/-- 表的一行：第 `j` 格（`j ≤ cap`）是只用 `items` 里的东西、容量为 `j` 时的最优值 -/
def row (cap : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (cap + 1) 0
  | (c, v) :: rest =>
    let r := row cap rest
    (List.range (cap + 1)).map fun j => max (r.getD j 0) (if c ≤ j then v + r.getD (j - c) 0 else 0)

/-- 动态规划求背包的最优值 -/
def knapsack (cap : Nat) (items : List (Nat × Nat)) : Nat := (row cap items).getD cap 0

theorem getD_map_range {f : Nat → Nat} {n j : Nat} (h : j < n) : ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD, h]

theorem row_getD (cap : Nat) : ∀ (items : List (Nat × Nat)) {j : Nat}, j ≤ cap →
    (row cap items).getD j 0 = best j items
  | [], j, h => by simp [row, best, List.getD, show j < cap + 1 by omega]
  | (c, v) :: rest, j, h => by
    simp only [row]
    rw [getD_map_range (by omega), row_getD cap rest h, best]
    by_cases hc : c ≤ j
    · simp only [hc, ite_true, row_getD cap rest (show j - c ≤ cap by omega)]
    · simp only [hc, ite_false]

/-- **动态规划和规格相等**，所以它也是最大值（`best_optimal`、`best_achieved`） -/
theorem knapsack_eq (cap : Nat) (items : List (Nat × Nat)) : knapsack cap items = best cap items :=
  row_getD cap items (Nat.le_refl cap)

/-- 例子：5 费，手里 4 费 4 点伤害、3 费 3 点、2 费 2 点、2 费 3 点：最多打 6 点（3 费加 2 费的 3 点） -/
example : knapsack 5 [(4, 4), (3, 3), (2, 2), (2, 3)] = 6 := by decide

end Hearthstone.Knapsack

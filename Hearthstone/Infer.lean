/-!
# 推断对手的卡组（贝叶斯更新）

真实对局里，看得到对手的职业（英雄技能），看不到他的牌表。同一个职业有几种常见的卡组（打法），
对手每亮出一张牌，就多一点信息：这张牌在哪些卡组里有、有几张。

**模型**：对手的牌库是洗乱的，亮出来的牌可以看成从牌组里不放回地一张一张抽出来的
（忽略「对手挑着打」带来的偏差）。在卡组 `d` 里，依次亮出 `c₁, c₂, …, cₖ` 的概率是
`d.count c₁ / 30 · (d.erase c₁).count c₂ / 29 ⋯`。分母对所有候选卡组都一样（都是 30 张），归一化时消掉，
所以只算分子 `lik d l`（`lik` = likelihood，似然）。

**后验**：先验是每种卡组的权重（比如环境里的占比），后验正比于「先验 × 似然」（`posterior`）。

主要结论：
* `lik_eq_zero`、`lik_pos`：**某张牌亮出来的次数比卡组里的多，这个卡组就被排除；否则不会被排除**；
* `lik_perm`：亮牌的顺序不影响结果；
* `posterior_update`：**一张一张地更新和一次性更新结果一样**（每次用上一次的后验当先验，
  卡组去掉已经亮出来的牌）；
* `posterior_scale`：先验都乘同一个正数，后验不变（先验只看比例）；
* `posterior_sum`：后验加起来是 1。

用到模拟里（`Sim.lean`）：考虑对手的 AI 补全看不到的牌时，先按后验抽一种卡组，再从这个卡组没亮出来的牌里补。
-/

namespace Hearthstone.Infer

/-- 从牌组 `d` 里依次亮出 `l` 这几张牌的似然（只算分子，见上面） -/
def lik : List String → List String → Nat
  | _, [] => 1
  | d, c :: l => d.count c * lik (d.erase c) l

/-- 亮出 `l` 之后卡组里剩下的牌 -/
def remove (d l : List String) : List String := l.foldl List.erase d

/-- 先亮出 `l₁` 再亮出 `l₂`：似然相乘，第二部分用剩下的牌算 -/
theorem lik_append (d l₁ l₂ : List String) : lik d (l₁ ++ l₂) = lik d l₁ * lik (remove d l₁) l₂ := by
  induction l₁ generalizing d with
  | nil => simp [lik, remove]
  | cons c l ih => simp [lik, remove, ih, Nat.mul_assoc]

/-- **亮牌的顺序不影响似然** -/
theorem lik_perm {l₁ l₂ : List String} (h : l₁.Perm l₂) (d : List String) : lik d l₁ = lik d l₂ := by
  induction h generalizing d with
  | nil => rfl
  | cons x _ ih => simp [lik, ih]
  | swap x y l =>
    simp only [lik]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [List.count_erase_of_ne (Ne.symm hxy), List.count_erase_of_ne hxy, List.erase_comm]
      simp only [← Nat.mul_assoc, Nat.mul_comm (List.count y d)]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- **某张牌亮出来的次数比卡组里的多，似然是 0（这个卡组被排除）** -/
theorem lik_eq_zero {c : String} : ∀ {d l : List String}, d.count c < l.count c → lik d l = 0
  | _, [], h => by simp at h
  | d, x :: l, h => by
    simp only [lik]
    by_cases hx : x = c
    · subst hx
      by_cases h0 : d.count x = 0
      · simp [h0]
      · rw [lik_eq_zero (d := d.erase x) (l := l)]
        · simp
        · rw [List.count_erase_self]; simp at h; omega
    · rw [lik_eq_zero (d := d.erase x) (l := l)]
      · simp
      · rw [List.count_erase_of_ne (Ne.symm hx)]; simp [hx] at h; omega

/-- **每张牌亮出来的次数都不超过卡组里的，似然大于 0（不会被排除）** -/
theorem lik_pos : ∀ {d l : List String}, (∀ c, l.count c ≤ d.count c) → 0 < lik d l
  | _, [], _ => by simp [lik]
  | d, x :: l, h => by
    simp only [lik]
    have hx := h x
    simp at hx
    apply Nat.mul_pos (by omega)
    apply lik_pos
    intro c
    have hc := h c
    by_cases hcx : c = x
    · subst hcx; rw [List.count_erase_self]; simp at hc; omega
    · rw [List.count_erase_of_ne hcx]; simp [Ne.symm hcx] at hc; omega


/-- 一种卡组：名字、牌（卡名）、先验权重 -/
structure Arch where
  name : String
  cards : List String
  prior : Nat

/-- 亮出 `l` 之后的（没有归一化的）后验权重：先验 × 似然 -/
def weight (l : List String) (a : Arch) : Nat := a.prior * lik a.cards l

/-- 所有候选卡组的权重之和 -/
def total (as : List Arch) (l : List String) : Nat := (as.map (weight l)).sum

/-- 后验：每种卡组的权重除以总和 -/
def posterior (as : List Arch) (l : List String) : List Rat :=
  as.map fun a => (weight l a : Rat) / (total as l : Rat)

theorem sum_map_div (ws : List Nat) (t : Rat) : (ws.map fun (w : Nat) => (w : Rat) / t).sum = (ws.sum : Rat) / t := by
  induction ws with
  | nil => simp only [List.map_nil, List.sum_nil]; push_cast; grind
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; grind

/-- **后验加起来是 1**（只要还有卡组没被排除） -/
theorem posterior_sum {as : List Arch} {l : List String} (h : 0 < total as l) : (posterior as l).sum = 1 := by
  have h1 := sum_map_div (as.map (weight l)) (total as l)
  simp only [List.map_map, Function.comp_def] at h1
  have h2 : ((total as l : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h
  unfold posterior
  rw [h1]
  unfold total at h2 ⊢
  grind

/-- 亮出 `l` 之后，把后验当成新的先验，卡组去掉亮出来的牌 -/
def update (l : List String) (a : Arch) : Arch := { a with cards := remove a.cards l, prior := weight l a }

theorem weight_update (l₁ l₂ : List String) (a : Arch) : weight l₂ (update l₁ a) = weight (l₁ ++ l₂) a := by
  simp [weight, update, lik_append, Nat.mul_assoc]

/-- **一张一张地更新和一次性更新结果一样** -/
theorem posterior_update (as : List Arch) (l₁ l₂ : List String) :
    posterior (as.map (update l₁)) l₂ = posterior as (l₁ ++ l₂) := by
  have ht : total (as.map (update l₁)) l₂ = total as (l₁ ++ l₂) := by
    simp [total, List.map_map, Function.comp_def, weight_update]
  simp [posterior, ht, List.map_map, Function.comp_def, weight_update]

/-- 先验乘 `k` -/
def scale (k : Nat) (a : Arch) : Arch := { a with prior := k * a.prior }

theorem sum_map_mul (k : Nat) (l : List Nat) : (l.map (k * ·)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

/-- **先验都乘同一个正数，后验不变** -/
theorem posterior_scale {k : Nat} (hk : 0 < k) (as : List Arch) (l : List String) :
    posterior (as.map (scale k)) l = posterior as l := by
  have hw : ∀ a, weight l (scale k a) = k * weight l a := by intro a; simp [weight, scale, Nat.mul_assoc]
  have ht : total (as.map (scale k)) l = k * total as l := by
    have := sum_map_mul k (as.map (weight l))
    simp only [List.map_map, Function.comp_def] at this
    simp only [total, List.map_map, Function.comp_def, hw, this]
  simp only [posterior, List.map_map, Function.comp_def, hw, ht]
  congr 1; funext a
  have hk' : (k : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  push_cast
  grind

end Hearthstone.Infer

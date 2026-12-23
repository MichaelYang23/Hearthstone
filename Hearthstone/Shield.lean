import Hearthstone.Random

/-!
# 有证明才改：网络加规则不会比只用网络差

一个会打牌的策略 `π`（比如网络），再加一个「证书」`cert`：在有些局面上，它给出一个**证明了这回合一定赢**的打法。
新的策略 `shield cert π`：有证书就用证书的打法，没有就照 `π` 打。这里证明：

* `value_le_shield`：不管对手是谁、怎么打，从任何局面开始、不管还能打几个回合，新策略赢的概率都**不小于** `π`；
* `value_shield_of_cert`：有证书的局面上，新策略赢的概率是 1，所以只要 `π` 在那里不是必胜，就严格更好；
* `shield_obs`：`π` 和证书都只看得到的东西时，新策略也只看得到的东西（不会因为加了规则就偷看）；
* `gamble_can_hurt`：条件「一定赢」不能去掉：换成「多半会赢」（这里是六成）的打法，可以比原来差。

**模型**：以自己的一个回合为一步。`next s m` 是自己在局面 `s` 按打法 `m` 打完这个回合、对手再打完他的回合以后，
下一次轮到自己时的局面的分布（对局结束了就是结束时的局面）。对手的策略、抽牌和随机效果都包在 `next` 里，
对它没有任何要求（只要概率加起来是 1），所以结论对每一个固定的对手都成立。局面 `S` 可以包括双方的记忆。

**和对局的 AI 的关系**：`exactLethal_found`、`robustExact_found`（找到的打法真的能斩杀、不管对手是哪个奥秘都能斩杀）
给出的就是这样的证书，所以这个定理说明为什么 `xl-`、`xs-` 这样的接法可以放心用，而按概率赌（`xp-`）没有这个保证。
对局程序（`Sim.lean`）没有逐行对应到这个模型上，这一步还没有证明。
-/

namespace Hearthstone.Shield

open Hearthstone

/-- 以自己的一个回合为一步的对局：`over` 是对局结束了没有、自己赢了没有 -/
structure Game (S M : Type) where
  over : S → Option Bool
  next : S → M → Dist S
  prob : ∀ s m, Dist.IsProb (next s m)

variable {S M : Type}

/-- 按策略 `π` 打，最多再打 `n` 个回合，从局面 `s` 赢的概率（打不完不算赢） -/
def value (G : Game S M) (π : S → M) : Nat → S → Rat
  | 0, s => if G.over s = some true then 1 else 0
  | n + 1, s =>
    match G.over s with
    | some b => if b then 1 else 0
    | none => (G.next s (π s)).expect (value G π n)

/-- 打法 `m` 在局面 `s` 这回合一定赢 -/
def Certain (G : Game S M) (s : S) (m : M) : Prop := ∀ y ∈ G.next s m, G.over y.2 = some true

/-- 有证书就用证书的打法，没有就照 `π` 打 -/
def shield (cert : S → Option M) (π : S → M) (s : S) : M := (cert s).getD (π s)

theorem value_of_won (G : Game S M) (π : S → M) {s : S} (h : G.over s = some true) :
    ∀ n, value G π n s = 1
  | 0 => by simp [value, h]
  | n + 1 => by simp [value, h]

theorem value_bounds (G : Game S M) (π : S → M) : ∀ n s, 0 ≤ value G π n s ∧ value G π n s ≤ 1
  | 0, s => by
    simp only [value]
    split <;> constructor <;> decide
  | n + 1, s => by
    simp only [value]
    split
    · split <;> constructor <;> decide
    · have h := Dist.expect_bounds (G.prob s (π s)).1 (fun px _ => value_bounds G π n px.2)
      rw [(G.prob s (π s)).2] at h
      exact h

theorem expect_mono {d : Dist S} {f g : S → Rat} (hd : ∀ px ∈ d, 0 ≤ px.1)
    (h : ∀ px ∈ d, f px.2 ≤ g px.2) : d.expect f ≤ d.expect g := by
  induction d with
  | nil => simp
  | cons px d ih =>
    have h1 := Rat.mul_le_mul_of_nonneg_left (h px (List.mem_cons_self ..)) (hd px (List.mem_cons_self ..))
    have h2 := ih (fun qy hq => hd qy (List.mem_cons_of_mem _ hq)) (fun qy hq => h qy (List.mem_cons_of_mem _ hq))
    simp only [Dist.expect_cons]
    grind

theorem expect_one (d : Dist S) : d.expect (fun _ => 1) = (d.map Prod.fst).sum := by
  induction d with
  | nil => rfl
  | cons px d ih => simp [ih, Rat.mul_one]

/-- 一定赢的打法打下去，赢的概率是 1 -/
theorem expect_of_certain (G : Game S M) (π : S → M) (n : Nat) {s : S} {m : M} (h : Certain G s m) :
    (G.next s m).expect (value G π n) = 1 := by
  rw [Dist.expect_congr (g := fun _ => 1) (fun px hp => value_of_won G π (h px hp) n), expect_one,
    (G.prob s m).2]

/-- **有证书的局面上，新策略赢的概率是 1** -/
theorem value_shield_of_cert (G : Game S M) (cert : S → Option M) (π : S → M) {s : S} {m : M}
    (hm : cert s = some m) (ho : G.over s = none) (hc : Certain G s m) (n : Nat) :
    value G (shield cert π) (n + 1) s = 1 := by
  have hs : shield cert π s = m := by simp [shield, hm]
  simp only [value, ho, hs]
  exact expect_of_certain G _ n hc

/-- **有证明才改，不会变差**：证书给出的打法都一定赢时，不管对手是谁（`G` 是任意的），从任何局面开始、不管还能打几个回合，
新策略赢的概率都不小于原来的 -/
theorem value_le_shield (G : Game S M) (cert : S → Option M) (π : S → M)
    (hc : ∀ s m, cert s = some m → G.over s = none → Certain G s m) :
    ∀ n s, value G π n s ≤ value G (shield cert π) n s
  | 0, _ => Rat.le_refl
  | n + 1, s => by
    cases ho : G.over s with
    | some b => simp only [value, ho]; exact Rat.le_refl
    | none =>
      cases hm : cert s with
      | some m =>
        rw [value_shield_of_cert G cert π hm ho (hc s m hm ho) n]
        exact (value_bounds G π (n + 1) s).2
      | none =>
        have hs : shield cert π s = π s := by simp [shield, hm]
        simp only [value, ho, hs]
        exact expect_mono (G.prob s (π s)).1 (fun px _ => value_le_shield G cert π hc n px.2)

/-- `π` 和证书都只看得到的东西（`obs`）时，新策略也只看得到的东西 -/
theorem shield_obs {V : Type} (obs : S → V) (cert : V → Option M) (π : V → M) :
    shield (cert ∘ obs) (π ∘ obs) = (fun v => (cert v).getD (π v)) ∘ obs := rfl

/-! ## 「一定赢」不能换成「多半会赢」 -/

/-- 两种打法：`true` 赌一把，六成赢、四成输；`false` 稳着打，九成赢。局面 0 还没打完，1 是赢了，其他是输了 -/
def gambleGame : Game Nat Bool where
  over s := if s = 0 then none else some (s == 1)
  next _ m := if m then [(6 / 10, 1), (4 / 10, 2)] else [(9 / 10, 1), (1 / 10, 2)]
  prob _ m := by cases m <;> constructor <;> decide +kernel

/-- 看到六成的机会就赌，比稳着打差（六成对九成） -/
theorem gamble_can_hurt :
    value gambleGame (shield (fun _ => some true) (fun _ => false)) 1 0 < value gambleGame (fun _ => false) 1 0 := by
  decide +kernel

end Hearthstone.Shield

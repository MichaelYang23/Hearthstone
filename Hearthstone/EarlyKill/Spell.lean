import Hearthstone.EarlyKill.Step

/-! # 施放法术（第 20 条）

`Run.cast`：真实局面走 `State.cast`，概括走 `Abs.cast`。随机飞弹、奥秘也是法术。 -/

namespace Hearthstone.EarlyKill

theorem pay_PQ (a : Abs) : a.pay.P = a.P ∧ a.pay.Q = a.Q := by unfold Abs.pay; split <;> exact ⟨rfl, rfl⟩

/-- 效果不改变「之后，对所有随从造成伤害」的次数 -/
theorem hitT_PQ (b : Nat) (τ : Abs.Tgt) (a : Abs) (x : Hit) : (a.hitT b τ x).P = a.P ∧ (a.hitT b τ x).Q = a.Q := by
  cases x <;> cases τ <;> first | exact ⟨rfl, rfl⟩ | exact pay_PQ _

theorem hitMine_PQ (a : Abs) (x : Hit) : (a.hitMine x).P = a.P ∧ (a.hitMine x).Q = a.Q := by
  cases x <;> first | exact ⟨rfl, rfl⟩ | exact pay_PQ _

theorem hitMe_PQ (a : Abs) (x : Hit) : (a.hitMe x).P = a.P ∧ (a.hitMe x).Q = a.Q := by cases x <;> exact ⟨rfl, rfl⟩
theorem hitFoes_PQ (a : Abs) (x : Hit) : (a.hitFoes x).P = a.P ∧ (a.hitFoes x).Q = a.Q := by cases x <;> exact ⟨rfl, rfl⟩

theorem fold_PQ {f : Abs → Hit → Abs} (h : ∀ a x, (f a x).P = a.P ∧ (f a x).Q = a.Q) (hs : List Hit) (a : Abs) :
    (hs.foldl f a).P = a.P ∧ (hs.foldl f a).Q = a.Q := by
  induction hs generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => exact ⟨(ih _).1.trans (h a x).1, (ih _).2.trans (h a x).2⟩

theorem eff_PQ (b : Nat) (τ : Abs.Tgt) (e : Effect) (a : Abs) : (Abs.eff b τ e a).P = a.P ∧ (Abs.eff b τ e a).Q = a.Q := by
  induction e generalizing a with
  | target sc hs => exact fold_PQ (hitT_PQ b τ) hs a
  | all g hs =>
    simp only [Abs.eff]
    have i : ∀ (q : Bool) {f : Abs → Hit → Abs}, (∀ a x, (f a x).P = a.P ∧ (f a x).Q = a.Q) → ∀ a : Abs,
        (if q = true then hs.foldl f a else a).P = a.P ∧ (if q = true then hs.foldl f a else a).Q = a.Q := fun q f h a => by
      split
      · exact fold_PQ h hs a
      · exact ⟨rfl, rfl⟩
    have h₁ := i g.myHero hitMe_PQ
    have h₂ := i g.myMinions hitMine_PQ
    have h₃ := i g.enemyHero (hitT_PQ b .foeH)
    have h₄ := i g.enemyMinions hitFoes_PQ
    exact ⟨(h₄ _).1.trans ((h₃ _).1.trans ((h₂ _).1.trans (h₁ a).1)), (h₄ _).2.trans ((h₃ _).2.trans ((h₂ _).2.trans (h₁ a).2))⟩
  | draw n => exact ⟨rfl, rfl⟩
  | gainArmor n => exact ⟨rfl, rfl⟩
  | summon n t opp =>
    simp only [Abs.eff]
    split
    · split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  | gainMana n => exact ⟨rfl, rfl⟩
  | both x y ih₁ ih₂ => exact ⟨(ih₂ _).1.trans (ih₁ a).1, (ih₂ _).2.trans (ih₁ a).2⟩

/-! ## 只会打到脸上的欠账 -/

theorem Mid.oweFace {K : Kit} {p : Phase} {g G : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a)
    {x : Nat} (hG : ∀ r, G r ≤ g r + (if r = .face then x else 0)) : Mid K p G rb hot s { a with T := a.T + x } := by
  obtain ⟨sta, num, env⟩ := h
  have le : ∀ r, r ≠ .face → val p s.me.board G r ≤ val p s.me.board g r := fun r hr => by
    have := hG r; rw [ite_eq_right hr] at this; unfold val; omega
  have lf : val p s.me.board G .face ≤ val p s.me.board g .face + x := by
    have := hG .face; rw [ite_eq_left rfl] at this; unfold val; omega
  refine ⟨sta.mono (fun r _ h₂ _ => le r h₂) sta.un sta.uf sta.sane (a.T + x) a.k a.X, ?_, { env with }⟩
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := num
  have l := fun r hr => le r hr
  refine ⟨?_, ?_, ?_, ?_, n₅, ?_, n₇⟩
  · have hp := phi_le (V := val p s.me.board G) (W := val p s.me.board g)
      (ph := val p s.me.board G .ph + wlife p s + s.characterHeals)
      (ph' := val p s.me.board g .ph + wlife p s + s.characterHeals) (x := x) (y := 0)
      (by have := l .w (by simp); omega) (l .au (by simp)) (by have := l .sn (by simp); have := l .sf (by simp); omega)
      (l .hl (by simp)) (by have := l .ph (by simp); omega) (l .gS (by simp)) (l .pend (by simp))
    have e := Nat.mul_le_mul_left hot (Nat.mul_le_mul (l .gD (by simp)) (l .px (by simp)))
    dsimp only
    omega
  · have e := Nat.mul_le_mul_left hot (Nat.mul_le_mul (l .dD (by simp)) (l .px (by simp)))
    have := l .kap (by simp)
    dsimp only
    omega
  · have := l .ph (by simp); dsimp only; omega
  · have := l .pend (by simp); exact n₄.imp id fun h => by dsimp only at h ⊢; omega
  · have := l .px (by simp)
    rcases n₆ with h | h | h
    · exact .inl h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr h)

/-- 「每当你施放一个法术」 -/
theorem cast_rule {p : Phase} {m : Minion} {ρ : Reaction}
    (h : trigRate p (nowS p m) (futS p m) (rushS p m) .castSpell ρ .bad = 0) :
    Local ρ ∧ ∀ r, cost p m ρ r ≤ if r = .face then trigRate p (nowS p m) (futS p m) (rushS p m) .castSpell ρ .gC else 0 := by
  cases ρ with
  | gain x y => exact ⟨trivial, fun r => by cases r <;> simp [cost, trigRate, Nat.mul_comm]⟩
  | gainTemp x => exact ⟨trivial, fun r => by cases r <;> simp [cost, trigRate, Nat.mul_comm]⟩
  | gainArmor n => exact ⟨trivial, fun r => by simp [cost]⟩
  | _ => simp [trigRate] at h

theorem Mid.beforeSpell {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    Mid K p zero 0 hot s.beforeSpell { a with T := a.T + a.gC } := by
  show Mid K p zero 0 hot ((s.fireSecretsOn .spellCast none).fireEvent .friendly .castSpell) _
  rw [fireSecretsOn_nil h.env.oSec.1]
  have hb := h.bad0
  have rule := fun m (hm : m ∈ s.me.board) tr (ht : m.trigger = some tr) (he : tr.event = .castSpell) =>
    cast_rule (p := p) (m := m) (ρ := tr.reaction) (by have := trig_bad hb hm ht; rwa [he] at this)
  refine Mid.fireEvent (fun m hm tr ht he => (rule m hm tr ht he).1) (Nat.le_refl _) (h.oweFace fun r => ?_)
  have hg : tot p .gC s.me.board ≤ a.gC := h.sta.rt .gC rfl
  have key : due (costOn p .castSpell) s.me.board r ≤ if r = .face then tot p .gC s.me.board else 0 := by
    by_cases hr : r = .face
    · rw [ite_eq_left hr]
      refine due_le fun m hm => ?_
      unfold costOn
      cases ht : m.trigger with
      | none => exact Nat.zero_le _
      | some tr =>
        dsimp only
        split
        · rename_i he
          have h₁ := (rule m hm tr ht he).2 r
          have h₂ := trig_le p .gC ht
          rw [ite_eq_left hr] at h₁
          rw [he] at h₂
          omega
        · exact Nat.zero_le _
    · rw [ite_eq_right hr]
      refine Nat.le_of_eq (due_zero fun m hm => ?_)
      unfold costOn
      cases ht : m.trigger with
      | none => rfl
      | some tr =>
        dsimp only
        split
        · rename_i he
          have h₁ := (rule m hm tr ht he).2 r
          rw [ite_eq_right hr] at h₁
          omega
        · rfl
  show 0 + due (costOn p .castSpell) s.me.board r ≤ 0 + _
  by_cases hr : r = .face
  · rw [ite_eq_left hr] at key ⊢; omega
  · rw [ite_eq_right hr] at key ⊢; omega

theorem Run.afterSpell {K : Kit} {p : Phase} {s : State} {b : Abs} (h : Run K p s b) :
    Run K p s.afterSpell (Abs.ticks b.P b) := by
  show Run K p ((s.fireSecretsOn .afterSpell none).fireEvent .friendly .afterSpell) _
  rw [fireSecretsOn_nil h.sec]
  obtain ⟨hot, h'⟩ := h
  have hp : tot p .P s.me.board ≤ b.P := h'.sta.rt .P rfl
  exact Run.foldTick (R := .P) (.inl ⟨rfl, rfl⟩) h'.bad0 (List.range s.me.board.length) b.P s b
    (fun i hi => List.mem_range.mp hi) (Nat.le_trans (sum_rateAt p .P _ _) hp) (Keeps.refl p _) ⟨hot, h'⟩

theorem Run.owe {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (n : Nat) : Run K p (s.owe n) a := by
  obtain ⟨hot, h⟩ := h
  exact ⟨hot, h.side0 (s' := s.owe n) (g' := zero) rfl (fun _ => Nat.le_refl _) { h.env with } rfl (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _)⟩

/-- 施放一个法术 -/
theorem Run.cast {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) {B : State → State} {A : Abs → Abs}
    (hB : ∀ x, Run K p x { a with T := a.T + a.gC } → Run K p (B x) (A { a with T := a.T + a.gC })) :
    Run K p (s.cast B) (a.cast A) := by
  obtain ⟨hot, h⟩ := h
  have e : s.cast B = (B s.beforeSpell).afterSpell := by
    unfold State.cast; rw [counterspell_nil h.env.oSec.1]
  rw [e]
  exact (hB _ ⟨hot, h.beforeSpell⟩).afterSpell

/-! ## 随机飞弹 -/

theorem Run.missile {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) {y : Rat × State} (hy : y ∈ s.missile) :
    Run K p y.2 { a with T := a.T + 1 } := by
  have hy := (Dist.mem_uniform hy).2
  obtain ⟨t, ht, e⟩ := List.mem_map.mp hy
  rw [← e]
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h.foeH1 (k := 0) (b := 0) (Nat.le_refl _) (.damage 1)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hot, h⟩ := h.foe1 0 0 (.damage 1) j
    exact ⟨hot, h.raiseT (Nat.le_succ _)⟩

theorem Run.missiles {K : Kit} {p : Phase} (n : Nat) : ∀ {s : State} {a : Abs}, Run K p s a → ∀ y ∈ s.missiles n,
    Run K p y.2 { a with T := a.T + n } := by
  induction n with
  | zero => intro s a h y hy; rw [Dist.mem_pure hy]; exact h
  | succ n ih =>
    intro s a h y hy
    obtain ⟨x, hx, z, hz, rfl⟩ := Dist.mem_bind hy
    have := ih (h.missile hx) z hz
    rwa [show a.T + (n + 1) = a.T + 1 + n by omega]

/-! ## 出牌时所处的阶段 -/

/-- 真实的阶段 `p` 和 `a.phase` 只差英雄还能攻击几次 -/
structure Main (p : Phase) (a : Abs) : Prop where
  now : p.now = true
  fut : p.fut = !a.two
  ends : p.ends = if a.two then 1 else 2
  hero : p.hero ≤ if a.two then 1 else 2

theorem Main.eq {p : Phase} {a : Abs} (h : Main p a) : p = { a.phase with hero := p.hero } ∧ p.hero ≤ a.phase.hero := by
  obtain ⟨now, fut, ends, hero⟩ := p
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃
  revert h₄
  unfold Abs.phase
  cases a.two <;> exact fun h₄ => ⟨rfl, h₄⟩

theorem Main.congr {p : Phase} {a b : Abs} (h : Main p a) (e : b.two = a.two) : Main p b :=
  ⟨h.now, by rw [e]; exact h.fut, by rw [e]; exact h.ends, by rw [e]; exact h.hero⟩

end Hearthstone.EarlyKill

import Hearthstone.EarlyKill.Spell

/-! # 武器和英雄技能（第 20 条） -/

namespace Hearthstone.EarlyKill

/-- 场上有「摧毁时消灭所有随从」的武器被摧毁 -/
theorem Run.doom {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) :
    Run K p ((Effect.all ⟨false, true, false, true⟩ [.destroy]).apply none s) a.killAll := by
  show Run K p (s.hitGroup ⟨false, true, false, true⟩ [.destroy]) _
  rw [hitGroup_eq]
  show Run K p (doFoes true [.destroy] (doMine true [.destroy] s)) _
  rw [doFoes_cons, doFoes_nil]
  obtain ⟨hot, h⟩ := h.mineEach 0 [.destroy]
  exact ⟨hot, h.foeAll .destroy rfl rfl⟩

/-- 没有武器了：英雄攻击的伤害只会变少 -/
theorem Mid.unarm {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    Mid K p g rb hot { s with me := { s.me with weapon := none } } a := by
  refine h.sub (s' := { s with me := { s.me with weapon := none } }) (fun r => Nat.le_refl _) (fun _ h => h) (Nat.le_refl _)
    (fun _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    ?_ (Nat.zero_le _) (Nat.le_refl _) { h.env with weapon := fun w hw => by cases hw } fun h0 => (h.num.cold h0).1
  show heroNow p s * s.me.hero.tempAtk + p.hero * 0 ≤ heroNow p s * s.me.hero.tempAtk + p.hero * watk s
  omega

/-- 换武器之前，原来的武器被摧毁 -/
def disarm (a : Abs) : Abs := if a.wd = 0 then a else a.killAll

theorem pay_two (a : Abs) : a.pay.two = a.two ∧ a.pay.wd = a.wd := by unfold Abs.pay; split <;> exact ⟨rfl, rfl⟩
theorem disarm_two (a : Abs) : (disarm a).two = a.two := by
  unfold disarm; split
  · rfl
  · exact (pay_two _).1

theorem Run.destroyWeapon {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) :
    Run K p s.destroyWeapon (disarm a) := by
  have idle : ∀ {s}, Run K p s a → Run K p s (disarm a) := fun h => by
    unfold disarm; split
    · exact h
    · exact h.killAll0
  unfold State.destroyWeapon
  cases hw : s.me.weapon with
  | none => exact idle h
  | some w =>
    have hd : w.deathrattle = none ∨ a.wd ≠ 0 ∧ w.deathrattle = some (.all ⟨false, true, false, true⟩ [.destroy]) := by
      obtain ⟨_, h⟩ := h; exact (h.env.weapon w hw).2
    have h₁ : Run K p { s with me := { s.me with weapon := none } } a := by
      obtain ⟨hot, h⟩ := h; exact ⟨hot, h.unarm⟩
    dsimp only
    rcases hd with hd | ⟨h0, hd⟩
    · rw [hd]; exact idle h₁
    · rw [hd]
      unfold disarm
      rw [ite_eq_right h0]
      exact h₁.doom

theorem dr_ok (d : Option Effect) (h : (match d with
      | none | some (.all ⟨false, true, false, true⟩ [.destroy]) => 0
      | _ => 1) = 0) : d = none ∨ d = some (.all ⟨false, true, false, true⟩ [.destroy]) := by
  split at h
  · exact .inl rfl
  · exact .inr rfl
  · omega

/-- 装上一把武器 -/
theorem Run.equip {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (hp : Main p a) (w : Weapon)
    (hT : (a.equip w).T < 1000) : Run K p (s.equip w) (a.equip w) := by
  have h₁ := h.destroyWeapon
  have hh : p.hero ≤ if (disarm a).two then 1 else 2 := by rw [disarm_two]; exact hp.hero
  have e : a.equip w = Abs.bad { disarm a with
      T := (disarm a).T + w.atk * (if (disarm a).two then 1 else 2)
        + (if w.lifesteal then (disarm a).hl * (if (disarm a).two then 1 else 2) else 0) + (if w.windfury then 1000 else 0)
      ph := (disarm a).ph + (if w.lifesteal then (if (disarm a).two then 1 else 2) else 0)
      wd := match w.deathrattle with | none => 0 | some _ => 1 }
      (match w.deathrattle with | none | some (.all ⟨false, true, false, true⟩ [.destroy]) => 0 | _ => 1) := by
    rfl
  rw [e] at hT ⊢
  revert h₁ hh hT
  generalize disarm a = a₁
  intro hT ⟨hot, h₁⟩ hh
  generalize (if a₁.two then 1 else 2) = H at hh hT ⊢
  show Run K p { s.destroyWeapon with me := { s.destroyWeapon.me with weapon := some w } } _
  generalize s.destroyWeapon = s₁ at h₁
  refine ⟨hot, ?_⟩
  -- 不允许的武器会让估计超过 1000
  have hwf : w.windfury = false := by
    cases hw : w.windfury
    · rfl
    · rw [hw] at hT; simp only [Abs.bad, ite_true] at hT; omega
  have hdr := dr_ok w.deathrattle
  revert hdr
  generalize hx : (match w.deathrattle with
      | none | some (.all ⟨false, true, false, true⟩ [.destroy]) => 0
      | _ => 1) = x at hT ⊢
  intro hdr
  have hx0 : x = 0 := by simp only [Abs.bad] at hT; omega
  have hdr' := hdr hx0
  clear hdr
  subst hx0
  obtain ⟨sta, num, env⟩ := h₁
  obtain ⟨a₁', a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩ := sta
  refine ⟨⟨a₁', a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ?_, ?_⟩
  · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := num
    have wl : wlife p { s₁ with me := { s₁.me with weapon := some w } } ≤ if w.lifesteal then H else 0 := by
      show (if w.lifesteal = true then p.hero else 0) ≤ _
      split <;> omega
    refine ⟨?_, n₂, ?_, n₄, n₅, n₆, n₇⟩
    · have hl : val p s₁.me.board zero .hl ≤ a₁.hl := a₂ .hl rfl
      have key : ∀ x, x ≤ (if w.lifesteal then H else 0) → dealt s₁ + (heroNow p s₁ * s₁.me.hero.tempAtk + p.hero * w.atk)
          + phi (val p s₁.me.board zero) (val p s₁.me.board zero .ph + x + s₁.characterHeals)
          + owedS p (freshes s₁.me.board) s₁.me.board + owedT p s₁.me.board
          + hot * (val p s₁.me.board zero .gD * val p s₁.me.board zero .px)
          ≤ a₁.T + w.atk * H + (if w.lifesteal then a₁.hl * H else 0) + (if w.windfury then 1000 else 0) + 1000 * 0 := by
        intro x hx
        have hp' := phi_le (V := val p s₁.me.board zero) (W := val p s₁.me.board zero)
          (ph := val p s₁.me.board zero .ph + x + s₁.characterHeals)
          (ph' := val p s₁.me.board zero .ph + wlife p s₁ + s₁.characterHeals) (x := 0) (y := if w.lifesteal then H else 0)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
        have e₁ := Nat.mul_le_mul_right (if w.lifesteal then H else 0) hl
        have e₂ : a₁.hl * (if w.lifesteal then H else 0) = if w.lifesteal then a₁.hl * H else 0 := by split <;> rfl
        have e₃ := Nat.mul_le_mul_right w.atk hh
        rw [Nat.mul_comm H] at e₃
        unfold heroPot at n₁
        omega
      exact key _ wl
    · show val p s₁.me.board zero .ph + wlife p { s₁ with me := { s₁.me with weapon := some w } } ≤ a₁.ph + if w.lifesteal then H else 0
      omega
  · refine { env with weapon := fun x hx => ?_ }
    have hx : some w = some x := hx
    cases hx
    refine ⟨hwf, ?_⟩
    rcases hdr' with h | h
    · exact .inl h
    · exact .inr ⟨by show (match w.deathrattle with | none => 0 | some _ => 1) ≠ 0; rw [h]; decide, h⟩

theorem killAll_T (a : Abs) : a.T ≤ a.killAll.T := hitMine_T a .destroy

theorem equip_T (a : Abs) (w : Weapon) : a.T ≤ (a.equip w).T := by
  have : a.T ≤ (if a.wd = 0 then a else a.killAll).T := by
    split
    · exact Nat.le_refl _
    · exact killAll_T a
  unfold Abs.equip Abs.bad
  dsimp only
  omega

theorem Run.two {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) : a.two = !p.fut := by
  obtain ⟨_, h⟩ := h; exact h.sta.two

/-- 打出一张武器牌：结算战吼，换上武器 -/
theorem Run.weapon {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (hp : Main p a) {name : String} {w : WeaponSpec}
    (i ov : Nat) (t : Option Target) (b : Abs)
    (hb : (w.battlecry = none ∧ b = a) ∨ ∃ e τ, w.battlecry = some e ∧ Is t τ ∧ b = Abs.eff 0 τ e a)
    (hT : (b.equip (Weapon.ofSpec name w)).T < 1000) :
    Run K p (s.resolveCard name (.weapon w) t ov i) (b.equip (Weapon.ofSpec name w)) := by
  have h₁ : Run K p (Effect.applyOpt w.battlecry t s) b := by
    rcases hb with ⟨e₀, rfl⟩ | ⟨e, τ, e₀, ht, rfl⟩
    · rw [e₀]; exact h
    · rw [e₀]
      have := h.eff (k := 0) (b := 0) (Nat.le_refl _) ht e (Nat.lt_of_le_of_lt (equip_T _ _) hT)
      rwa [Effect.boost_zero] at this
  exact (h₁.equip (hp.congr (h₁.two.trans h.two.symm)) _ hT).owe ov

end Hearthstone.EarlyKill

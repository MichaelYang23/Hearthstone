import Hearthstone.EarlyKill.Board

/-! # 一件事打在一个或者一组角色上（第 20 条）

真实局面挨一下，概括出来的局面也走 `Abs.hitT`、`Abs.hitMine` 等相应的一步。 -/

namespace Hearthstone.EarlyKill

/-- 场面换成 `B` 的局面 -/
def withBoard (s : State) (B : List Minion) : State := { s with me := { s.me with board := B } }

theorem Env.board {K : Kit} {p : Phase} {s : State} {a : Abs} (e : Env K p s a) {B : List Minion}
    (h : B.length ≤ 7) (T k X : Nat) : Env K p (withBoard s B) { a with T, k, X } :=
  ⟨e.oMax, e.oHp, e.oSec, e.oDeck, e.oBoard, e.mana, e.maxMana, e.power, e.pool, e.cards, e.deck,
    e.c0, e.c1, e.c2, e.hurt, e.weapon, e.hero, h⟩

/-- 静态部分只看各种影响：影响没有变大就还成立 -/
theorem Sta.mono {p : Phase} {B B' : List Minion} {g g' : Cred} {a : Abs} (h : Sta p B g a)
    (rt : ∀ r, r ≠ .w → r ≠ .face → r ≠ .fu → val p B' g' r ≤ val p B g r)
    (un : ∀ m ∈ B', nowS p m ≤ a.un) (uf : ∀ m ∈ B', futS p m ≤ a.uf) (sane : ∀ m ∈ B', Sane m)
    (T k X : Nat) : Sta p B' g' { a with T, k, X } := by
  refine ⟨h.two, fun r hr => ?_, un, uf, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_, h.both, fun h0 => ?_, sane⟩
  · exact Nat.le_trans (rt r (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr)) (h.rt r hr)
  · exact h.uf1 (Nat.lt_of_lt_of_le h0 (rt .sf (by simp) (by simp) (by simp)))
  · have := rt .bad (by simp) (by simp) (by simp); have := h.bad; omega
  · have := rt .hurt (by simp) (by simp) (by simp); have := h.hurt h0; omega
  · have := rt .bite (by simp) (by simp) (by simp); have := h.bite h0; omega
  · have := rt .gS (by simp) (by simp) (by simp)
    have := h.imp (Nat.le_trans h0 (rt .pend (by simp) (by simp) (by simp))); omega

theorem Sta.chg {p : Phase} {B B' : List Minion} {g : Cred} {a : Abs} (h : Sta p B g a)
    (rt : ∀ r, r ≠ .w → tot p r B' ≤ tot p r B)
    (each : ∀ m' ∈ B', ∃ m ∈ B, nowS p m' ≤ nowS p m ∧ futS p m' ≤ futS p m ∧ (Sane m → Sane m'))
    (T k X : Nat) : Sta p B' g { a with T, k, X } := by
  refine h.mono (fun r hr _ _ => Nat.add_le_add_right (rt r hr) _) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_) T k X
  · obtain ⟨x, hx, h₁, -⟩ := each m hm
    exact Nat.le_trans h₁ (h.un x hx)
  · obtain ⟨x, hx, -, h₁, -⟩ := each m hm
    exact Nat.le_trans h₁ (h.uf x hx)
  · obtain ⟨x, hx, -, -, h₁⟩ := each m hm
    exact h₁ (h.sane x hx)

theorem hot_step {hot hot' gd px gd' px' : Nat} (h : hot ≤ hot') (h₁ : gd' ≤ gd) (h₂ : px' ≤ px) {agd apx : Nat}
    (h₃ : gd ≤ agd) (h₄ : px ≤ apx) :
    hot' * (gd' * px') ≤ hot * (gd * px) + (hot' - hot) * (agd * apx) := by
  have e₁ : gd' * px' ≤ gd * px := Nat.mul_le_mul h₁ h₂
  have e₂ : gd' * px' ≤ agd * apx := Nat.mul_le_mul (Nat.le_trans h₁ h₃) (Nat.le_trans h₂ h₄)
  have e₃ : hot' = hot + (hot' - hot) := by omega
  rw [e₃, Nat.add_mul, Nat.add_sub_cancel_left]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)

/-- 场面变了，其他都不变 -/
theorem Mid.board {K : Kit} {p : Phase} {g : Cred} {rb hot hot' : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {dW dD dK dH dM : Nat} {B : List Minion} (c : BChg p dW dD dK dH dM s.me.board B)
    {T k X : Nat} (hh : hot ≤ hot')
    (hT : a.T + dW + dD + a.hl * dH + (hot' - hot) * (a.gD * a.px) ≤ T)
    (hk : a.k + dK + (hot' - hot) * (a.dD * a.px) ≤ k)
    (hX : min 7 (misses B + rb) ≤ X)
    (hhot : hot' = 0 ∨ val p s.me.board g .px = 0 ∨ min 7 a.n ≤ X)
    (cold : hot' = 0 → rb = 0 ∧ ∀ m ∈ B, m.damaged = 0 ∧ 0 < m.hp) :
    Mid K p g rb hot' (withBoard s B) { a with T, k, X } := by
  obtain ⟨sta, num, env⟩ := h
  have tr : ∀ r, r ≠ .w → val p B g r ≤ val p s.me.board g r := fun r hr => Nat.add_le_add_right (c.rt r hr) _
  have tw : val p B g .w ≤ val p s.me.board g .w + dW := by
    have := c.w; unfold val; omega
  have tph := tr .ph (by simp)
  have hpx : val p s.me.board g .px ≤ a.px := sta.rt .px rfl
  refine ⟨sta.chg c.rt c.each T k X, ?_, env.board (by rw [c.len]; exact env.len) T k X⟩
  refine ⟨?_, ?_, ?_, ?_, hX, ?_, cold⟩
  · have hN := num.T
    have hp := phi_le (V := val p B g) (W := val p s.me.board g)
      (ph := val p B g .ph + wlife p s + (withBoard s B).characterHeals)
      (ph' := val p s.me.board g .ph + wlife p s + s.characterHeals) (x := dW) (y := dH)
      (by have := tr .face (by simp); omega) (tr .au (by simp))
      (by have := tr .sn (by simp); have := tr .sf (by simp); omega) (tr .hl (by simp))
      (by have := c.heal; simp only [State.characterHeals, State.minionHeals, withBoard]; omega)
      (tr .gS (by simp)) (tr .pend (by simp))
    have hl : val p s.me.board g .hl * dH ≤ a.hl * dH := Nat.mul_le_mul_right _ (sta.rt .hl rfl)
    have ho := hot_step hh (tr .gD (by simp)) (tr .px (by simp)) (sta.rt .gD rfl) hpx
    have := c.owedT
    have := c.owedS (freshes s.me.board)
    show dealt s + heroPot p s + phi (val p B g) (val p B g .ph + wlife p s + (withBoard s B).characterHeals)
      + owedS p (freshes B) B + owedT p B + hot' * (val p B g .gD * val p B g .px) ≤ T
    rw [c.fresh]
    simp only [Abs.get] at *
    omega
  · have hN := num.k
    have ho := hot_step hh (tr .dD (by simp)) (tr .px (by simp)) (sta.rt .dD rfl) hpx
    have := c.owedK
    have := tr .kap (by simp)
    show s.me.hand.length + val p B g .kap + owedK p B + hot' * (val p B g .dD * val p B g .px) ≤ k
    simp only [Abs.get] at *
    omega
  · have := num.ph
    show val p B g .ph + wlife p s ≤ a.ph
    omega
  · rcases num.n with h | h
    · exact .inl h
    · refine .inr ?_
      have := tr .pend (by simp)
      have := c.len
      show B.length + val p B g .pend ≤ a.n
      omega
  · rcases hhot with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      have := tr .px (by simp)
      show val p B g .px = 0
      omega
    · exact .inr (.inr h)

/-! ## 友方随从 -/

/-- 存在一个 `hot`：动作进行到一半的不变量 -/
def Run (K : Kit) (p : Phase) (s : State) (a : Abs) : Prop := ∃ hot, Mid K p zero 0 hot s a

theorem Mid.missX {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    misses s.me.board ≤ a.X := by
  have h₁ := h.num.X
  have h₂ := misses_le s.me.board
  have h₃ := h.env.len
  omega

theorem Mid.lenN {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    s.me.board.length ≤ min 7 a.n := by
  have h₃ := h.env.len
  rcases h.num.n with h₁ | h₁ <;> omega

/-- 友方随从受伤或者死亡：概括里先加上 `dT`、`dK`，缺血数变成 `x`，再算上亡语 -/
theorem Mid.hurt {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a)
    {dD dK dM : Nat} {B : List Minion} (c : BChg p 0 dD dK 0 dM s.me.board B) {dT dk x : Nat}
    (h₁ : dD ≤ dT) (h₂ : dK ≤ dk) (h₃ : misses B ≤ x) :
    Run K p (withBoard s B) (Abs.pay { a with T := a.T + dT, k := a.k + dk, X := x }) := by
  have hpx : val p s.me.board zero .px ≤ a.px := h.sta.rt .px rfl
  have hl := h.lenN
  have hm := misses_le B
  have hc := c.len
  have e : (max hot 1 - hot) ≤ 1 := by omega
  have e₁ : (max hot 1 - hot) * (a.gD * a.px) ≤ a.gD * a.px := by
    have := Nat.mul_le_mul_right (a.gD * a.px) e; omega
  have e₂ : (max hot 1 - hot) * (a.dD * a.px) ≤ a.dD * a.px := by
    have := Nat.mul_le_mul_right (a.dD * a.px) e; omega
  refine ⟨max hot 1, ?_⟩
  unfold Abs.pay
  by_cases hz : a.px = 0
  · rw [ite_eq_left (show ({ a with T := a.T + dT, k := a.k + dk, X := x } : Abs).px = 0 from hz)]
    rw [hz] at e₁ e₂
    refine h.board c (by omega) ?_ ?_ ?_ ?_ (by omega)
    · rw [hz]; omega
    · rw [hz]; omega
    · omega
    · exact .inr (.inl (by omega))
  · rw [ite_eq_right (show ¬ ({ a with T := a.T + dT, k := a.k + dk, X := x } : Abs).px = 0 from hz)]
    refine h.board c (by omega) ?_ ?_ ?_ ?_ (by omega)
    · dsimp only; omega
    · dsimp only; omega
    · show _ ≤ min 7 a.n; omega
    · exact .inr (.inr (Nat.le_refl _))

/-- 友方随从变了，但没有受伤也没有死亡 -/
theorem Mid.mild {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a)
    {dW dH : Nat} {B : List Minion} (c : BChg p dW 0 0 dH 0 s.me.board B) {dT : Nat}
    (h₁ : dW + a.hl * dH ≤ dT)
    (cold : hot = 0 → ∀ m ∈ B, m.damaged = 0 ∧ 0 < m.hp) :
    Run K p (withBoard s B) { a with T := a.T + dT } := by
  have := h.missX
  have := c.miss
  refine ⟨hot, h.board (T := a.T + dT) (k := a.k) (X := a.X) c (Nat.le_refl _) ?_ ?_ ?_ ?_ fun h0 => ⟨rfl, cold h0⟩⟩
  · rw [Nat.sub_self, Nat.zero_mul]; omega
  · rw [Nat.sub_self, Nat.zero_mul]; omega
  · omega
  · exact h.num.hotX

/-- 不伤害、不消灭的一件事：没受伤的活随从还是没受伤的活随从 -/
theorem Hit.onMinion_cold {x : Hit} {m : Minion} (hs : Sane m) (h : m.damaged = 0 ∧ 0 < m.hp)
    (h₁ : ∀ n, x ≠ .damage n) (h₂ : x ≠ .destroy) : (x.onMinion m).damaged = 0 ∧ 0 < (x.onMinion m).hp := by
  obtain ⟨hd, hp⟩ := h
  obtain ⟨-, -, s₃⟩ := hs
  cases x with
  | damage n => exact absurd rfl (h₁ n)
  | destroy => exact absurd rfl h₂
  | heal n =>
    simp only [Hit.onMinion, Minion.heal]
    split
    · exact ⟨hd, by dsimp only; omega⟩
    · exact ⟨hd, hp⟩
  | buff a b => exact ⟨hd, by simp only [Hit.onMinion, Minion.buff]; omega⟩
  | silence => exact ⟨hd, by simp only [Hit.onMinion, Minion.silence]; omega⟩
  | freeze => exact ⟨hd, hp⟩
  | tempAtk n => exact ⟨hd, hp⟩
  | immune => exact ⟨hd, hp⟩

theorem Mid.saneB {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    ∀ m ∈ s.me.board, Sane m := fun m hm => h.sta.sane m hm

theorem Run.mineAt {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (b : Nat) (x : Hit) (i : Nat) :
    Run K p (withBoard s (updateAt x.onMinion s.me.board i)) (a.hitT b .mine x) := by
  obtain ⟨hot, h⟩ := h
  have hs := h.saneB
  have c := BChg.hitAt (p := p) (un := a.un) (uf := a.uf) (fun m hm => h.sta.un m hm)
    (fun m hm => h.sta.uf m hm) hs x i
  have hX := h.missX
  have hl := h.lenN
  have hm := misses_le (updateAt x.onMinion s.me.board i)
  have hlen := c.len
  have hmiss := c.miss
  have gd : tot p .gD s.me.board ≤ a.gD := h.sta.rt .gD rfl
  have dd : tot p .dD s.me.board ≤ a.dD := h.sta.rt .dD rfl
  have cold : (∀ n, x ≠ .damage n) → x ≠ .destroy → hot = 0 →
      ∀ m ∈ updateAt x.onMinion s.me.board i, m.damaged = 0 ∧ 0 < m.hp := by
    intro h₁ h₂ h0 m hm
    have hc := (h.num.cold h0).2
    rcases mem_updateAt hm with hm | ⟨y, hy, rfl⟩
    · exact hc m hm
    · exact Hit.onMinion_cold (hs y hy) (hc y hy) h₁ h₂
  cases x with
  | damage n =>
    simp only [one1] at c hmiss
    exact h.hurt (dT := a.gD) (dk := a.dD) c (by omega) (by omega) (by omega)
  | destroy =>
    simp only [one1] at c hmiss
    exact h.hurt (dT := 0) (dk := 0) c (by omega) (by omega) (by omega)
  | heal n =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := a.hl) (by omega) (cold (by simp) (by simp))
  | buff y z =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := y * (a.un + a.uf)) (by omega) (cold (by simp) (by simp))
  | tempAtk y =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := y * a.un) (by omega) (cold (by simp) (by simp))
  | freeze =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))
  | immune =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))
  | silence =>
    simp only [one1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))

theorem Run.mineAll {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (x : Hit) :
    Run K p (withBoard s (s.me.board.map x.onMinion)) (a.hitMine x) := by
  obtain ⟨hot, h⟩ := h
  have hs := h.saneB
  have c := BChg.hitAll (p := p) hs x
  have hX := h.missX
  have hl := h.lenN
  have hm := misses_le (s.me.board.map x.onMinion)
  have hlen := c.len
  have gd : tot p .gD s.me.board ≤ a.gD := h.sta.rt .gD rfl
  have dd : tot p .dD s.me.board ≤ a.dD := h.sta.rt .dD rfl
  have sn : tot p .sn s.me.board ≤ a.sn := h.sta.rt .sn rfl
  have sf : tot p .sf s.me.board ≤ a.sf := h.sta.rt .sf rfl
  have cold : (∀ n, x ≠ .damage n) → x ≠ .destroy → hot = 0 →
      ∀ m ∈ s.me.board.map x.onMinion, m.damaged = 0 ∧ 0 < m.hp := by
    intro h₁ h₂ h0 m hm
    have hc := (h.num.cold h0).2
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact Hit.onMinion_cold (hs y hy) (hc y hy) h₁ h₂
  cases x with
  | damage n =>
    simp only [all1] at c
    exact h.hurt (dT := a.gD) (dk := a.dD) c (by omega) (by omega) (by omega)
  | destroy =>
    simp only [all1] at c
    exact h.hurt (dT := 0) (dk := 0) c (by omega) (by omega) (by omega)
  | heal n =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := a.hl * a.X) (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ hX) (cold (by simp) (by simp))
  | buff y z =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := y * (a.sn + a.sf)) (by have := Nat.mul_le_mul_left y (Nat.add_le_add sn sf); omega)
      (cold (by simp) (by simp))
  | tempAtk y =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := y * a.sn) (by have := Nat.mul_le_mul_left y sn; omega) (cold (by simp) (by simp))
  | freeze =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))
  | immune =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))
  | silence =>
    simp only [all1] at c
    exact h.mild (c.weaken (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (dT := 0) (by omega) (cold (by simp) (by simp))

end Hearthstone.EarlyKill

import Hearthstone.EarlyKill.Eff

/-! # 打出一张牌的效果（第 20 条）

`Run.eff`：真实局面结算一个（带目标的）效果，概括走 `Abs.eff` 那一步。 -/

namespace Hearthstone.EarlyKill

/-! ## 只把概括往坏处放宽 -/

theorem Mid.raise {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {T k hurt bite : Nat} (hT : a.T ≤ T) (hk : a.k ≤ k) (h₁ : hurt = 0 → a.hurt = 0)
    (h₂ : bite = 0 → a.bite = 0) (h₃ : bite = 0 ∨ hurt ≠ 0) :
    Mid K p g rb hot s { a with T, k, hurt, bite } := by
  refine h.side (s' := s) (T := T) (k := k) (hurt := hurt) (bite := bite) (mana := a.mana) (x := 0) rfl (fun _ => Nat.le_refl _)
    h₁ h₂ h₃ ?_ rfl (by omega) (by omega) (by omega)
  exact { h.env with
    oBoard := fun m hm => ⟨(h.env.oBoard m hm).1, fun h0 => (h.env.oBoard m hm).2 (h₂ h0)⟩
    hurt := fun h0 => h.env.hurt (h₁ h0) }

theorem Mid.raiseT {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {T : Nat} (hT : a.T ≤ T) : Mid K p g rb hot s { a with T } :=
  h.raise (T := T) (k := a.k) (hurt := a.hurt) (bite := a.bite) hT (Nat.le_refl _) id id h.sta.both

theorem Mid.raiseHurt {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) : Mid K p g rb hot s { a with hurt := 1 } :=
  h.raise (T := a.T) (k := a.k) (hurt := 1) (bite := a.bite) (Nat.le_refl _) (Nat.le_refl _) (by simp) id (.inr (by simp))

theorem Mid.raiseBite {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) : Mid K p g rb hot s { a with bite := 1, hurt := 1 } :=
  h.raise (T := a.T) (k := a.k) (hurt := 1) (bite := 1) (Nat.le_refl _) (Nat.le_refl _) (by simp) (by simp) (.inr (by simp))

/-! ## 目标 -/

/-- 目标 `t` 属于 `τ` 这一类。没有目标时（战吼没有合法目标），当作打在不存在的随从上 -/
def Is : Option Target → Abs.Tgt → Prop
  | none, τ => τ = .no ∨ τ = .mine ∨ τ = .foe
  | some (.minion .friendly _), τ => τ = .mine
  | some (.minion .enemy _), τ => τ = .foe
  | some (.hero .friendly), τ => τ = .myH
  | some (.hero .enemy), τ => τ = .foeH

/-- 对目标做一件事；没有目标时什么也不发生 -/
def hitOpt (s : State) (t : Option Target) (hits : List Hit) : State :=
  match t with
  | some tgt => s.hitTarget tgt hits
  | none => s

theorem onMinionAll_cons (x : Hit) (xs : List Hit) :
    Hit.onMinionAll (x :: xs) = Hit.onMinionAll xs ∘ Hit.onMinion x := rfl

theorem hitOpt_cons (s : State) (t : Option Target) (x : Hit) (xs : List Hit) :
    hitOpt s t (x :: xs) = hitOpt (hitOpt s t [x]) t xs := by
  cases t with
  | none => rfl
  | some t =>
    cases t with
    | hero side => cases side <;> rfl
    | minion side i =>
      cases side with
      | friendly =>
        show withBoard s (updateAt (Hit.onMinionAll (x :: xs)) s.me.board i)
          = withBoard s (updateAt (Hit.onMinionAll xs) (updateAt (Hit.onMinionAll [x]) s.me.board i) i)
        rw [updateAt_comp]; rfl
      | enemy =>
        show ({ s with opp := { s.opp with board := updateAt (Hit.onMinionAll (x :: xs)) s.opp.board i } } : State)
          = { s with opp := { s.opp with board := updateAt (Hit.onMinionAll xs) (updateAt (Hit.onMinionAll [x]) s.opp.board i) i } }
        rw [updateAt_comp]; rfl

theorem hitOpt_nil (s : State) (t : Option Target) : hitOpt s t [] = s := by
  cases t with
  | none => rfl
  | some t =>
    cases t with
    | hero side => cases side <;> rfl
    | minion side i =>
      cases side with
      | friendly =>
        show withBoard s (updateAt (fun m => m) s.me.board i) = s
        rw [updateAt_id]; rfl
      | enemy =>
        show ({ s with opp := { s.opp with board := updateAt (fun m => m) s.opp.board i } } : State) = s
        rw [updateAt_id]

theorem withBoard_self (s : State) : withBoard s s.me.board = s := rfl

theorem updateAt_length_self (f : Minion → Minion) (l : List Minion) : updateAt f l l.length = l :=
  updateAt_none (by simp)

theorem Run.mine1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (k b : Nat) (x : Hit) (i : Nat) :
    Run K p (withBoard s (updateAt (x.boost k).onMinion s.me.board i)) (a.hitT b .mine x) := by
  have := h.mineAt b (x.boost k) i
  cases x <;> exact this

theorem Run.foe1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (k b : Nat) (x : Hit) (i : Nat) :
    Run K p { s with opp := { s.opp with board := updateAt (x.boost k).onMinion s.opp.board i } } (a.hitT b .foe x) := by
  obtain ⟨hot, h⟩ := h
  refine ⟨hot, ?_⟩
  cases x with
  | damage n => exact h.foeAt (.damage (n + k)) (.inl rfl) i (T := a.T) (by simp [Hit.isHeal])
  | heal n => exact h.foeAt (.heal n) (.inl rfl) i (T := a.T + a.hl) (by simp [Hit.isHeal])
  | buff y z => exact h.raiseBite.foeAt (.buff y z) (.inr (by simp)) i (T := a.T) (by simp [Hit.isHeal])
  | tempAtk y => exact h.raiseBite.foeAt (.tempAtk y) (.inr (by simp)) i (T := a.T) (by simp [Hit.isHeal])
  | freeze => exact h.foeAt .freeze (.inl rfl) i (T := a.T) (by simp [Hit.isHeal])
  | immune => exact h.foeAt .immune (.inl rfl) i (T := a.T) (by simp [Hit.isHeal])
  | silence => exact h.foeAt .silence (.inl rfl) i (T := a.T) (by simp [Hit.isHeal])
  | destroy => exact h.foeAt .destroy (.inl rfl) i (T := a.T) (by simp [Hit.isHeal])

theorem Mid.myTemp {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (n : Nat) :
    Mid K p g rb hot { s with me := { s.me with hero := { s.me.hero with tempAtk := s.me.hero.tempAtk + n } } }
      { a with T := a.T + n } := by
  refine h.side (s' := { s with me := { s.me with hero := { s.me.hero with tempAtk := s.me.hero.tempAtk + n } } })
    (T := a.T + n) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := 0) rfl (fun _ => Nat.le_refl _) id id
    h.sta.both ?_ rfl ?_ (Nat.le_refl _) (Nat.le_refl _)
  · exact { h.env with }
  · have hn : heroNow p s ≤ 1 := by unfold heroNow; split <;> omega
    have e := Nat.mul_le_mul_right n hn
    show dealt s + (heroNow p s * (s.me.hero.tempAtk + n) + p.hero * watk s) + g .face + a.hl * 0 + a.T
      ≤ dealt s + (heroNow p s * s.me.hero.tempAtk + p.hero * watk s) + g .face + (a.T + n)
    rw [Nat.mul_add (heroNow p s)]
    omega

/-- 对自己的英雄做一件事（治疗时先按「一定缺血」估计） -/
theorem Run.myH1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (k b : Nat) (x : Hit) :
    Run K p { s with me := (x.boost k).onPlayer s.me } (a.hitT b .myH x) := by
  obtain ⟨hot, h⟩ := h
  refine ⟨hot, ?_⟩
  cases x with
  | damage n => exact h.raiseHurt.heroHurt (by simp) (n + k)
  | heal n =>
    obtain ⟨_, _, e, h₁, -⟩ := Hero.heal_kept s.me.hero n
    have h₂ : (s.me.hero.heal n).healed ≤ s.me.hero.healed + 1 := by rw [e]; exact h₁
    exact h.healMe (T := a.T + a.hl) (x := 1) (fun _ => Nat.le_refl _) n (by omega) (by omega)
  | buff y z => exact h
  | tempAtk y => exact h.myTemp y
  | freeze => exact h.myFreeze (frozen := true) (immune := s.me.hero.immune)
  | immune => exact h.myFreeze (frozen := s.me.hero.frozen) (immune := true)
  | silence => exact h
  | destroy => exact h

theorem Run.myHero1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (b : Nat) (x : Hit) :
    Run K p { s with me := (x.boost b).onPlayer s.me } (a.hitMe x) := by
  cases x with
  | heal n =>
    by_cases h0 : a.hurt = 0
    · obtain ⟨hot, h⟩ := h
      obtain ⟨_, _, e, h₁, -, -, h₄⟩ := Hero.heal_kept s.me.hero n
      refine ⟨hot, h.healMe (T := a.T + a.hl * a.hurt) (x := 0) (fun _ => Nat.le_refl _) n ?_ (by omega)⟩
      rw [e, h₄ (h.env.hurt h0).1]; exact Nat.le_refl _
    · obtain ⟨hot, h⟩ := h.myH1 b b (.heal n)
      refine ⟨hot, h.raiseT (T := a.T + a.hl * a.hurt) ?_⟩
      have := Nat.mul_le_mul_left a.hl (Nat.pos_of_ne_zero h0)
      show a.T + a.hl ≤ _
      omega
  | damage n => exact h.myH1 b b (.damage n)
  | tempAtk y => exact h.myH1 b b (.tempAtk y)
  | buff y z => exact h
  | freeze => exact h.myH1 b b .freeze
  | immune => exact h.myH1 b b .immune
  | silence => exact h
  | destroy => exact h

theorem Run.foeH1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) {k b : Nat} (hk : k ≤ b) (x : Hit) :
    Run K p { s with opp := (x.boost k).onPlayer s.opp } (a.hitT b .foeH x) := by
  obtain ⟨hot, h⟩ := h
  refine ⟨hot, ?_⟩
  cases x with
  | damage n => exact h.damageOpp (T := a.T + (n + b)) (fun _ => Nat.le_refl _) (by omega)
  | heal n => exact h.healOpp (T := a.T + a.hl) (x := 1) (fun _ => Nat.le_refl _) n (by omega) (by omega)
  | buff y z => exact h
  | tempAtk y => exact h.oppFreeze (frozen := s.opp.hero.frozen) (immune := s.opp.hero.immune) (tempAtk := s.opp.hero.tempAtk + y)
  | freeze => exact h.oppFreeze (frozen := true) (immune := s.opp.hero.immune) (tempAtk := s.opp.hero.tempAtk)
  | immune => exact h.oppFreeze (frozen := s.opp.hero.frozen) (immune := true) (tempAtk := s.opp.hero.tempAtk)
  | silence => exact h
  | destroy => exact h

/-- 对目标做一件事 -/
theorem Run.hit1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) {k b : Nat} (hk : k ≤ b) (x : Hit)
    {t : Option Target} {τ : Abs.Tgt} (ht : Is t τ) : Run K p (hitOpt s t [x.boost k]) (a.hitT b τ x) := by
  cases t with
  | none =>
    rcases ht with rfl | rfl | rfl
    · cases x <;> exact h
    · have := h.mine1 k b x s.me.board.length
      rwa [updateAt_length_self] at this
    · have := h.foe1 k b x s.opp.board.length
      rwa [updateAt_length_self] at this
  | some t =>
    cases t with
    | hero side =>
      cases side with
      | friendly => cases ht; exact h.myH1 k b x
      | enemy => cases ht; exact h.foeH1 hk x
    | minion side i =>
      cases side with
      | friendly => cases ht; exact h.mine1 k b x i
      | enemy => cases ht; exact h.foe1 k b x i

theorem Run.hits {K : Kit} {p : Phase} {k b : Nat} (hk : k ≤ b) (hs : List Hit) {s : State} {a : Abs} (h : Run K p s a)
    {t : Option Target} {τ : Abs.Tgt} (ht : Is t τ) :
    Run K p (hitOpt s t (hs.map (Hit.boost k))) (hs.foldl (Abs.hitT b τ) a) := by
  induction hs generalizing s a with
  | nil => rw [List.map_nil, hitOpt_nil]; exact h
  | cons x xs ih =>
    rw [List.map_cons, hitOpt_cons]
    exact ih (h.hit1 hk x ht)

/-! ## 一组角色 -/

theorem Run.myHeroAll {K : Kit} {p : Phase} (b : Nat) (hs : List Hit) {s : State} {a : Abs} (h : Run K p s a) :
    Run K p (doMyHero true (hs.map (Hit.boost b)) s) (hs.foldl Abs.hitMe a) := by
  induction hs generalizing s a with
  | nil => exact h
  | cons x xs ih => exact ih (h.myHero1 b x)

theorem Run.oppHeroAll {K : Kit} {p : Phase} {k b : Nat} (hk : k ≤ b) (hs : List Hit) {s : State} {a : Abs} (h : Run K p s a) :
    Run K p (doOppHero true (hs.map (Hit.boost k)) s) (hs.foldl (Abs.hitT b .foeH) a) := by
  induction hs generalizing s a with
  | nil => exact h
  | cons x xs ih => exact ih (h.foeH1 hk x)

theorem doMine_cons (x : Hit) (xs : List Hit) (s : State) :
    doMine true (x :: xs) s = doMine true xs (withBoard s (s.me.board.map x.onMinion)) := by
  show withBoard s (s.me.board.map (Hit.onMinionAll (x :: xs)))
    = withBoard s ((s.me.board.map x.onMinion).map (Hit.onMinionAll xs))
  rw [List.map_map]; rfl

theorem doMine_nil (s : State) : doMine true [] s = s := by
  show withBoard s (s.me.board.map fun m => m) = s
  rw [List.map_id']; rfl

theorem doFoes_cons (x : Hit) (xs : List Hit) (s : State) :
    doFoes true (x :: xs) s = doFoes true xs { s with opp := { s.opp with board := s.opp.board.map x.onMinion } } := by
  show ({ s with opp := { s.opp with board := s.opp.board.map (Hit.onMinionAll (x :: xs)) } } : State)
    = { s with opp := { s.opp with board := (s.opp.board.map x.onMinion).map (Hit.onMinionAll xs) } }
  rw [List.map_map]; rfl

theorem doFoes_nil (s : State) : doFoes true [] s = s := by
  show ({ s with opp := { s.opp with board := s.opp.board.map fun m => m } } : State) = s
  rw [List.map_id']

theorem Run.mineAll1 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (b : Nat) (x : Hit) :
    Run K p (withBoard s (s.me.board.map (x.boost b).onMinion)) (a.hitMine x) := by
  have := h.mineAll (x.boost b)
  cases x <;> exact this

theorem Run.mineEach {K : Kit} {p : Phase} (b : Nat) (hs : List Hit) {s : State} {a : Abs} (h : Run K p s a) :
    Run K p (doMine true (hs.map (Hit.boost b)) s) (hs.foldl Abs.hitMine a) := by
  induction hs generalizing s a with
  | nil => rw [List.map_nil, doMine_nil]; exact h
  | cons x xs ih =>
    rw [List.map_cons, doMine_cons]
    exact ih (h.mineAll1 b x)

/-! ### 所有敌方随从：没有考虑到的事会让伤害的估计超过 1000 -/

theorem hitFoes_T (a : Abs) (x : Hit) : a.T ≤ (a.hitFoes x).T := by
  cases x <;> simp [Abs.hitFoes, Abs.bad]

theorem foldFoes_T (hs : List Hit) (a : Abs) : a.T ≤ (hs.foldl Abs.hitFoes a).T := by
  induction hs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (hitFoes_T a x) (ih _)

theorem Run.foesEach {K : Kit} {p : Phase} (b : Nat) (hs : List Hit) {s : State} {a : Abs} (h : Run K p s a)
    (hT : (hs.foldl Abs.hitFoes a).T < 1000) :
    Run K p (doFoes true (hs.map (Hit.boost b)) s) (hs.foldl Abs.hitFoes a) := by
  induction hs generalizing s a with
  | nil => rw [List.map_nil, doFoes_nil]; exact h
  | cons x xs ih =>
    rw [List.map_cons, doFoes_cons]
    have h1 := Nat.lt_of_le_of_lt (foldFoes_T xs (a.hitFoes x)) hT
    refine ih ?_ hT
    obtain ⟨hot, h⟩ := h
    refine ⟨hot, ?_⟩
    cases x with
    | damage n => exact h.foeAll (.damage (n + b)) rfl rfl
    | heal n => simp [Abs.hitFoes, Abs.bad] at h1; omega
    | buff y z => simp [Abs.hitFoes, Abs.bad] at h1; omega
    | tempAtk y => simp [Abs.hitFoes, Abs.bad] at h1; omega
    | freeze => exact h.foeAll .freeze rfl rfl
    | immune => exact h.foeAll .immune rfl rfl
    | silence => exact h.foeAll .silence rfl rfl
    | destroy => exact h.foeAll .destroy rfl rfl

/-! ## 召唤：先记一笔欠账 -/

theorem Abs.one_phase {p : Phase} {a : Abs} (h : a.two = !p.fut) : one a.phase = one p := by
  unfold Abs.phase one
  rw [h]
  cases p.fut <;> rfl

theorem Mid.lend {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (c x : Nat) (hT : (a.bodies c x).T < 1000) {G : Cred}
    (hG : ∀ r, G r = g r + c * summonRate p x r) : Mid K p G rb hot s (a.bodies c x) := by
  have e := Abs.one_phase h.sta.two
  have o : one p = 0 ∨ one p = 1 := by unfold one; split <;> simp
  obtain ⟨sta, num, env⟩ := h
  have w : ∀ r, val p s.me.board G r = val p s.me.board g r + c * summonRate p x r :=
    fun r => by unfold val; rw [hG]; omega
  have gS0 : 20 ≤ a.n + c → a.gS = 0 := by
    intro h0
    simp only [Abs.bodies, ite_eq_left h0] at hT
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨sta.two, fun r hr => ?_, sta.un, fun m hm => ?_, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_, sta.both,
      fun h0 => ?_, sta.sane⟩
    · have := sta.rt r hr
      rw [w]
      cases r <;> simp only [summonRate, Nat.mul_zero, Nat.add_zero] <;> first | exact this | cases hr | skip
      simp only [Abs.bodies, Abs.get, e] at this ⊢; omega
    · have := sta.uf m hm
      simp only [Abs.bodies]; omega
    · simp only [Abs.bodies, e]
      by_cases h1 : c * one p = 0
      · have := sta.uf1 (by rw [w] at h0; simp only [summonRate] at h0; omega)
        omega
      · rw [ite_eq_right h1]; omega
    · rw [w]; exact sta.bad
    · rw [w]; exact sta.hurt h0
    · rw [w]; exact sta.bite h0
    · rw [w] at h0 ⊢
      simp only [summonRate, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at h0 ⊢
      have hg := sta.rt .gS rfl
      rcases num.n with h1 | h1
      · have := gS0 (by omega); simp only [Abs.get] at hg; omega
      · have := gS0 (by omega); simp only [Abs.get] at hg; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, num.cold⟩
    · have hN := num.T
      have h₁ : val p s.me.board g .au ≤ a.au := sta.rt .au rfl
      have h₂ : val p s.me.board g .gS ≤ a.gS := sta.rt .gS rfl
      have e₁ := Nat.mul_le_mul_right c h₁
      have e₂ := Nat.mul_le_mul_right c h₂
      have hp : phi (val p s.me.board G) (val p s.me.board G .ph + wlife p s + s.characterHeals)
          ≤ phi (val p s.me.board g) (val p s.me.board g .ph + wlife p s + s.characterHeals)
            + (c * one p * (x + a.au) + c * a.gS) := by
        unfold phi
        simp only [w, summonRate, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
        rw [Nat.mul_add (val p s.me.board g .gS)]
        rcases o with o | o
        · simp only [o, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
          rw [Nat.mul_comm c a.gS]; omega
        · simp only [o, Nat.mul_one]
          rw [← Nat.add_assoc (val p s.me.board g .sn), Nat.mul_add (val p s.me.board g .au) _ c, Nat.mul_add c x,
            Nat.mul_comm c a.au, Nat.mul_comm c a.gS]
          omega
      rw [w .gD, w .px]
      simp only [Abs.bodies, e, summonRate, Nat.mul_zero, Nat.add_zero]
      omega
    · have hN := num.k
      rw [w .kap, w .dD, w .px]
      exact hN
    · rw [w .ph]; exact num.ph
    · rw [w .pend]
      simp only [Abs.bodies, summonRate, Nat.mul_one]
      rcases num.n with h1 | h1
      · exact .inl (by omega)
      · exact .inr (by omega)
    · have hN := num.X
      simp only [Abs.bodies]
      split <;> omega
    · rw [w .px]
      simp only [Abs.bodies, summonRate, Nat.mul_zero, Nat.add_zero]
      have hx : val p s.me.board g .px ≤ a.px := sta.rt .px rfl
      by_cases h1 : a.px = 0
      · exact .inr (.inl (by omega))
      · rw [ite_eq_right h1]; exact .inr (.inr (by omega))
  · exact { env with }

/-! ## 整个效果 -/

theorem hitT_T (b : Nat) (τ : Abs.Tgt) (a : Abs) (x : Hit) : a.T ≤ (a.hitT b τ x).T := by
  cases x <;> cases τ <;> simp only [Abs.hitT, Abs.hit1, Abs.kill1, Abs.pay] <;> (try split) <;> first | omega | (dsimp only; omega)

theorem hitMine_T (a : Abs) (x : Hit) : a.T ≤ (a.hitMine x).T := by
  cases x <;> simp only [Abs.hitMine, Abs.hitAll, Abs.killAll, Abs.pay] <;> (try split) <;> first | omega | (dsimp only; omega)

theorem hitMe_T (a : Abs) (x : Hit) : a.T ≤ (a.hitMe x).T := by
  cases x <;> simp only [Abs.hitMe] <;> omega

theorem fold_T {f : Abs → Hit → Abs} (hf : ∀ a x, a.T ≤ (f a x).T) (hs : List Hit) (a : Abs) : a.T ≤ (hs.foldl f a).T := by
  induction hs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (hf a x) (ih _)

theorem eff_T (b : Nat) (τ : Abs.Tgt) (e : Effect) (a : Abs) : a.T ≤ (Abs.eff b τ e a).T := by
  induction e generalizing a with
  | target sc hs => exact fold_T (hitT_T b τ) hs a
  | all g hs =>
    simp only [Abs.eff]
    have h₁ : ∀ a : Abs, a.T ≤ (if g.myHero = true then hs.foldl Abs.hitMe a else a).T := fun a => by
      split
      · exact fold_T hitMe_T hs a
      · exact Nat.le_refl _
    have h₂ : ∀ a : Abs, a.T ≤ (if g.myMinions = true then hs.foldl Abs.hitMine a else a).T := fun a => by
      split
      · exact fold_T hitMine_T hs a
      · exact Nat.le_refl _
    have h₃ : ∀ a : Abs, a.T ≤ (if g.enemyHero = true then hs.foldl (Abs.hitT b .foeH) a else a).T := fun a => by
      split
      · exact fold_T (hitT_T b .foeH) hs a
      · exact Nat.le_refl _
    have h₄ : ∀ a : Abs, a.T ≤ (if g.enemyMinions = true then hs.foldl Abs.hitFoes a else a).T := fun a => by
      split
      · exact fold_T hitFoes_T hs a
      · exact Nat.le_refl _
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (h₁ a) (h₂ _)) (h₃ _)) (h₄ _)
  | draw n => exact Nat.le_refl _
  | gainArmor n => exact Nat.le_refl _
  | summon n t opp =>
    simp only [Abs.eff]
    split
    · split
      · simp [Abs.bad]
      · split <;> exact Nat.le_refl _
    · split
      · simp only [Abs.bodies]; omega
      · simp [Abs.bad]
  | gainMana n => exact Nat.le_refl _
  | both x y ih₁ ih₂ => exact Nat.le_trans (ih₁ a) (ih₂ _)

theorem Mid.mana {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (n : Nat) :
    Mid K p g rb hot { s with me := { s.me with bonus := s.me.bonus + n } } { a with mana := a.mana + n } := by
  refine h.side (s' := { s with me := { s.me with bonus := s.me.bonus + n } }) (T := a.T) (k := a.k) (hurt := a.hurt)
    (bite := a.bite) (mana := a.mana + n) (x := 0) rfl (fun _ => Nat.le_refl _) id id h.sta.both ?_ rfl (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)
  have := h.env.mana
  exact { h.env with mana := by unfold Player.avail at this ⊢; dsimp only; omega }

/-- 结算一个效果：真实局面走 `Effect.apply`，概括走 `Abs.eff` -/
theorem Run.eff {K : Kit} {p : Phase} {k b : Nat} (hk : k ≤ b) {t : Option Target} {τ : Abs.Tgt} (ht : Is t τ) (e : Effect)
    {s : State} {a : Abs} (h : Run K p s a) (hT : (Abs.eff b τ e a).T < 1000) :
    Run K p ((e.boost k).apply t s) (Abs.eff b τ e a) := by
  induction e generalizing s a with
  | target sc hs =>
    have := h.hits hk hs ht
    cases t <;> exact this
  | all g hs =>
    show Run K p (s.hitGroup g (hs.map (Hit.boost k))) _
    rw [hitGroup_eq]
    obtain ⟨b₁, b₂, b₃, b₄⟩ := g
    have s₁ : Run K p (doMyHero b₁ (hs.map (Hit.boost k)) s) (if b₁ = true then hs.foldl Abs.hitMe a else a) := by
      cases b₁
      · exact h
      · exact h.myHeroAll k hs
    revert s₁
    simp only [Abs.eff] at hT ⊢
    generalize (if b₁ = true then hs.foldl Abs.hitMe a else a) = a₁ at hT ⊢
    generalize doMyHero b₁ (hs.map (Hit.boost k)) s = s₁
    intro h₁
    have s₂ : Run K p (doMine b₂ (hs.map (Hit.boost k)) s₁) (if b₂ = true then hs.foldl Abs.hitMine a₁ else a₁) := by
      cases b₂
      · exact h₁
      · exact h₁.mineEach k hs
    revert s₂
    generalize (if b₂ = true then hs.foldl Abs.hitMine a₁ else a₁) = a₂ at hT ⊢
    generalize doMine b₂ (hs.map (Hit.boost k)) s₁ = s₂
    intro h₂
    have s₃ : Run K p (doOppHero b₃ (hs.map (Hit.boost k)) s₂) (if b₃ = true then hs.foldl (Abs.hitT b .foeH) a₂ else a₂) := by
      cases b₃
      · exact h₂
      · exact h₂.oppHeroAll hk hs
    cases b₄
    · exact s₃
    · exact s₃.foesEach k hs hT
  | draw n =>
    obtain ⟨hot, h⟩ := h
    exact ⟨hot, h.raiseHurt.draw (by simp) (n := n) (k := a.k + n) (fun _ => Nat.le_refl _) (by dsimp only; omega)⟩
  | gainArmor n =>
    obtain ⟨hot, h⟩ := h
    exact ⟨hot, h.armor⟩
  | summon n tk opp =>
    obtain ⟨hot, h⟩ := h
    refine ⟨hot, ?_⟩
    cases opp with
    | true =>
      simp only [Abs.eff, ite_true] at hT ⊢
      cases hl : tk.lifesteal
      · simp only [hl, Bool.false_eq_true, ite_false] at hT ⊢
        by_cases h0 : tk.atk = 0
        · rw [ite_eq_left h0]
          exact h.oppToken hl (fun _ => h0) n
        · rw [ite_eq_right h0]
          exact h.raiseBite.oppToken hl (fun h1 => absurd h1 (by simp)) n
      · simp [hl, Abs.bad] at hT; omega
    | false =>
      simp only [Abs.eff, Bool.false_eq_true, ite_false] at hT ⊢
      cases hp : plainTok tk
      · simp [hp, Abs.bad] at hT; omega
      · simp only [hp, ite_true] at hT ⊢
        exact (h.lend n tk.atk hT fun _ => rfl).tokens hp n fun r => Nat.le_refl _
  | gainMana n =>
    obtain ⟨hot, h⟩ := h
    exact ⟨hot, h.mana n⟩
  | both x y ih₁ ih₂ =>
    exact ih₂ (ih₁ h (Nat.lt_of_le_of_lt (eff_T b τ y _) hT)) hT

end Hearthstone.EarlyKill

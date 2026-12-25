import Hearthstone.EarlyKill.Fire

/-! # 结算一个效果（第 20 条）

`Mid.fire`：结算一笔欠账（亡语、触发器的效果），概括不变。
`Run.eff`：打出一张牌的效果，概括走 `Abs.eff` 那一步。 -/

namespace Hearthstone.EarlyKill

/-! ## 场面变了，用欠账来抵 -/

theorem BChg.updAtSome {p : Phase} {f : Minion → Minion} {dw : Nat} {B : List Minion} {i : Nat}
    (h : ∀ m, B[i]? = some m → Pt p dw 0 0 0 m (f m)) : BChg p dw 0 0 0 0 B (updateAt f B i) := by
  induction B generalizing i with
  | nil => exact (BChg.refl p []).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  | cons x xs ih =>
    cases i with
    | zero => exact ((BChg.refl p xs).cons (h x rfl)).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
    | succ i =>
      exact ((ih (i := i) fun m hm => h m (by simpa using hm)).cons (Pt.refl p x)).weaken (by omega) (by omega) (by omega)
        (by omega) (by omega)

/-- 场面的变化用欠账来抵：`dW` 点攻击力用 `face` 抵，给所有随从加的 `x` 点攻击力用 `au` 抵 -/
theorem Mid.boardA {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {dW x : Nat} {B : List Minion} (c : BChg p dW 0 0 0 0 s.me.board B)
    (hg : ∀ r, g' r ≤ g r) (hau : g' .au + x ≤ g .au)
    (hw : dW + g' .face ≤ g .face + x * (val p s.me.board g .sn + val p s.me.board g .sf))
    (cold : hot = 0 → ∀ m ∈ B, m.damaged = 0 ∧ 0 < m.hp) : Mid K p g' rb hot (withBoard s B) a := by
  obtain ⟨sta, num, env⟩ := h
  have v : ∀ r, r ≠ .w → val p B g' r ≤ val p s.me.board g r := fun r hr => Nat.add_le_add (c.rt r hr) (hg r)
  refine ⟨?_, ?_, env.board (by rw [c.len]; exact env.len) a.T a.k a.X⟩
  · refine sta.mono (T := a.T) (k := a.k) (X := a.X) (fun r h₁ _ _ => v r h₁) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
    · obtain ⟨y, hy, h₁, -⟩ := c.each m hm
      exact Nat.le_trans h₁ (sta.un y hy)
    · obtain ⟨y, hy, -, h₁, -⟩ := c.each m hm
      exact Nat.le_trans h₁ (sta.uf y hy)
    · obtain ⟨y, hy, -, -, h₁⟩ := c.each m hm
      exact h₁ (sta.sane y hy)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      show dealt s + heroPot p s + phi (val p B g') (val p B g' .ph + wlife p s + (withBoard s B).characterHeals)
        + owedS p (freshes B) B + owedT p B + hot * (val p B g' .gD * val p B g' .px) ≤ a.T
      have hh : (withBoard s B).characterHeals ≤ s.characterHeals := by
        have := c.heal; simp only [State.characterHeals, State.minionHeals, withBoard]; omega
      have sl := Nat.add_le_add (v .sn (by simp)) (v .sf (by simp))
      have e₁ := Nat.mul_le_mul_left (val p B g' .au) sl
      have e₁' : (val p B g' .au + x) * (val p s.me.board g .sn + val p s.me.board g .sf)
          ≤ val p s.me.board g .au * (val p s.me.board g .sn + val p s.me.board g .sf) :=
        Nat.mul_le_mul_right _ (by have := c.rt .au (by simp); unfold val; omega)
      rw [Nat.add_mul] at e₁'
      have e₂ := Nat.mul_le_mul (v .hl (by simp))
        (Nat.add_le_add (Nat.add_le_add_right (v .ph (by simp)) (wlife p s)) hh)
      have e₃ := Nat.mul_le_mul (v .gS (by simp)) (v .pend (by simp))
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .gD (by simp)) (v .px (by simp)))
      have := c.owedT
      have := c.owedS (freshes s.me.board)
      have f₁ : val p B g' .face = tot p .face B + g' .face := rfl
      have f₂ : val p s.me.board g .face = tot p .face s.me.board + g .face := rfl
      have f₃ : val p B g' .w = tot p .w B + g' .w := rfl
      have f₄ : val p s.me.board g .w = tot p .w s.me.board + g .w := rfl
      have := c.rt .face (by simp)
      have := c.w
      have := hg .w
      rw [c.fresh]
      unfold phi at hN ⊢
      omega
    · have hN := num.k
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .dD (by simp)) (v .px (by simp)))
      have := c.owedK
      have := v .kap (by simp)
      show s.me.hand.length + val p B g' .kap + owedK p B + hot * (val p B g' .dD * val p B g' .px) ≤ a.k
      omega
    · exact Nat.le_trans (Nat.add_le_add_right (v .ph (by simp)) _) num.ph
    · rcases num.n with h | h
      · exact .inl h
      · refine .inr ?_
        have := v .pend (by simp)
        have := c.len
        show B.length + val p B g' .pend ≤ a.n
        omega
    · have := num.X
      have := c.miss
      show min 7 (misses B + rb) ≤ a.X
      omega
    · rcases num.hotX with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        have := v .px (by simp)
        show val p B g' .px = 0
        omega
      · exact .inr (.inr h)
    · exact fun h0 => ⟨(num.cold h0).1, cold h0⟩

/-- 亡语对所有友方随从造成伤害：用 `px` 抵 -/
theorem Mid.pxDamage {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hot0 : 0 < hot) (hg : ∀ r, g' r ≤ g r) (hpx : g' .px + 1 ≤ g .px)
    (hrb : rb ≤ g' .pend) (n : Nat) :
    Mid K p g' rb hot (withBoard s (s.me.board.map (Hit.onMinion (.damage n)))) a := by
  have c := BChg.hitAll (p := p) h.saneB (.damage n)
  simp only [all1] at c
  revert c
  generalize s.me.board.map (Hit.onMinion (.damage n)) = B
  intro c
  have hl := h.lenN
  obtain ⟨sta, num, env⟩ := h
  have v : ∀ r, r ≠ .w → val p B g' r ≤ val p s.me.board g r := fun r hr => Nat.add_le_add (c.rt r hr) (hg r)
  have vw : val p B g' .w ≤ val p s.me.board g .w := Nat.add_le_add c.w (hg .w)
  have vx : val p B g' .px + 1 ≤ val p s.me.board g .px := by
    have := c.rt .px (by simp); unfold val; omega
  have prod : ∀ r, r ≠ .w → hot * (val p B g' r * val p B g' .px) + tot p r s.me.board
      ≤ hot * (val p s.me.board g r * val p s.me.board g .px) := by
    intro r hr
    have e₁ := Nat.mul_le_mul_left hot (Nat.mul_le_mul_left (val p s.me.board g r) vx)
    rw [Nat.mul_succ, Nat.mul_add] at e₁
    have e₂ := Nat.mul_le_mul_left hot (Nat.mul_le_mul_right (val p B g' .px) (v r hr))
    have e₃ : val p s.me.board g r ≤ hot * val p s.me.board g r := Nat.le_mul_of_pos_left _ hot0
    have e₄ : tot p r s.me.board ≤ val p s.me.board g r := Nat.le_add_right _ _
    omega
  refine ⟨?_, ?_, env.board (by rw [c.len]; exact env.len) a.T a.k a.X⟩
  · refine sta.mono (T := a.T) (k := a.k) (X := a.X) (fun r h₁ _ _ => v r h₁) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
    · obtain ⟨y, hy, h₁, -⟩ := c.each m hm
      exact Nat.le_trans h₁ (sta.un y hy)
    · obtain ⟨y, hy, -, h₁, -⟩ := c.each m hm
      exact Nat.le_trans h₁ (sta.uf y hy)
    · obtain ⟨y, hy, -, -, h₁⟩ := c.each m hm
      exact h₁ (sta.sane y hy)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      show dealt s + heroPot p s + phi (val p B g') (val p B g' .ph + wlife p s + (withBoard s B).characterHeals)
        + owedS p (freshes B) B + owedT p B + hot * (val p B g' .gD * val p B g' .px) ≤ a.T
      have hh : (withBoard s B).characterHeals ≤ s.characterHeals := by
        have := c.heal; simp only [State.characterHeals, State.minionHeals, withBoard]; omega
      have hp := phi_mono (V := val p B g') (W := val p s.me.board g)
        (ph := val p B g' .ph + wlife p s + (withBoard s B).characterHeals)
        (ph' := val p s.me.board g .ph + wlife p s + s.characterHeals)
        (fun r => if h : r = .w then h ▸ vw else v r h) (by have := v .ph (by simp); omega)
      have := prod .gD (by simp)
      have := c.owedT
      have := c.owedS (freshes s.me.board)
      rw [c.fresh]
      omega
    · have hN := num.k
      have := prod .dD (by simp)
      have := c.owedK
      have := v .kap (by simp)
      show s.me.hand.length + val p B g' .kap + owedK p B + hot * (val p B g' .dD * val p B g' .px) ≤ a.k
      omega
    · exact Nat.le_trans (Nat.add_le_add_right (v .ph (by simp)) _) num.ph
    · rcases num.n with h | h
      · exact .inl h
      · refine .inr ?_
        have := v .pend (by simp)
        have := c.len
        show B.length + val p B g' .pend ≤ a.n
        omega
    · have hm := misses_le B
      have := c.len
      have hr : rb ≤ val p s.me.board g .pend := by have := hg .pend; unfold val; omega
      show min 7 (misses B + rb) ≤ a.X
      rcases num.hotX with h | h | h
      · omega
      · omega
      · rcases num.n with h' | h' <;> omega
    · rcases num.hotX with h | h | h
      · exact .inl h
      · omega
      · exact .inr (.inr h)
    · intro h0; omega

/-! ## 结算一笔欠账 -/

/-- 欠账里减掉一笔 -/
def Cred.sub (g : Cred) (r₀ : Rate) (n : Nat) : Cred := fun r => if r = r₀ then g r - n else g r

theorem Cred.sub_le (g : Cred) (r₀ : Rate) (n : Nat) (r : Rate) : g.sub r₀ n r ≤ g r := by
  unfold Cred.sub; split <;> omega

theorem Cred.sub_self (g : Cred) (r₀ : Rate) (n : Nat) : g.sub r₀ n r₀ = g r₀ - n := by
  unfold Cred.sub; rw [ite_eq_left rfl]

/-- 对一组角色做事，拆成四步 -/
def doMyHero (b : Bool) (hits : List Hit) (s : State) : State := if b then { s with me := Hit.onPlayerAll hits s.me } else s
def doMine (b : Bool) (hits : List Hit) (s : State) : State :=
  if b then withBoard s (s.me.board.map (Hit.onMinionAll hits)) else s
def doOppHero (b : Bool) (hits : List Hit) (s : State) : State := if b then { s with opp := Hit.onPlayerAll hits s.opp } else s
def doFoes (b : Bool) (hits : List Hit) (s : State) : State :=
  if b then { s with opp := { s.opp with board := s.opp.board.map (Hit.onMinionAll hits) } } else s

theorem hitGroup_eq (s : State) (g : Group) (hits : List Hit) :
    s.hitGroup g hits = doFoes g.enemyMinions hits (doOppHero g.enemyHero hits (doMine g.myMinions hits (doMyHero g.myHero hits s))) := by
  obtain ⟨a, b, c, d⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Mid.mildAll {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (x : Hit) (hx : x = .silence ∨ x = .freeze ∨ x = .immune) :
    Mid K p g rb hot (withBoard s (s.me.board.map x.onMinion)) a := by
  have c := BChg.hitAll (p := p) h.saneB x
  refine h.boardA (dW := 0) (x := 0) (B := s.me.board.map x.onMinion) ?_ (fun _ => Nat.le_refl _) (Nat.le_refl _) (by omega) ?_
  · rcases hx with rfl | rfl | rfl <;> simp only [all1, Nat.zero_mul] at c <;> exact c
  · intro h0 m hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    refine Hit.onMinion_cold (h.saneB y hy) ((h.num.cold h0).2 y hy) ?_ ?_ <;>
      rcases hx with rfl | rfl | rfl <;> simp

theorem Mid.auBuff {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (x y : Nat) (hau : x ≤ g .au) :
    Mid K p (g.sub .au x) rb hot (withBoard s (s.me.board.map (Hit.onMinion (.buff x y)))) a := by
  have c := BChg.hitAll (p := p) h.saneB (.buff x y)
  simp only [all1, Nat.zero_mul] at c
  refine h.boardA (x := x) c (g.sub_le .au x) (by rw [g.sub_self]; omega) ?_ ?_
  · have e : g.sub .au x .face = g .face := by simp [Cred.sub]
    rw [e, Nat.add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))) _
  · intro h0 m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact Hit.onMinion_cold (h.saneB z hz) ((h.num.cold h0).2 z hz) (by simp) (by simp)

theorem Mid.myFreeze {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {frozen immune : Bool} :
    Mid K p g rb hot { s with me := { s.me with hero := { s.me.hero with frozen, immune } } } a :=
  h.side0 (s' := { s with me := { s.me with hero := { s.me.hero with frozen, immune } } }) rfl (fun _ => Nat.le_refl _)
    { h.env with } rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem Mid.oppFreeze {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {frozen immune : Bool} {tempAtk : Nat} :
    Mid K p g rb hot { s with opp := { s.opp with hero := { s.opp.hero with frozen, immune, tempAtk } } } a :=
  h.side0 (s' := { s with opp := { s.opp with hero := { s.opp.hero with frozen, immune, tempAtk } } }) rfl (fun _ => Nat.le_refl _)
    { h.env with } rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem Mid.armor {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {armor : Nat} :
    Mid K p g rb hot { s with me := { s.me with hero := { s.me.hero with armor } } } a :=
  h.side0 (s' := { s with me := { s.me with hero := { s.me.hero with armor } } }) rfl (fun _ => Nat.le_refl _)
    { h.env with } rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem Mid.oppToken {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {t : Token} (h₁ : t.lifesteal = false) (h₂ : a.bite = 0 → t.atk = 0) (n : Nat) :
    Mid K p g rb hot { s with opp := s.opp.summonTokens t n } a := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    refine ih (s := { s with opp := s.opp.summonToken t }) ?_
    unfold Player.summonToken
    split
    · refine h.oppBoard (B := s.opp.board ++ [Minion.ofToken t]) (x := 0) (T := a.T) (fun m hm => ?_) ?_ (Nat.le_refl _)
      · rcases List.mem_append.mp hm with hm | hm
        · exact h.env.oBoard m hm
        · rw [List.mem_singleton.mp hm]
          exact ⟨⟨rfl, rfl, rfl, rfl, h₁⟩, fun h0 => ⟨h₂ h0, h₂ h0⟩⟩
      · simp [healCount, Minion.ofToken]
    · exact h

theorem Mid.hurtOf {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (h0 : 0 < g .hurt) : a.hurt ≠ 0 := fun h1 => by
  have := h.sta.hurt h1; unfold val at this; omega

theorem Mid.badOf {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) : g .bad = 0 := by
  have := h.sta.bad; unfold val at this; omega

/-- 结算一笔欠账：真实局面结算效果 `e`，欠账里减掉 `e` 的那一笔，概括不变 -/
theorem Mid.fire {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs} {e : Effect}
    (h : Mid K p g rb hot s a) (hg : ∀ r, g' r + drRate p e r ≤ g r) (hhot : drRate p e .px = 0 ∨ 0 < hot)
    (hrb : rb ≤ g' .pend) : Mid K p g' rb hot (e.apply none s) a := by
  have hbad : drRate p e .bad = 0 := by have := h.badOf; have := hg .bad; omega
  have hle : ∀ r, g' r ≤ g r := fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)
  cases e with
  | target sc hits => simp [drRate] at hbad
  | gainMana n => simp [drRate] at hbad
  | both x y => simp [drRate] at hbad
  | gainArmor n => exact (h.shrink hle).armor
  | draw n =>
    have h₁ := hg .kap; have h₂ := hg .hurt
    simp only [drRate] at h₁ h₂
    exact h.draw (k := a.k) (h.hurtOf (by omega)) hle (by omega)
  | summon n t opp =>
    cases opp with
    | true =>
      have hb := hg .bite
      simp only [drRate] at hbad hb
      refine (h.shrink hle).oppToken ?_ ?_ n
      · cases hl : t.lifesteal
        · rfl
        · simp [hl] at hbad
      · intro h0
        have := h.sta.bite h0
        unfold val at this
        by_cases ht : t.atk = 0
        · exact ht
        · rw [ite_eq_right ht] at hb; omega
    | false =>
      simp only [drRate] at hbad
      have ht : plainTok t = true := by
        cases ht : plainTok t
        · simp [ht] at hbad
        · rfl
      refine h.tokens ht n fun r => ?_
      have := hg r
      cases r <;> simp only [drRate, summonRate, Nat.mul_one, Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc] at this ⊢ <;> omega
  | all grp hits =>
    match hits with
    | [] => simp [drRate] at hbad
    | _ :: _ :: _ => simp [drRate] at hbad
    | [x] =>
      show Mid K p g' rb hot (s.hitGroup grp [x]) a
      rw [hitGroup_eq]
      obtain ⟨b₁, b₂, b₃, b₄⟩ := grp
      cases x with
      | damage n =>
        have g₁ := hg .face; have g₂ := hg .hurt; have g₃ := hg .px
        simp only [drRate, hitRate] at g₁ g₂ g₃ hhot
        have s₁ : Mid K p g rb hot (doMyHero b₁ [.damage n] s) a := by
          cases b₁
          · exact h
          · exact h.heroHurt (h.hurtOf (by simp at g₂; omega)) n
        have s₂ : Mid K p (g.sub .px (if b₂ then 1 else 0)) rb hot (doMine b₂ [.damage n] (doMyHero b₁ [.damage n] s)) a := by
          cases b₂
          · exact s₁.shrink (g.sub_le _ _)
          · refine s₁.pxDamage (by simpa using hhot) (g.sub_le _ _) ?_ ?_ n
            · rw [g.sub_self]; simp at g₃ ⊢; omega
            · have := hle .pend; simp [Cred.sub]; omega
        have s₃ : Mid K p g' rb hot (doOppHero b₃ [.damage n] (doMine b₂ [.damage n] (doMyHero b₁ [.damage n] s))) a := by
          cases b₃
          · refine s₂.shrink fun r => ?_
            have := hg r
            by_cases hr : r = .px
            · subst hr; rw [g.sub_self]; simp only [drRate, hitRate] at this; omega
            · simp only [Cred.sub, ite_eq_right hr]; omega
          · refine s₂.damageOpp (T := a.T) (fun r => ?_) ?_
            · have := hg r
              by_cases hr : r = .px
              · subst hr; rw [g.sub_self]; simp only [drRate, hitRate] at this; omega
              · simp only [Cred.sub, ite_eq_right hr]; omega
            · simp [Cred.sub] at g₁ ⊢; omega
        cases b₄
        · exact s₃
        · exact s₃.foeAll (.damage n) rfl rfl
      | heal n =>
        have g₁ := hg .ph
        simp only [drRate, hitRate] at g₁ hbad
        have hb₂ : b₂ = false := by cases b₂ <;> simp at hbad ⊢
        have hb₄ : b₄ = false := by cases b₂ <;> cases b₄ <;> simp at hbad ⊢
        subst hb₂ hb₄
        have s₁ : Mid K p (g.sub .ph (if b₁ then 1 else 0)) rb hot (doMyHero b₁ [.heal n] s) a := by
          cases b₁
          · exact h.shrink (g.sub_le _ _)
          · obtain ⟨_, _, e, h₁, -⟩ := Hero.heal_kept s.me.hero n
            refine h.healMe (T := a.T) (x := 0) (g.sub_le _ _) n ?_ (Nat.le_refl _)
            rw [g.sub_self, e]; simp at g₁ ⊢; omega
        have s₃ : Mid K p g' rb hot (doOppHero b₃ [.heal n] (doMyHero b₁ [.heal n] s)) a := by
          have k : ∀ r, g' r ≤ g.sub .ph (if b₁ then 1 else 0) r := fun r => by
            by_cases hr : r = .ph
            · subst hr; rw [g.sub_self]; omega
            · simp only [Cred.sub, ite_eq_right hr]; exact hle r
          cases b₃
          · exact s₁.shrink k
          · refine s₁.healOpp (T := a.T) (x := 0) k n ?_ (Nat.le_refl _)
            rw [g.sub_self]; simp at g₁ ⊢; omega
        exact s₃
      | buff x y =>
        have g₁ := hg .au
        simp only [drRate, hitRate] at g₁ hbad
        have hb₄ : b₄ = false := by cases b₄ <;> simp at hbad ⊢
        subst hb₄
        have s₁ : Mid K p g rb hot (doMyHero b₁ [.buff x y] s) a := by cases b₁ <;> exact h
        have s₂ : Mid K p g' rb hot (doMine b₂ [.buff x y] (doMyHero b₁ [.buff x y] s)) a := by
          cases b₂
          · exact s₁.shrink hle
          · refine (s₁.auBuff x y (by simp at g₁; omega)).shrink fun r => ?_
            by_cases hr : r = .au
            · subst hr; rw [g.sub_self]; simp at g₁; omega
            · simp only [Cred.sub, ite_eq_right hr]; exact hle r
        cases b₃ <;> exact s₂
      | silence =>
        have h := h.shrink hle
        have s₂ : Mid K p g' rb hot (doMine b₂ [.silence] (doMyHero b₁ [.silence] s)) a := by
          cases b₂
          · cases b₁ <;> exact h
          · cases b₁ <;> exact h.mildAll .silence (.inl rfl)
        cases b₄
        · cases b₃ <;> exact s₂
        · cases b₃ <;> exact s₂.foeAll .silence rfl rfl
      | freeze =>
        have h := h.shrink hle
        have s₁ : Mid K p g' rb hot (doMyHero b₁ [.freeze] s) a := by
          cases b₁
          · exact h
          · exact h.myFreeze (frozen := true) (immune := s.me.hero.immune)
        have s₂ : Mid K p g' rb hot (doMine b₂ [.freeze] (doMyHero b₁ [.freeze] s)) a := by
          cases b₂
          · exact s₁
          · exact s₁.mildAll .freeze (.inr (.inl rfl))
        have s₃ : Mid K p g' rb hot (doOppHero b₃ [.freeze] (doMine b₂ [.freeze] (doMyHero b₁ [.freeze] s))) a := by
          cases b₃
          · exact s₂
          · exact s₂.oppFreeze (frozen := true)
              (immune := (doMine b₂ [.freeze] (doMyHero b₁ [.freeze] s)).opp.hero.immune)
              (tempAtk := (doMine b₂ [.freeze] (doMyHero b₁ [.freeze] s)).opp.hero.tempAtk)
        cases b₄
        · exact s₃
        · exact s₃.foeAll .freeze rfl rfl
      | tempAtk n => simp [drRate, hitRate] at hbad
      | immune => simp [drRate, hitRate] at hbad
      | destroy => simp [drRate, hitRate] at hbad

end Hearthstone.EarlyKill

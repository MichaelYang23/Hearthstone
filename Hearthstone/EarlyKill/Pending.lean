import Hearthstone.EarlyKill.Count

/-! # 结算受伤、治疗、召唤触发器（第 20 条）

`Run.firePending`：结算完之后，概括不变，而且没有还没结算的次数了（`Calm`）。 -/

namespace Hearthstone.EarlyKill

theorem due_zero {C : Minion → Cred} {L : List Minion} {r : Rate} (h : ∀ m ∈ L, C m r = 0) : due C L r = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [due_cons, h x (by simp), ih fun m hm => h m (by simp [hm])]

theorem due_le {C : Minion → Cred} {L : List Minion} {r : Rate} {f : Minion → Nat} (h : ∀ m ∈ L, C m r ≤ f m) :
    due C L r ≤ (L.map f).sum := sum_le_sum h

theorem trig_le (p : Phase) (r : Rate) {m : Minion} {t : Trigger} (h : m.trigger = some t) :
    trigRate p (nowS p m) (futS p m) (rushS p m) t.event t.reaction r ≤ rate p r m := by
  simp only [rate, h]; omega

theorem bad_zero {p : Phase} {L : List Minion} (h : tot p .bad L = 0) {m : Minion} (hm : m ∈ L) : rate p .bad m = 0 := by
  have := rate_le_tot (p := p) (r := .bad) hm; omega

theorem trig_bad {p : Phase} {L : List Minion} (h : tot p .bad L = 0) {m : Minion} (hm : m ∈ L) {t : Trigger}
    (ht : m.trigger = some t) : trigRate p (nowS p m) (futS p m) (rushS p m) t.event t.reaction .bad = 0 := by
  have := bad_zero h hm; have := trig_le p .bad ht; omega

/-! ## 哪些触发器 -/

/-- 没有考虑到的事件上，只允许没有用的触发器 -/
def Idle (nw ft : Nat) : Reaction → Prop
  | .gainArmor _ => True
  | .gain x _ => x * (nw + ft) = 0
  | _ => False

theorem idle_cost {p : Phase} {m : Minion} {ρ : Reaction} (h : Idle (nowS p m) (futS p m) ρ) (r : Rate) : cost p m ρ r = 0 := by
  cases ρ with
  | gainArmor n => rfl
  | gain x y => cases r <;> simp only [cost]; exact h
  | _ => exact h.elim

theorem idle_mild {nw ft : Nat} {ρ : Reaction} (h : Idle nw ft ρ) (tok : Bool) : Mild tok ρ := by
  cases ρ with
  | gainArmor n => exact .armor n
  | gain x y => exact .gain x y
  | _ => exact h.elim

theorem gain_zero {nw ft rs x : Nat} (h : (if (nw + rs + ft) * x = 0 then 0 else 1) = 0) : x * (nw + ft) = 0 := by
  by_cases h0 : (nw + rs + ft) * x = 0
  · rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · rw [show nw + ft = 0 by omega, Nat.mul_zero]
    · rw [h1, Nat.zero_mul]
  · rw [ite_eq_right h0] at h; omega

theorem idle_other {p : Phase} {nw ft rs : Nat} {ev : Event} {ρ : Reaction}
    (hev : ev = .friendlyDamaged ∨ ev = .anyDamaged ∨ ev = .minionHealed ∨ ev = .friendlyDies ∨ ev = .anyDies)
    (h : trigRate p nw ft rs ev ρ .bad = 0) : Idle nw ft ρ := by
  rcases hev with rfl | rfl | rfl | rfl | rfl <;> cases ρ <;>
    first
    | trivial
    | exact gain_zero h
    | (simp [trigRate] at h)

/-- 「每当这个随从受到伤害」 -/
theorem self_damaged {p : Phase} {m : Minion} {ρ : Reaction}
    (h : trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged ρ .bad = 0) :
    Mild true ρ ∧ ∀ r, cost p m ρ r ≤ match r with
      | .face => trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged ρ .gD
      | .kap => trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged ρ .dD
      | .hurt => trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged ρ .hurt
      | .pend => if 20 ≤ trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged ρ .pend then cost p m ρ .pend else 0
      | _ => 0 := by
  cases ρ with
  | gain x y =>
    refine ⟨.gain x y, fun r => ?_⟩
    cases r <;> simp only [cost, trigRate, Nat.zero_le]
    rw [Nat.mul_comm]; exact Nat.le_refl _
  | gainTemp x => simp [trigRate] at h
  | draw n => exact ⟨.draw n rfl, fun r => by cases r <;> simp [cost, drRate, trigRate]⟩
  | gainArmor n => exact ⟨.armor n, fun r => by cases r <;> simp [cost]⟩
  | hero mine hits => simp [trigRate] at h
  | area g hits => simp [trigRate] at h
  | summon c t =>
    refine ⟨.summon c t rfl, fun r => ?_⟩
    simp only [trigRate] at h
    by_cases hc : (plainTok t && !p.fut) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have o : one p = 0 := by simp [one, hc.2]
      cases r <;> simp [cost, drRate, trigRate, o, hc.1]
    · rw [ite_eq_right hc] at h; omega

/-- 「每当一个角色受到治疗」 -/
theorem char_healed {p : Phase} {m : Minion} {ρ : Reaction}
    (h : trigRate p (nowS p m) (futS p m) (rushS p m) .characterHealed ρ .bad = 0) :
    Mild false ρ ∧ ∀ r, cost p m ρ r ≤ match r with
      | .face => trigRate p (nowS p m) (futS p m) (rushS p m) .characterHealed ρ .hl
      | _ => 0 := by
  cases ρ with
  | gain x y =>
    refine ⟨.gain x y, fun r => ?_⟩
    cases r <;> simp only [cost, trigRate, Nat.zero_le]
    rw [Nat.mul_comm]; exact Nat.le_refl _
  | gainArmor n => exact ⟨.armor n, fun r => by cases r <;> simp [cost]⟩
  | _ => simp [trigRate] at h

/-- 「每当你召唤一个随从」 -/
theorem on_summoned {p : Phase} {m : Minion} {ρ : Reaction}
    (h : trigRate p (nowS p m) (futS p m) (rushS p m) .summoned ρ .bad = 0) :
    Mild false ρ ∧ ∀ r, cost p m ρ r ≤ match r with
      | .face => trigRate p (nowS p m) (futS p m) (rushS p m) .summoned ρ .gS
      | .hurt => trigRate p (nowS p m) (futS p m) (rushS p m) .summoned ρ .hurt
      | _ => 0 := by
  cases ρ with
  | gain x y =>
    refine ⟨.gain x y, fun r => ?_⟩
    cases r <;> simp only [cost, trigRate, Nat.zero_le]
    rw [Nat.mul_comm]; exact Nat.le_refl _
  | gainArmor n => exact ⟨.armor n, fun r => by cases r <;> simp [cost]⟩
  | hero mine hits =>
    cases mine
    · simp [trigRate] at h
    · match hits with
      | [] => simp [trigRate] at h
      | _ :: _ :: _ => simp [trigRate] at h
      | [x] =>
        cases x with
        | damage n => exact ⟨.hero n, fun r => by cases r <;> simp [cost, drRate, hitRate, trigRate, Group.myHeroOnly]⟩
        | _ => simp [trigRate] at h
  | _ => simp [trigRate] at h

/-! ## 还没结算的次数 -/

def marks (m : Minion) : Nat × Nat × Bool := (m.damaged, m.healed, m.fresh)

/-- 没有还没结算的受伤、治疗、召唤 -/
structure Calm (s : State) : Prop where
  dmg : dmgCount s.me.board = 0
  heal : s.characterHeals = 0
  fresh : freshes s.me.board = 0
  oDmg : dmgCount s.opp.board = 0
  oFresh : freshCount s.opp.board = 0

/-- 两个局面还没结算的次数一样 -/
structure Same3 (s s' : State) : Prop where
  marks : s'.me.board.map marks = s.me.board.map marks
  hero : s'.me.hero.healed = s.me.hero.healed
  opp : s'.opp = s.opp

theorem Same3.refl (s : State) : Same3 s s := ⟨rfl, rfl, rfl⟩
theorem Same3.trans {s₁ s₂ s₃ : State} (h₁ : Same3 s₁ s₂) (h₂ : Same3 s₂ s₃) : Same3 s₁ s₃ :=
  ⟨h₂.marks.trans h₁.marks, h₂.hero.trans h₁.hero, h₂.opp.trans h₁.opp⟩

theorem Same3.sum {s s' : State} (h : Same3 s s') (f : Nat × Nat × Bool → Nat) :
    (s'.me.board.map fun m => f (EarlyKill.marks m)).sum = (s.me.board.map fun m => f (EarlyKill.marks m)).sum := by
  have := congrArg (fun l => (l.map f).sum) h.marks
  simpa [List.map_map, Function.comp_def] using this

theorem Same3.dmg {s s' : State} (h : Same3 s s') : dmgCount s'.me.board = dmgCount s.me.board := h.sum fun x => x.1
theorem Same3.healB {s s' : State} (h : Same3 s s') : healCount s'.me.board = healCount s.me.board := h.sum fun x => x.2.1
theorem Same3.fresh {s s' : State} (h : Same3 s s') : freshes s'.me.board = freshes s.me.board :=
  h.sum fun x => if x.2.2 then 1 else 0
theorem Same3.heals {s s' : State} (h : Same3 s s') : s'.characterHeals = s.characterHeals := by
  unfold State.characterHeals State.minionHeals
  rw [h.healB, h.hero, h.opp]

theorem react_same3 (s : State) (i : Nat) {ρ : Reaction} (hρ : Mild false ρ) : Same3 s (s.react .friendly i ρ) := by
  cases hρ with
  | gain x y =>
    refine ⟨?_, rfl, rfl⟩
    show (updateAt (fun m => m.buff x y) s.me.board i).map marks = _
    generalize s.me.board = l
    induction l generalizing i with
    | nil => rfl
    | cons m ms ih =>
      cases i with
      | zero => rfl
      | succ i => simp only [updateAt, List.map_cons]; rw [ih]
  | armor n => exact ⟨rfl, rfl, rfl⟩
  | draw n h => cases h
  | summon c t h => cases h
  | hero n =>
    obtain ⟨_, _, _, _, e⟩ := damageHero_kept s.me n
    show Same3 s ⟨s.me.damageHero n, s.opp⟩
    rw [e]
    exact ⟨rfl, rfl, rfl⟩

theorem fold_same3 (s₀ : State) (count : Minion → Event → Nat) (quiet : Bool) (hm : AllMild false quiet count s₀.me.board)
    (l : List Nat) (s : State) : Same3 s (l.foldl (s₀.fireCountAt .friendly count quiet) s) := by
  induction l generalizing s with
  | nil => exact Same3.refl s
  | cons i l ih =>
    refine Same3.trans ?_ (ih _)
    unfold State.fireCountAt
    show Same3 s (match s₀.me.board[i]? with | some m => _ | none => _)
    cases hi : s₀.me.board[i]? with
    | none => exact Same3.refl s
    | some m =>
      dsimp only
      cases ht : m.trigger with
      | none => exact Same3.refl s
      | some tr =>
        dsimp only
        split
        · rename_i h
          by_cases h0 : count m tr.event = 0
          · rw [h0]; exact Same3.refl s
          · have hM := hm m (List.mem_of_getElem? hi) tr ht h h0
            generalize count m tr.event = k
            clear h0 h
            induction k generalizing s with
            | zero => exact Same3.refl s
            | succ k ih' => exact (react_same3 s i hM).trans (ih' _)
        · exact Same3.refl s

/-! ## 受伤 -/

theorem inert_trig {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    ∀ m ∈ s.opp.board, m.trigger = none := fun m hm => (h.env.oBoard m hm).1.1

theorem Mid.bad0 {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    tot p .bad s.me.board = 0 := by have := h.sta.bad; unfold val at this; omega

theorem sum_map_zero {L : List Minion} {f : Minion → Nat} (h : ∀ m ∈ L, f m = 0) : (L.map f).sum = 0 := by
  have := sum_le_sum (B := L) (f := f) (g := fun _ => 0) fun m hm => Nat.le_of_eq (h m hm)
  rw [sum_const] at this; omega

theorem Mid.fireDamage {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    Mid K p zero 0 hot s.fireDamage a ∧ dmgCount s.fireDamage.me.board = 0 ∧ dmgCount s.fireDamage.opp.board = 0 := by
  unfold State.fireDamage
  by_cases h0 : dmgCount s.me.board + dmgCount s.opp.board = 0
  · rw [ite_eq_left h0]; exact ⟨h, by omega, by omega⟩
  rw [ite_eq_right h0]
  have hb := h.bad0
  have cls : ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → s.damageCount .friendly m tr.event ≠ 0 →
      (tr.event = .selfDamaged ∨ Idle (nowS p m) (futS p m) tr.reaction) := by
    intro m hm tr ht hc
    have hbad := trig_bad hb hm ht
    cases he : tr.event <;> rw [he] at hc hbad <;>
      first
      | exact .inl rfl
      | exact absurd rfl hc
      | exact .inr (idle_other (by simp) hbad)
  have hm : AllMild true false (s.damageCount .friendly) s.me.board := by
    intro m hm tr ht _ hc
    rcases cls m hm tr ht hc with he | hi
    · have hbad := trig_bad hb hm ht
      rw [he] at hbad; exact (self_damaged hbad).1
    · exact idle_mild hi true
  -- 每个随从的欠账
  have bd : ∀ m ∈ s.me.board, ∀ r, costN p (s.damageCount .friendly) false m r ≤ match r with
      | .face => m.damaged * rate p .gD m
      | .kap => m.damaged * rate p .dD m
      | .hurt => costN p (s.damageCount .friendly) false m .hurt * rate p .hurt m
      | .pend => if 20 ≤ rate p .pend m then costN p (s.damageCount .friendly) false m .pend else 0
      | _ => 0 := by
    intro m hm' r
    unfold costN
    cases ht : m.trigger with
    | none => cases r <;> simp
    | some tr =>
      dsimp only
      split
      · rename_i hc
        by_cases hz : s.damageCount .friendly m tr.event = 0
        · rw [hz]; cases r <;> simp
        · rcases cls m hm' tr ht hz with he | hi
          · have hbad := trig_bad hb hm' ht
            have hle := fun r => trig_le p r ht
            rw [he] at hbad hle ⊢
            have hc := (self_damaged hbad).2 r
            show m.damaged * cost p m tr.reaction r ≤ _
            cases r <;> dsimp only at hc ⊢
            case face => exact Nat.mul_le_mul_left _ (Nat.le_trans hc (hle _))
            case kap => exact Nat.mul_le_mul_left _ (Nat.le_trans hc (hle _))
            case hurt =>
              rcases Nat.eq_zero_or_pos (cost p m tr.reaction .hurt) with h1 | h1
              · rw [h1]; simp
              · exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans hc (hle _)))
            case pend =>
              by_cases h1 : 20 ≤ trigRate p (nowS p m) (futS p m) (rushS p m) .selfDamaged tr.reaction .pend
              · rw [ite_eq_left (Nat.le_trans h1 (hle _))]; exact Nat.le_refl _
              · rw [ite_eq_right h1] at hc
                rw [show cost p m tr.reaction .pend = 0 by omega]; simp
            all_goals rw [show cost p m tr.reaction _ = 0 from Nat.le_zero.mp hc, Nat.mul_zero]; exact Nat.le_refl _
          · show s.damageCount .friendly m tr.event * cost p m tr.reaction r ≤ _
            rw [idle_cost hi r, Nat.mul_zero]; exact Nat.zero_le _
      · cases r <;> simp
  have hz : ∀ r, r ≠ .face → r ≠ .kap → r ≠ .pend → r ≠ .hurt →
      due (costN p (s.damageCount .friendly) false) s.me.board r = 0 := by
    intro r h₁ h₂ h₃ h₄
    refine due_zero fun m hm => ?_
    have := bd m hm r
    cases r <;> first | exact Nat.le_zero.mp this | exact absurd rfl ‹_›
  have e₁ : (s.me.board.map cD).map (fun m => m.damaged) = s.me.board.map fun _ => 0 := by
    rw [List.map_map]; rfl
  have key := h.recast (c := cD) (z := false) (G := due (costN p (s.damageCount .friendly) false) s.me.board) (T := a.T)
    (fun r m => rfl) (fun m => ⟨rfl, rfl, id, rfl, rfl, fun _ => rfl, id, id⟩) hz
    (fun h1 => due_zero fun m hm => by
      have h2 := h.sta.hurt h1
      have h3 := bd m hm .hurt
      have h4 := rate_le_tot (p := p) (r := .hurt) hm
      unfold val at h2
      dsimp only at h3
      rw [show rate p .hurt m = 0 by omega, Nat.mul_zero] at h3
      omega)
    (by
      by_cases h1 : due (costN p (s.damageCount .friendly) false) s.me.board .pend = 0
      · exact .inl h1
      · refine .inr ?_
        refine Classical.byContradiction fun h2 => h1 (due_zero fun m hm => ?_)
        have h3 := bd m hm .pend
        have h4 := rate_le_tot (p := p) (r := .pend) hm
        dsimp only at h3
        rw [ite_eq_right (by omega)] at h3
        omega)
    (by
      have f₁ : due (costN p (s.damageCount .friendly) false) s.me.board .face ≤ owedT p s.me.board :=
        due_le fun m hm => bd m hm .face
      have f₂ : owedT p (s.me.board.map cD) = 0 := by
        unfold owedT; rw [List.map_map]; exact sum_map_zero fun m _ => Nat.zero_mul _
      have f₃ : freshes (s.me.board.map cD) = freshes s.me.board := by unfold freshes; rw [List.map_map]; rfl
      have f₄ : ∀ f, owedS p f (s.me.board.map cD) = owedS p f s.me.board := fun f => by
        unfold owedS; rw [List.map_map]; rfl
      have f₅ : (wipe cD false s).characterHeals = s.characterHeals := by
        unfold State.characterHeals State.minionHeals healCount wipe wipeP
        simp only [List.map_map]; rfl
      rw [f₂, f₃, f₄, f₅]; omega)
    (by
      have f₁ : due (costN p (s.damageCount .friendly) false) s.me.board .kap ≤ owedK p s.me.board :=
        due_le fun m hm => bd m hm .kap
      have f₂ : owedK p (s.me.board.map cD) = 0 := by
        unfold owedK; rw [List.map_map]; exact sum_map_zero fun m _ => Nat.zero_mul _
      omega)
  have hw := fireCounted_wipe (tok := true) (c := cD) ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ false s s.damageCount false hm
    (inert_trig h)
  have kp : Keeps p s.me.board (wipe cD false s).me.board := Keeps.map (f := cD) (fun m => ⟨rfl, rfl, rfl⟩) s.me.board
  have fin := Mid.foldCount (g := zero) hm kp (Nat.zero_le _) (key.shrink fun r => by
    show zero r + _ ≤ _; rw [zero_apply]; omega)
  rw [← hw] at fin
  have z : ∀ l : List Minion, dmgCount (l.map cD) = 0 := fun l => by
    unfold dmgCount; rw [List.map_map]; exact sum_map_zero fun m _ => rfl
  exact ⟨fin, z (s.fireCounted s.damageCount false).me.board, z (s.fireCounted s.damageCount false).opp.board⟩

/-! ## 治疗 -/

theorem dmg0 {s : State} (h : dmgCount s.me.board = 0) : ∀ m ∈ s.me.board, m.damaged = 0 := by
  intro m hm
  unfold dmgCount at h
  generalize s.me.board = l at h hm
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih (by omega) hm

theorem fresh0 {l : List Minion} (h : freshes l = 0) : ∀ m ∈ l, fresh1 m = 0 := by
  intro m hm
  unfold freshes at h
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih (by omega) hm

theorem tot_mul (p : Phase) (r : Rate) (L : List Minion) (k : Nat) : (L.map fun m => k * rate p r m).sum = k * tot p r L :=
  sum_mul L (rate p r) k

theorem Mid.fireHeal {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a)
    (hd : dmgCount s.me.board = 0) (ho : dmgCount s.opp.board = 0) :
    Mid K p zero 0 hot s.fireHeal a ∧ dmgCount s.fireHeal.me.board = 0 ∧ s.fireHeal.characterHeals = 0
      ∧ dmgCount s.fireHeal.opp.board = 0 := by
  unfold State.fireHeal
  by_cases h0 : s.characterHeals = 0
  · rw [ite_eq_left h0]; exact ⟨h, hd, h0, ho⟩
  rw [ite_eq_right h0]
  have hb := h.bad0
  have cls : ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → s.healCountFor .friendly m tr.event ≠ 0 →
      (tr.event = .characterHealed ∨ Idle (nowS p m) (futS p m) tr.reaction) := by
    intro m hm tr ht hc
    have hbad := trig_bad hb hm ht
    cases he : tr.event <;> rw [he] at hc hbad <;>
      first
      | exact .inl rfl
      | exact absurd rfl hc
      | exact .inr (idle_other (by simp) hbad)
  have hm : AllMild false true (s.healCountFor .friendly) s.me.board := by
    intro m hm tr ht _ hc
    rcases cls m hm tr ht hc with he | hi
    · have hbad := trig_bad hb hm ht
      rw [he] at hbad; exact (char_healed hbad).1
    · exact idle_mild hi false
  have bd : ∀ m ∈ s.me.board, ∀ r, costN p (s.healCountFor .friendly) true m r ≤ match r with
      | .face => s.characterHeals * rate p .hl m
      | _ => 0 := by
    intro m hm' r
    unfold costN
    cases ht : m.trigger with
    | none => cases r <;> simp
    | some tr =>
      dsimp only
      split
      · by_cases hz : s.healCountFor .friendly m tr.event = 0
        · rw [hz]; cases r <;> simp
        · show s.healCountFor .friendly m tr.event * cost p m tr.reaction r ≤ _
          rcases cls m hm' tr ht hz with he | hi
          · have hbad := trig_bad hb hm' ht
            have hle := fun r => trig_le p r ht
            rw [he] at hbad hle ⊢
            have hc := (char_healed hbad).2 r
            show s.characterHeals * cost p m tr.reaction r ≤ _
            cases r <;> dsimp only at hc ⊢
            case face => exact Nat.mul_le_mul_left _ (Nat.le_trans hc (hle _))
            all_goals rw [show cost p m tr.reaction _ = 0 from Nat.le_zero.mp hc, Nat.mul_zero]; exact Nat.le_refl _
          · rw [idle_cost hi r, Nat.mul_zero]; exact Nat.zero_le _
      · cases r <;> simp
  have hz : ∀ r, r ≠ .face → due (costN p (s.healCountFor .friendly) true) s.me.board r = 0 := by
    intro r h₁
    refine due_zero fun m hm => ?_
    have := bd m hm r
    cases r <;> first | exact Nat.le_zero.mp this | exact absurd rfl ‹_›
  have w0 : (wipe cH true s).characterHeals = 0 := by
    have z : ∀ l : List Minion, healCount (l.map cH) = 0 := fun l => by
      unfold healCount; rw [List.map_map]; exact sum_map_zero fun m _ => rfl
    show healCount (s.me.board.map cH) + healCount (s.opp.board.map cH) + 0 + 0 = 0
    rw [z, z]
  have key := h.recast (c := cH) (z := true) (G := due (costN p (s.healCountFor .friendly) true) s.me.board) (T := a.T)
    (fun r m => rfl) (fun m => ⟨rfl, rfl, id, rfl, rfl, id, id, id⟩) (fun r h₁ _ _ _ => hz r h₁)
    (fun _ => hz _ (by simp)) (.inl (hz _ (by simp)))
    (by
      have f₁ : due (costN p (s.healCountFor .friendly) true) s.me.board .face ≤ s.characterHeals * tot p .hl s.me.board := by
        rw [← tot_mul]; exact due_le fun m hm => bd m hm .face
      have f₂ : owedT p (s.me.board.map cH) = owedT p s.me.board := by unfold owedT; rw [List.map_map]; rfl
      have f₃ : freshes (s.me.board.map cH) = freshes s.me.board := by unfold freshes; rw [List.map_map]; rfl
      have f₄ : ∀ f, owedS p f (s.me.board.map cH) = owedS p f s.me.board := fun f => by
        unfold owedS; rw [List.map_map]; rfl
      rw [f₂, f₃, f₄, w0, Nat.mul_zero]
      rw [Nat.mul_comm] at f₁
      omega)
    (by
      have f₂ : owedK p (s.me.board.map cH) = owedK p s.me.board := by unfold owedK; rw [List.map_map]; rfl
      rw [f₂, hz _ (by simp)]; omega)
  have hw := fireCounted_wipe (tok := false) (c := cH) ⟨fun _ _ _ => rfl, fun h => by cases h⟩ true s s.healCountFor true hm
    (inert_trig h)
  have kp : Keeps p s.me.board (wipe cH true s).me.board := Keeps.map (f := cH) (fun m => ⟨rfl, rfl, rfl⟩) s.me.board
  have fin := Mid.foldCount (g := zero) hm kp (Nat.zero_le _) (key.shrink fun r => by
    show zero r + _ ≤ _; rw [zero_apply]; omega)
  have sm := fold_same3 s (s.healCountFor .friendly) true hm (List.range s.me.board.length) (wipe cH true s)
  rw [← hw] at fin sm
  refine ⟨fin, ?_, ?_, ?_⟩
  · refine sm.dmg.trans ?_
    show dmgCount (s.me.board.map cH) = 0
    unfold dmgCount; rw [List.map_map]; exact hd
  · exact sm.heals.trans w0
  · refine (congrArg (fun q : Player => dmgCount q.board) sm.opp).trans ?_
    show dmgCount (s.opp.board.map cH) = 0
    unfold dmgCount; rw [List.map_map]; exact ho

/-! ## 召唤 -/

theorem freshCount_eq (l : List Minion) : freshCount l = freshes l := by
  unfold freshCount freshes
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases hx : x.fresh <;> simp [fresh1, hx, ih]; omega

theorem Mid.fireSummon {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a)
    (hd : dmgCount s.me.board = 0) (hh : s.characterHeals = 0) (ho : dmgCount s.opp.board = 0) :
    Mid K p zero 0 hot s.fireSummon a ∧ Calm s.fireSummon := by
  unfold State.fireSummon
  by_cases h0 : freshCount s.me.board + freshCount s.opp.board = 0
  · rw [ite_eq_left h0]
    exact ⟨h, hd, hh, by rw [← freshCount_eq]; omega, ho, by omega⟩
  rw [ite_eq_right h0]
  have hb := h.bad0
  have ev : ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → s.summonCountFor .friendly m tr.event ≠ 0 → tr.event = .summoned := by
    intro m hm tr ht hc
    cases he : tr.event <;> rw [he] at hc <;> first | rfl | exact absurd rfl hc
  have hm : AllMild false true (s.summonCountFor .friendly) s.me.board := by
    intro m hm tr ht _ hc
    have hbad := trig_bad hb hm ht
    rw [ev m hm tr ht hc] at hbad; exact (on_summoned hbad).1
  have bd : ∀ m ∈ s.me.board, ∀ r, costN p (s.summonCountFor .friendly) true m r ≤ match r with
      | .face => (freshes s.me.board - fresh1 m) * rate p .gS m
      | .hurt => costN p (s.summonCountFor .friendly) true m .hurt * rate p .hurt m
      | _ => 0 := by
    intro m hm' r
    unfold costN
    cases ht : m.trigger with
    | none => cases r <;> simp
    | some tr =>
      dsimp only
      split
      · by_cases hz : s.summonCountFor .friendly m tr.event = 0
        · rw [hz]; cases r <;> simp
        · have hbad := trig_bad hb hm' ht
          have hle := fun r => trig_le p r ht
          rw [ev m hm' tr ht hz] at hbad hle ⊢
          have hc := (on_summoned hbad).2 r
          have hn : s.summonCountFor .friendly m .summoned = freshes s.me.board - fresh1 m := by
            show freshCount s.me.board - _ = _; rw [freshCount_eq]; rfl
          rw [hn]
          cases r <;> dsimp only at hc ⊢
          case face => exact Nat.mul_le_mul_left _ (Nat.le_trans hc (hle _))
          case hurt =>
            rcases Nat.eq_zero_or_pos (cost p m tr.reaction .hurt) with h1 | h1
            · rw [h1]; simp
            · exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans hc (hle _)))
          all_goals rw [show cost p m tr.reaction _ = 0 from Nat.le_zero.mp hc, Nat.mul_zero]; exact Nat.le_refl _
      · cases r <;> simp
  have hz : ∀ r, r ≠ .face → r ≠ .hurt → due (costN p (s.summonCountFor .friendly) true) s.me.board r = 0 := by
    intro r h₁ h₂
    refine due_zero fun m hm => ?_
    have := bd m hm r
    cases r <;> first | exact Nat.le_zero.mp this | exact absurd rfl ‹_›
  have f₃ : freshes (s.me.board.map cF) = 0 := by unfold freshes; rw [List.map_map]; exact sum_map_zero fun m _ => rfl
  have w0 : (wipe cF false s).characterHeals = s.characterHeals := by
    unfold State.characterHeals State.minionHeals healCount wipe wipeP
    simp only [List.map_map]; rfl
  have key := h.recast (c := cF) (z := false) (G := due (costN p (s.summonCountFor .friendly) true) s.me.board) (T := a.T)
    (fun r m => rfl) (fun m => ⟨rfl, rfl, id, rfl, rfl, id, id, id⟩) (fun r h₁ _ _ h₂ => hz r h₁ h₂)
    (fun h1 => due_zero fun m hm => by
      have h2 := h.sta.hurt h1
      have h3 := bd m hm .hurt
      have h4 := rate_le_tot (p := p) (r := .hurt) hm
      unfold val at h2
      dsimp only at h3
      rw [show rate p .hurt m = 0 by omega, Nat.mul_zero] at h3
      omega) (.inl (hz _ (by simp) (by simp)))
    (by
      have f₁ : due (costN p (s.summonCountFor .friendly) true) s.me.board .face ≤ owedS p (freshes s.me.board) s.me.board :=
        due_le fun m hm => bd m hm .face
      have f₂ : owedT p (s.me.board.map cF) = owedT p s.me.board := by unfold owedT; rw [List.map_map]; rfl
      have f₄ : owedS p 0 (s.me.board.map cF) = 0 := by
        unfold owedS; exact sum_map_zero fun m _ => by rw [Nat.zero_sub, Nat.zero_mul]
      rw [f₂, f₃, f₄, w0]; omega)
    (by
      have f₂ : owedK p (s.me.board.map cF) = owedK p s.me.board := by unfold owedK; rw [List.map_map]; rfl
      rw [f₂, hz _ (by simp) (by simp)]; omega)
  have hw := fireCounted_wipe (tok := false) (c := cF) ⟨fun _ _ _ => rfl, fun h => by cases h⟩ false s s.summonCountFor true hm
    (inert_trig h)
  have kp : Keeps p s.me.board (wipe cF false s).me.board := Keeps.map (f := cF) (fun m => ⟨rfl, rfl, rfl⟩) s.me.board
  have fin := Mid.foldCount (g := zero) hm kp (Nat.zero_le _) (key.shrink fun r => by
    show zero r + _ ≤ _; rw [zero_apply]; omega)
  have sm := fold_same3 s (s.summonCountFor .friendly) true hm (List.range s.me.board.length) (wipe cF false s)
  rw [← hw] at fin sm
  refine ⟨fin, ?_, ?_, ?_, ?_, ?_⟩
  · refine sm.dmg.trans ?_
    show dmgCount (s.me.board.map cF) = 0
    unfold dmgCount; rw [List.map_map]; exact hd
  · exact sm.heals.trans (w0.trans hh)
  · exact sm.fresh.trans f₃
  · refine (congrArg (fun q : Player => dmgCount q.board) sm.opp).trans ?_
    show dmgCount (s.opp.board.map cF) = 0
    unfold dmgCount; rw [List.map_map]; exact ho
  · refine (congrArg (fun q : Player => freshCount q.board) sm.opp).trans ?_
    show freshCount (s.opp.board.map cF) = 0
    rw [freshCount_eq]; unfold freshes; rw [List.map_map]; exact sum_map_zero fun m _ => rfl

/-- 结算受伤、治疗、召唤触发器：概括不变，结算完之后没有还没结算的次数 -/
theorem Mid.firePending {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    Mid K p zero 0 hot s.firePending a ∧ Calm s.firePending := by
  obtain ⟨h₁, d₁, o₁⟩ := h.fireDamage
  obtain ⟨h₂, d₂, e₂, o₂⟩ := h₁.fireHeal d₁ o₁
  exact h₂.fireSummon d₂ e₂ o₂

/-- 没有还没结算的次数时，结算什么也不做 -/
theorem Calm.firePending {s : State} (h : Calm s) : s.firePending = s := by
  have e₁ : s.fireDamage = s := by unfold State.fireDamage; rw [ite_eq_left (by rw [h.dmg, h.oDmg])]
  have e₂ : s.fireHeal = s := by unfold State.fireHeal; rw [ite_eq_left h.heal]
  have e₃ : s.fireSummon = s := by
    unfold State.fireSummon; rw [ite_eq_left (by rw [freshCount_eq s.me.board, h.fresh, h.oFresh])]
  show s.fireDamage.fireHeal.fireSummon = s
  rw [e₁, e₂, e₃]

end Hearthstone.EarlyKill

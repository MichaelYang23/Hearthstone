import Hearthstone.EarlyKill.Death

/-! # 出牌的公共部分（第 20 条）

对手没有奥秘；支付费用；「在你施放一个法术之后」「在你打出一张随从牌之后」对所有随从造成伤害的触发器。 -/

namespace Hearthstone.EarlyKill

/-! ## 对手没有奥秘 -/

theorem fireSecretsOn_nil {s : State} (h : s.opp.secrets = []) (tr : SecretTrigger) (it : Option Target) :
    s.fireSecretsOn tr it = s := by
  unfold State.fireSecretsOn State.fireSecrets; rw [h]; rfl

theorem attackSecrets_nil {s : State} (h : s.opp.secrets = []) (x d : Target) (b : Bool) : s.attackSecrets x d b = (s, d) := by
  unfold State.attackSecrets State.fireSecrets; rw [h]; rfl

theorem counterspell_nil {s : State} (h : s.opp.secrets = []) : s.counterspell = none := by
  unfold State.counterspell; rw [h]; rfl

theorem afterPlay_nil {s : State} (h : s.opp.secrets = []) : s.afterPlay = s := by
  unfold State.afterPlay; split
  · exact fireSecretsOn_nil h _ _
  · rfl

theorem Run.sec {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) : s.opp.secrets = [] := by
  obtain ⟨_, h⟩ := h; exact h.env.oSec.1

/-! ## 卡池的检查 -/

/-- 一张牌合乎常理：名字不空、不叫幸运币，随从的牌面身材不超过实际身材 -/
def okCard (c : Card) : Bool :=
  c.name != "" && c.name != coinName && (Abs.kinds c.kind).all fun
    | .minion m => decide (m.printedAtk ≤ m.atk) && decide (m.printedHp ≤ m.hp) && decide (0 < m.printedHp)
    | _ => true

def Kit.Ok (K : Kit) : Prop := ∀ c ∈ K.pool, okCard c = true

theorem Kit.Ok.name {K : Kit} (h : K.Ok) {c : Card} (hc : c ∈ K.pool) : c.name ≠ "" ∧ c.name ≠ coinName := by
  have := h c hc
  simp only [okCard, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact this.1

/-! ## 支付费用 -/

theorem cnt_erase {hand deck : List Card} {i : Nat} {c : Card} (h : hand[i]? = some c) (n : String) :
    cnt (hand.eraseIdx i ++ deck) n + (if c.name = n then 1 else 0) = cnt (hand ++ deck) n := by
  unfold cnt
  rw [List.countP_append, List.countP_append]
  suffices (hand.eraseIdx i).countP (fun c => c.name == n) + (if c.name = n then 1 else 0) = hand.countP fun c => c.name == n by omega
  induction hand generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.eraseIdx_cons_zero, List.countP_cons]
      simp only [beq_iff_eq]
    | succ i =>
      have := ih (i := i) (by simpa using h)
      rw [List.eraseIdx_cons_succ, List.countP_cons, List.countP_cons]; omega

/-- 只改要数张数的牌 -/
theorem Mid.lims {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a)
    {c0 c1 c2 : Nat} (env : Env K p s { a with c0, c1, c2 }) : Mid K p g rb hot s { a with c0, c1, c2 } := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩, -⟩ := h
  exact ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩, env⟩

theorem discount_le {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    s.me.spellDiscount ≤ a.d := by
  refine Nat.le_trans (sum_le_sum fun m _ => ?_) (Nat.le_trans (Nat.le_add_right _ _) (h.sta.rt .d rfl))
  unfold rate
  cases m.aura with
  | none => exact Nat.zero_le _
  | some x =>
    have : x.spellDiscount ≤ auraRate x .d := by cases x <;> simp [Aura.spellDiscount, auraRate]
    simp only [Option.map_some, Option.getD_some]; omega

theorem spellDamage_le {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) :
    s.me.spellDamage ≤ a.sd :=
  Nat.le_trans (sum_le_sum fun m _ => rate_sd p m) (Nat.le_trans (Nat.le_add_right _ _) (h.sta.rt .sd rfl))

theorem cost_le {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) (c : Card) :
    a.costOf c ≤ s.me.costOf c := by
  have := discount_le h
  unfold Abs.costOf Player.costOf
  split
  · split <;> omega
  · exact Nat.le_refl _

theorem pay_avail (q : Player) (n : Nat) : (q.pay n).avail = q.avail - n := by
  unfold Player.pay Player.avail; dsimp only; omega

theorem Settled.spend {K : Kit} (hK : K.Ok) {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) {i : Nat} {c : Card}
    (hc : s.me.hand[i]? = some c) (hcost : s.me.costOf c ≤ s.me.avail) :
    a.k ≠ 0 ∧ a.costOf c ≤ a.mana ∧ ∃ b, Abs.useLim K.lim { a with k := a.k - 1, mana := a.mana - a.costOf c } c = some b ∧
      Settled K p (s.spend i c) b := by
  obtain ⟨h, cm⟩ := h
  have env := h.env
  have hmem : c ∈ s.me.hand := List.mem_of_getElem? hc
  have hlen := (List.getElem?_eq_some_iff.mp hc).1
  have hk := h.num.k
  have hcl := cost_le h c
  have hma := env.mana
  have E := cnt_erase (deck := s.me.deck) hc
  have hsub : ∀ x ∈ s.me.hand.eraseIdx i ++ s.me.deck, x ∈ s.me.hand ++ s.me.deck := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append.mpr (.inl (List.mem_of_mem_eraseIdx hx))
    · exact List.mem_append.mpr (.inr hx)
  have el : (s.me.hand.eraseIdx i).length = s.me.hand.length - 1 := List.length_eraseIdx_of_lt hlen
  have calm : Calm (s.spend i c) := ⟨cm.dmg, cm.heal, cm.fresh, cm.oDmg, cm.oFresh⟩
  refine ⟨by omega, by omega, ?_⟩
  have mk : ∀ c0 c1 c2, cnt (s.me.hand.eraseIdx i ++ s.me.deck) coinName ≤ c0 →
      (K.lim.l1 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l1 ≤ c1) →
      (K.lim.l2 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l2 ≤ c2) →
      Settled K p (s.spend i c) { a with k := a.k - 1, mana := a.mana - a.costOf c, c0, c1, c2 } := by
    intro c0 c1 c2 h0 h1 h2
    have en : ∀ c0 c1 c2, cnt (s.me.hand.eraseIdx i ++ s.me.deck) coinName ≤ c0 →
        (K.lim.l1 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l1 ≤ c1) →
        (K.lim.l2 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l2 ≤ c2) →
        Env K p (s.spend i c) { a with k := a.k - 1, mana := a.mana - a.costOf c, c0, c1, c2 } := fun c0 c1 c2 h0 h1 h2 =>
      { env with
        mana := by
          show (s.me.pay (s.me.costOf c)).avail ≤ _
          rw [pay_avail]; dsimp only; omega
        cards := fun x hx => env.cards x (hsub x hx)
        c0 := h0, c1 := h1, c2 := h2 }
    refine ⟨?_, calm⟩
    have m := h.side (s' := s.spend i c) (g' := zero) (T := a.T) (k := a.k - 1) (hurt := a.hurt) (bite := a.bite)
      (mana := a.mana - a.costOf c) (x := 0) rfl (fun _ => Nat.le_refl _) id id h.sta.both
      (en a.c0 a.c1 a.c2 (by have := E coinName; have := env.c0; omega)
        (env.c1.imp id fun h => by have := E K.lim.l1; omega) (env.c2.imp id fun h => by have := E K.lim.l2; omega))
      rfl (Nat.le_refl _) (Nat.le_refl _)
      (by show (s.me.hand.eraseIdx i).length + 0 + a.k ≤ s.me.hand.length + 0 + (a.k - 1); omega)
    exact m.lims (en c0 c1 c2 h0 h1 h2)
  have c0' := env.c0
  have E0 := E coinName
  have k1 : K.lim.l1 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l1 ≤ a.c1 :=
    env.c1.imp id fun h => by have := E K.lim.l1; omega
  have k2 : K.lim.l2 = "" ∨ cnt (s.me.hand.eraseIdx i ++ s.me.deck) K.lim.l2 ≤ a.c2 :=
    env.c2.imp id fun h => by have := E K.lim.l2; omega
  unfold Abs.useLim
  by_cases e0 : c.name = coinName
  · rw [ite_eq_left e0] at E0
    rw [ite_eq_left e0, ite_eq_right (show ¬ a.c0 = 0 by omega)]
    exact ⟨_, rfl, mk (a.c0 - 1) a.c1 a.c2 (by omega) k1 k2⟩
  rw [ite_eq_right e0]
  have hn : c.name ≠ "" := by
    rcases env.cards c (List.mem_append.mpr (.inl hmem)) with rfl | hp
    · exact absurd rfl e0
    · exact (hK.name hp).1
  by_cases e1 : c.name = K.lim.l1
  · have E1 := E K.lim.l1
    rw [ite_eq_left e1] at E1
    have h1 := env.c1.resolve_left fun h => hn (e1.trans h)
    rw [ite_eq_left e1, ite_eq_right (show ¬ a.c1 = 0 by omega)]
    exact ⟨_, rfl, mk a.c0 (a.c1 - 1) a.c2 (by omega) (.inr (by omega)) k2⟩
  rw [ite_eq_right e1]
  by_cases e2 : c.name = K.lim.l2
  · have E2 := E K.lim.l2
    rw [ite_eq_left e2] at E2
    have h2 := env.c2.resolve_left fun h => hn (e2.trans h)
    rw [ite_eq_left e2, ite_eq_right (show ¬ a.c2 = 0 by omega)]
    exact ⟨_, rfl, mk a.c0 a.c1 (a.c2 - 1) (by omega) k1 (.inr (by omega))⟩
  rw [ite_eq_right e2]
  exact ⟨_, rfl, mk a.c0 a.c1 a.c2 (by omega) k1 k2⟩

/-! ## 什么也没发生时，概括也可以往坏处走 -/

theorem Run.hitAll0 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) : Run K p s a.hitAll := by
  obtain ⟨hot, h⟩ := h
  have hl := h.lenN
  have hm := misses_le s.me.board
  exact h.hurt (dT := a.gD) (dk := a.dD) (x := min 7 a.n) (BChg.refl p _) (Nat.zero_le _) (Nat.zero_le _) (by omega)

theorem Run.killAll0 {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) : Run K p s a.killAll := by
  obtain ⟨hot, h⟩ := h
  have hl := h.lenN
  have hm := misses_le s.me.board
  exact h.hurt (dT := 0) (dk := 0) (x := min 7 a.n) (BChg.refl p _) (Nat.zero_le _) (Nat.zero_le _) (by omega)

theorem Run.ticks0 {K : Kit} {p : Phase} {s : State} (c : Nat) {a : Abs} (h : Run K p s a) : Run K p s (Abs.ticks c a) := by
  induction c generalizing a with
  | zero => exact h
  | succ c ih => exact ih h.hitAll0

/-! ## 「之后，对所有随从造成伤害」 -/

/-- 只伤害随从的一组伤害 -/
theorem Run.area {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (g : Group) (n : Nat)
    (h₁ : g.enemyHero = false) (h₂ : g.myHero = false) :
    Run K p ((Effect.all g [.damage n]).apply none s) (if g.myMinions then a.hitAll else a) := by
  show Run K p (s.hitGroup g [.damage n]) _
  rw [hitGroup_eq]
  obtain ⟨b₁, b₂, b₃, b₄⟩ := g
  cases h₁; cases h₂
  have s₂ : Run K p (doMine b₂ [.damage n] s) (if b₂ then a.hitAll else a) := by
    cases b₂
    · exact h
    · exact h.mineEach 0 [.damage n]
  cases b₄
  · exact s₂
  · show Run K p (doFoes true [.damage n] (doMine b₂ [.damage n] s)) _
    rw [doFoes_cons, doFoes_nil]
    obtain ⟨hot, h⟩ := s₂
    exact ⟨hot, h.foeAll (.damage n) rfl rfl⟩

theorem like_damage (p : Phase) (n : Nat) (m : Minion) : Like p m (Hit.onMinionAll [.damage n] m) := by
  show Like p m (m.takeDamage n)
  unfold Minion.takeDamage
  split
  · exact Like.refl p m
  · split
    · exact Like.refl p m
    · split <;> exact ⟨rfl, rfl, rfl⟩

theorem area_keeps (p : Phase) (s : State) (g : Group) (n : Nat) (h₂ : g.myHero = false) :
    Keeps p s.me.board ((Effect.all g [.damage n]).apply none s).me.board := by
  show Keeps p s.me.board (s.me.hitAll g.myHero g.myMinions [.damage n]).board
  rw [h₂]
  cases g.myMinions
  · exact Keeps.refl p _
  · exact Keeps.map (like_damage p n) _

/-- 两种这样的事件，和它们对应的分量 -/
def Tick (ev : Event) (r : Rate) : Prop := ev = .afterSpell ∧ r = .P ∨ ev = .played ∧ r = .Q

theorem tick_cases {p : Phase} {nw ft rs : Nat} {ev : Event} {R : Rate} (hev : Tick ev R) {ρ : Reaction}
    (h : trigRate p nw ft rs ev ρ .bad = 0) : Idle nw ft ρ ∨ ∃ g n, ρ = .area g [.damage n] ∧ g.enemyHero = false ∧
      g.myHero = false ∧ trigRate p nw ft rs ev ρ R = if g.myMinions then 1 else 0 := by
  rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    cases ρ with
    | gain x y => exact .inl (gain_zero h)
    | gainArmor n => exact .inl trivial
    | area g hits =>
      match hits with
      | [] => simp [trigRate] at h
      | [.damage n] =>
        refine .inr ⟨g, n, rfl, ?_, ?_, rfl⟩ <;> (obtain ⟨b₁, b₂, b₃, b₄⟩ := g; cases b₁ <;> cases b₃ <;> simp_all [trigRate])
      | [.heal _] | [.buff _ _] | [.freeze] | [.tempAtk _] | [.immune] | [.silence] | [.destroy] => simp [trigRate] at h
      | _ :: _ :: _ => simp [trigRate] at h
    | _ => simp [trigRate] at h)

/-- 第 `i` 个随从的影响 -/
def rateAt (p : Phase) (r : Rate) (L : List Minion) (i : Nat) : Nat := match L[i]? with | some m => rate p r m | none => 0

theorem Run.foldTick {K : Kit} {p : Phase} {ev : Event} {R : Rate} (hev : Tick ev R) {L : List Minion} (hb : tot p .bad L = 0) :
    ∀ (is : List Nat) (c : Nat) (s : State) (a : Abs), (∀ i ∈ is, i < L.length) → (is.map (rateAt p R L)).sum ≤ c →
      Keeps p L s.me.board → Run K p s a →
      Run K p (is.foldl (fun x i => x.fireAt .friendly ev i) s) (Abs.ticks c a) := by
  intro is
  induction is with
  | nil => intro c s a _ _ _ h; exact h.ticks0 c
  | cons i is ih =>
    intro c s a hi hc hk h
    rw [List.map_cons, List.sum_cons] at hc
    rw [List.foldl_cons]
    have hi' := fun j hj => hi j (List.mem_cons_of_mem _ hj)
    have hm : L[i]? = some (L[i]'(hi i (by simp))) := List.getElem?_eq_getElem _
    generalize L[i]'(hi i (by simp)) = m at hm
    obtain ⟨m', hm', l⟩ := hk i m hm
    have skip : Run K p (is.foldl (fun x i => x.fireAt .friendly ev i) s) (Abs.ticks c a) := ih c s a hi' (by omega) hk h
    have e : s.fireAt .friendly ev i = match m'.trigger with
        | some tr => if tr.event = ev ∧ 0 < m'.hp then s.react .friendly i tr.reaction else s
        | none => s := by
      unfold State.fireAt
      show (match s.me.board[i]? with | some m => _ | none => _) = _
      rw [hm']
      rfl
    rw [e]
    cases ht : m'.trigger with
    | none => exact skip
    | some tr =>
      dsimp only
      split
      · rename_i hf
        have ht' : m.trigger = some tr := by rw [← l.1]; exact ht
        have hbad := trig_bad hb (List.mem_of_getElem? hm) ht'
        have hle := trig_le p R ht'
        rw [hf.1] at hbad hle
        have hr : rateAt p R L i = rate p R m := by unfold rateAt; rw [hm]
        rcases tick_cases hev hbad with hd | ⟨g, n, e, g₁, g₂, hR⟩
        · obtain ⟨hot, h⟩ := h
          have hloc : Local tr.reaction := by
            revert hd; cases tr.reaction <;> intro hd <;> first | trivial | exact hd.elim
          refine ih c _ a hi' (by omega) (hk.trans (react_keeps s i hloc)) ⟨hot, h.react hm' hloc (fun r => ?_) (Nat.le_refl _)⟩
          rw [cost_like l, idle_cost hd]; exact Nat.le_refl _
        · rw [e] at hR hle ⊢
          have hk' := hk.trans (area_keeps p s g n g₂)
          have h' := h.area g n g₁ g₂
          cases hg : g.myMinions
          · rw [hg] at h'
            exact ih c _ a hi' (by omega) hk' h'
          · rw [hg] at h' hR
            simp only [ite_true] at hR h'
            obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
            exact ih c _ a.hitAll hi' (by omega) hk' h'
      · exact skip

theorem sum_rateAt (p : Phase) (r : Rate) (L : List Minion) (k : Nat) : ((List.range k).map (rateAt p r L)).sum ≤ tot p r L := by
  induction L generalizing k with
  | nil =>
    have : ∀ l : List Nat, (l.map (rateAt p r [])).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [this]; exact Nat.zero_le _
  | cons m L ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, tot_cons]
      have : (rateAt p r (m :: L)) ∘ Nat.succ = rateAt p r L := by
        funext i; simp [rateAt]
      rw [this]
      have := ih k
      have e : rateAt p r (m :: L) 0 = rate p r m := rfl
      omega

theorem sum_filter_nat (f : Nat → Nat) (q : Nat → Bool) (l : List Nat) : ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; omega
    · rw [List.map_cons, List.sum_cons]; omega

end Hearthstone.EarlyKill

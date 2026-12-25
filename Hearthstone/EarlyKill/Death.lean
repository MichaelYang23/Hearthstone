import Hearthstone.EarlyKill.Pending

/-! # 死亡结算（第 20 条）

`Run.settle`：一个动作的效果结算完之后，触发器和死亡都结算干净，概括不变。 -/

namespace Hearthstone.EarlyKill

/-- 两个动作之间的局面：没有欠账，也没有还没结算的次数 -/
structure Settled (K : Kit) (p : Phase) (s : State) (a : Abs) : Prop where
  mid : Mid K p zero 0 0 s a
  calm : Calm s

/-! ## 随从离场，留下欠账 -/

/-- 亡语、复生留下的欠账 -/
def drC (p : Phase) (m : Minion) : Cred := match m.deathrattle with | some e => drRate p e | none => zero
def rbC (p : Phase) (m : Minion) : Cred := match m.reborn with | some s => rebornRate p s | none => zero

theorem leave_le (p : Phase) (m : Minion) (r : Rate) : drC p m r + rbC p m r ≤ rate p r m := by
  unfold drC rbC rate
  cases m.deathrattle <;> cases m.reborn <;> simp only [zero_apply] <;> omega

theorem owedS_mono (p : Phase) {f f' : Nat} (h : f' ≤ f) (B : List Minion) : owedS p f' B ≤ owedS p f B :=
  sum_le_sum fun m _ => Nat.mul_le_mul_right _ (by omega)

/-- 场面变小、影响变小，概括不变 -/
theorem Mid.sub {K : Kit} {p : Phase} {g G : Cred} {rb rb' hot : Nat} {s s' : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hv : ∀ r, val p s'.me.board G r ≤ val p s.me.board g r)
    (hs : ∀ m ∈ s'.me.board, m ∈ s.me.board) (hS : freshes s'.me.board ≤ freshes s.me.board)
    (hS' : ∀ f, owedS p f s'.me.board ≤ owedS p f s.me.board)
    (hD : owedT p s'.me.board ≤ owedT p s.me.board) (hK : owedK p s'.me.board ≤ owedK p s.me.board)
    (hX : misses s'.me.board + rb' ≤ misses s.me.board + rb) (hl : s'.me.board.length ≤ s.me.board.length)
    (hh : s'.characterHeals ≤ s.characterHeals) (e₁ : dealt s' ≤ dealt s) (e₂ : heroPot p s' ≤ heroPot p s)
    (e₃ : wlife p s' ≤ wlife p s) (e₄ : s'.me.hand.length ≤ s.me.hand.length) (env : Env K p s' a)
    (hrb : hot = 0 → rb' = 0) : Mid K p G rb' hot s' a := by
  obtain ⟨sta, num, -⟩ := h
  refine ⟨?_, ?_, env⟩
  · exact sta.mono (T := a.T) (k := a.k) (X := a.X) (fun r _ _ _ => hv r) (fun m hm => sta.un m (hs m hm))
      (fun m hm => sta.uf m (hs m hm)) (fun m hm => sta.sane m (hs m hm))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      have hp := phi_mono (V := val p s'.me.board G) (W := val p s.me.board g) hv
        (ph := val p s'.me.board G .ph + wlife p s' + s'.characterHeals)
        (ph' := val p s.me.board g .ph + wlife p s + s.characterHeals) (by have := hv .ph; omega)
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (hv .gD) (hv .px))
      have := hS' (freshes s'.me.board)
      have := owedS_mono p hS s.me.board
      omega
    · have hN := num.k
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (hv .dD) (hv .px))
      have := hv .kap
      omega
    · have := num.ph; have := hv .ph; omega
    · rcases num.n with h | h
      · exact .inl h
      · have := hv .pend; exact .inr (by omega)
    · have := num.X; omega
    · rcases num.hotX with h | h | h
      · exact .inl h
      · have := hv .px; exact .inr (.inl (by omega))
      · exact .inr (.inr h)
    · exact fun h0 => ⟨hrb h0, fun m hm => (num.cold h0).2 m (hs m hm)⟩

theorem Mid.shrinkRb {K : Kit} {p : Phase} {g G : Cred} {rb rb' hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hg : ∀ r, G r ≤ g r) (hrb : rb' ≤ rb) : Mid K p G rb' hot s a :=
  h.sub (s' := s) (fun r => Nat.add_le_add_left (hg r) _) (fun _ h => h) (Nat.le_refl _) (fun _ => Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.add_le_add_left hrb _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) h.env
    (fun h0 => by have := (h.num.cold h0).1; omega)

def alive (l : List Minion) : List Minion := l.filter fun m => decide (0 < m.hp)
def dead (l : List Minion) : List Minion := l.filter Minion.isDead

theorem mem_dead {l : List Minion} {m : Minion} (h : m ∈ dead l) : m ∈ l ∧ m.hp = 0 := by
  have := List.mem_filter.mp h
  exact ⟨this.1, by simpa [Minion.isDead] using this.2⟩

/-- 所有死亡的随从离场，留下亡语和复生的欠账 -/
theorem Mid.removeDead {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    Mid K p (fun r => due (drC p) (dead s.me.board) r + due (rbC p) (dead s.me.board) r) (reborns (dead s.me.board)) hot
      ⟨s.me.removeDead, s.opp.removeDead⟩ a := by
  have sp : ∀ f : Minion → Nat, ((alive s.me.board).map f).sum + ((dead s.me.board).map f).sum = (s.me.board.map f).sum :=
    fun f => sum_map_split f s.me.board
  have le : ∀ f : Minion → Nat, ((alive s.me.board).map f).sum ≤ (s.me.board.map f).sum := fun f => by have := sp f; omega
  have env := h.env
  refine h.sub (s' := ⟨s.me.removeDead, s.opp.removeDead⟩) (fun r => ?_) (fun m hm => (List.mem_filter.mp hm).1) (le _) (fun f => le _)
    (le _) (le _) ?_ (List.length_filter_le ..) ?_ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ?_ ?_
  · have h₁ := sp (rate p r)
    have h₂ : due (drC p) (dead s.me.board) r + due (rbC p) (dead s.me.board) r ≤ ((dead s.me.board).map (rate p r)).sum := by
      generalize dead s.me.board = l
      induction l with
      | nil => exact Nat.le_refl _
      | cons m l ih =>
        have := leave_le p m r
        rw [due_cons, due_cons, List.map_cons, List.sum_cons]; omega
    show tot p r (alive s.me.board) + (due (drC p) (dead s.me.board) r + due (rbC p) (dead s.me.board) r) ≤ tot p r s.me.board + 0
    unfold tot; omega
  · have h₁ := sp missing
    have h₂ : reborns (dead s.me.board) ≤ misses (dead s.me.board) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm, h0⟩ := mem_dead hm
      obtain ⟨-, s₂, s₃⟩ := h.saneB m hm
      have : missing m = 1 := by unfold missing; rw [ite_eq_left (by omega)]
      rw [this]; unfold backs; split <;> omega
    show misses (alive s.me.board) + reborns (dead s.me.board) ≤ misses s.me.board + 0
    unfold misses at h₁ h₂ ⊢; omega
  · have h₁ := le Minion.healed
    have h₂ := sum_map_filter_le Minion.healed (fun m => decide (0 < m.hp)) s.opp.board
    show healCount (alive s.me.board) + healCount (s.opp.board.filter fun m => decide (0 < m.hp)) + s.me.hero.healed + s.opp.hero.healed
      ≤ healCount s.me.board + healCount s.opp.board + s.me.hero.healed + s.opp.hero.healed
    unfold healCount; omega
  · exact { env with
      oBoard := fun m hm => env.oBoard m (List.mem_filter.mp hm).1
      len := Nat.le_trans (List.length_filter_le ..) env.len }
  · intro h0
    have hc := (h.num.cold h0).2
    exact sum_map_zero fun m hm => by obtain ⟨h₁, h₂⟩ := mem_dead hm; have := (hc m h₁).2; omega

/-! ## 死亡触发器：只允许没有用的 -/

theorem Mid.fireDeaths {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a)
    (hrb : rb ≤ g .pend) (nm no : Nat) : Mid K p g rb hot (s.fireDeaths nm no) a := by
  have hb := h.bad0
  have cls : ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → State.deathCountFor nm no .friendly m tr.event ≠ 0 →
      Idle (nowS p m) (futS p m) tr.reaction := by
    intro m hm tr ht hc
    have hbad := trig_bad hb hm ht
    cases he : tr.event <;> rw [he] at hc hbad <;>
      first
      | exact absurd rfl hc
      | exact idle_other (by simp) hbad
  have hm : AllMild false true (State.deathCountFor nm no .friendly) s.me.board :=
    fun m hm tr ht _ hc => idle_mild (cls m hm tr ht hc) false
  show Mid K p g rb hot (s.fireCounted (State.deathCountFor nm no) true) a
  unfold State.fireCounted
  rw [foldEnemy_id s _ true (inert_trig h)]
  refine Mid.foldCount hm (Keeps.refl p _) hrb (h.shrink fun r => ?_)
  have : due (costN p (State.deathCountFor nm no .friendly) true) s.me.board r = 0 := by
    refine due_zero fun m hm => ?_
    unfold costN
    cases ht : m.trigger with
    | none => rfl
    | some tr =>
      dsimp only
      split
      · by_cases hz : State.deathCountFor nm no .friendly m tr.event = 0
        · show State.deathCountFor nm no .friendly m tr.event * _ = 0
          rw [hz, Nat.zero_mul]
        · show _ * cost p m tr.reaction r = 0
          rw [idle_cost (cls m hm tr ht hz) r, Nat.mul_zero]
      · rfl
  omega

/-! ## 亡语 -/

theorem Mid.fireAll {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {a : Abs} (hrb : rb ≤ g .pend) :
    ∀ (l : List Minion) (s : State), (l ≠ [] → 0 < hot) → Mid K p (fun r => due (drC p) l r + g r) rb hot s a →
      Mid K p g rb hot (s.fireAll .friendly l) a := by
  intro l
  induction l with
  | nil => intro s _ h; exact h.shrink fun r => by show g r ≤ 0 + g r; omega
  | cons m l ih =>
    intro s hh h
    refine ih _ (fun _ => hh (by simp)) ?_
    unfold State.fireDeathrattle
    cases hd : m.deathrattle with
    | none => exact h.shrink fun r => by rw [due_cons]; omega
    | some e =>
      refine h.fire (e := e) (fun r => ?_) (.inr (hh (by simp))) (Nat.le_trans hrb (Nat.le_add_left _ _))
      have : drC p m r = drRate p e r := by unfold drC; rw [hd]
      rw [due_cons, this]; omega

theorem fireAll_inert (l : List Minion) (s : State) (h : ∀ m ∈ l, Inert m) : s.fireAll .enemy l = s := by
  induction l generalizing s with
  | nil => rfl
  | cons m l ih =>
    show (s.fireDeathrattle .enemy m).fireAll .enemy l = s
    have : s.fireDeathrattle .enemy m = s := by unfold State.fireDeathrattle; rw [(h m (by simp)).2.2.1]
    rw [this]; exact ih s fun x hx => h x (by simp [hx])

/-! ## 复生 -/

theorem rate_reborned (p : Phase) (name : String) {r : MinionSpec} (h : plainSpec r = true) (x : Rate) (m : Minion) :
    rate p x (m.reborned r) = newRate p r.atk x := by
  simp only [plainSpec, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, -⟩, -⟩, -⟩ := h
  cases x <;> simp [rate, bodyRate, newRate, Minion.reborned, Minion.ofSpec, nowS, rushS, futS, one, Minion.maxAttacks,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

theorem Mid.rebornOne {K : Kit} {p : Phase} {g g' : Cred} {rb rb' hot : Nat} {s : State} {a : Abs} {m : Minion}
    (h : Mid K p g rb hot s a) (hg : ∀ r, g' r + rbC p m r ≤ g r) (hrb : rb' + backs m ≤ rb) :
    Mid K p g' rb' hot { s with me := s.me.rebornOne m } a := by
  have hle : ∀ r, g' r ≤ g r := fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)
  unfold Player.rebornOne
  cases hm : m.reborn with
  | none => exact h.shrinkRb hle (by omega)
  | some spec =>
    dsimp only
    split
    · rename_i hl
      have hC : ∀ r, rbC p m r = rebornRate p spec r := fun r => by unfold rbC; rw [hm]
      have hbad : plainSpec spec = true := by
        have h₁ := h.badOf
        have h₂ := hg .bad
        rw [hC] at h₂
        cases hp : plainSpec spec
        · simp [rebornRate, hp] at h₂; omega
        · rfl
      have hb1 : backs m = 1 := by unfold backs; rw [hm]; rfl
      refine h.append (atk := spec.atk) (fun r => rate_reborned p m.name hbad r m) (fun r => ?_) ⟨rfl, rfl, rfl, Nat.one_pos⟩ ?_ ?_ hl
      · have := hg r
        rw [hC] at this
        cases r <;> simp only [rebornRate, summonRate] at this ⊢ <;> omega
      · simp only [plainSpec, Bool.and_eq_true, decide_eq_true_eq] at hbad
        obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := hbad
        exact ⟨h₁, h₃, h₂⟩
      · have := missing_le (m.reborned spec); omega
    · exact h.shrinkRb hle (by omega)

theorem Mid.rebornAll {K : Kit} {p : Phase} {hot : Nat} {a : Abs} :
    ∀ (l : List Minion) (s : State), Mid K p (due (rbC p) l) (reborns l) hot s a →
      Mid K p zero 0 hot (s.rebornAll .friendly l) a := by
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons m l ih =>
    intro s h
    exact ih { s with me := s.me.rebornOne m } (h.rebornOne (fun r => by rw [due_cons]; omega) (by
      simp only [reborns, List.map_cons, List.sum_cons]; omega))

theorem rebornAll_inert (l : List Minion) (s : State) (h : ∀ m ∈ l, Inert m) : s.rebornAll .enemy l = s := by
  show ({ s with opp := l.foldl Player.rebornOne s.opp } : State) = s
  have : ∀ q : Player, l.foldl Player.rebornOne q = q := by
    induction l with
    | nil => intro q; rfl
    | cons m l ih =>
      intro q
      rw [List.foldl_cons, show q.rebornOne m = q by unfold Player.rebornOne; rw [(h m (by simp)).2.2.2.1]]
      exact ih (fun x hx => h x (by simp [hx])) q
  rw [this]

/-! ## 一轮，直到没有随从死亡 -/

theorem Mid.deathRound {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a) :
    Mid K p zero 0 hot s.deathRound a ∧ Calm s.deathRound := by
  have hd : ∀ m ∈ dead s.opp.board, Inert m := fun m hm => (h.env.oBoard m (mem_dead hm).1).1
  have hr : reborns (dead s.me.board) ≤ due (rbC p) (dead s.me.board) .pend := by
    refine sum_le_sum fun m _ => ?_
    unfold backs rbC
    cases m.reborn <;> simp [rebornRate]
  have hh : dead s.me.board ≠ [] → 0 < hot := by
    intro h1
    rcases Nat.eq_zero_or_pos hot with h0 | h0
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h1
      obtain ⟨h₁, h₂⟩ := mem_dead hm
      have := ((h.num.cold h0).2 m h₁).2; omega
    · exact h0
  have h₁ := h.removeDead.fireDeaths (Nat.le_trans hr (Nat.le_add_left _ _)) (dead s.me.board).length (dead s.opp.board).length
  have h₂ := Mid.fireAll hr (dead s.me.board) _ hh h₁
  have h₃ := Mid.rebornAll (dead s.me.board) _ h₂
  have e : s.deathRound = (((((⟨s.me.removeDead, s.opp.removeDead⟩ : State).fireDeaths (dead s.me.board).length
      (dead s.opp.board).length).fireAll .friendly (dead s.me.board)).rebornAll .friendly (dead s.me.board))).firePending := by
    show ((((((⟨s.me.removeDead, s.opp.removeDead⟩ : State).fireDeaths (dead s.me.board).length (dead s.opp.board).length).fireAll
      .friendly (dead s.me.board)).fireAll .enemy (dead s.opp.board)).rebornAll .friendly (dead s.me.board)).rebornAll .enemy
      (dead s.opp.board)).firePending = _
    rw [fireAll_inert _ _ hd, rebornAll_inert _ _ hd]
  rw [e]
  exact h₃.firePending

theorem Mid.resolveDeaths {K : Kit} {p : Phase} {hot : Nat} {a : Abs} (n : Nat) :
    ∀ s : State, Mid K p zero 0 hot s a → Calm s → Mid K p zero 0 hot (s.resolveDeaths n) a ∧ Calm (s.resolveDeaths n) := by
  induction n with
  | zero => intro s h c; exact ⟨h, c⟩
  | succ n ih =>
    intro s h c
    unfold State.resolveDeaths
    split
    · obtain ⟨h₁, c₁⟩ := h.deathRound
      exact ih _ h₁ c₁
    · exact ⟨h, c⟩

/-- 一个动作的效果结算完之后，触发器和死亡都结算干净，概括不变 -/
theorem Run.settle {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) : Settled K p s.settle a := by
  obtain ⟨hot, h⟩ := h
  obtain ⟨h₁, c₁⟩ := h.firePending
  have hr := h₁.resolveDeaths s.firePending.deathMeasure s.firePending c₁
  have hd := (State.alive_of_noDead (State.settle_noDead s)).1
  have e : s.settle = s.firePending.resolveDeaths s.firePending.deathMeasure := rfl
  rw [← e] at hr
  revert hr hd
  generalize s.settle = t
  intro ⟨h₂, c₂⟩ hd
  refine ⟨⟨h₂.sta, ?_, h₂.env⟩, c₂⟩
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := h₂.num
  exact ⟨by omega, by omega, n₃, n₄, n₅, .inl rfl, fun _ => ⟨rfl, fun m hm => ⟨dmg0 c₂.dmg m hm, hd m hm⟩⟩⟩

end Hearthstone.EarlyKill

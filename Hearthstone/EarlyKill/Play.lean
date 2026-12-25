import Hearthstone.EarlyKill.Arrive
import Hearthstone.EarlyKill.Arms

/-! # 打出任意一张牌，使用英雄技能（第 20 条） -/

namespace Hearthstone.EarlyKill

/-! ## 目标属于哪一类 -/

theorem scope_some (sc : Scope) {s : State} {t : Target} (h : sc.accepts s t = true) : ∃ τ ∈ Abs.scopeT sc, Is (some t) τ := by
  induction sc with
  | such b c ih => exact ih (by simp only [Scope.accepts, Bool.and_eq_true] at h; exact h.1)
  | _ =>
    cases t with
    | hero side => cases side <;> first | (simp [Scope.accepts] at h; done) | exact ⟨_, by simp [Abs.scopeT], rfl⟩
    | minion side i => cases side <;> first | (simp [Scope.accepts] at h; done) | exact ⟨_, by simp [Abs.scopeT], rfl⟩

theorem scope_none (sc : Scope) : ∃ τ ∈ Abs.scopeT sc, Is none τ := by
  induction sc with
  | such b c ih => exact ih
  | enemyCharacter => exact ⟨.foe, by simp [Abs.scopeT], .inr (.inr rfl)⟩
  | enemyMinion => exact ⟨.foe, by simp [Abs.scopeT], .inr (.inr rfl)⟩
  | _ => exact ⟨.mine, by simp [Abs.scopeT], .inr (.inl rfl)⟩

theorem effT_no (e : Effect) (h : e.needsTarget = false) : Abs.Tgt.no ∈ Abs.effT e := by
  induction e with
  | target sc hs => cases h
  | both x y ih₁ ih₂ =>
    simp only [Effect.needsTarget, Bool.or_eq_false_iff] at h
    simp only [Abs.effT, h.1, Bool.false_eq_true, ite_false]
    exact ih₂ h.2
  | _ => simp [Abs.effT]

theorem effT_some (e : Effect) (h : e.needsTarget = true) :
    (∀ (s : State) (t : Target), e.accepts s t = true → ∃ τ ∈ Abs.effT e, Is (some t) τ) ∧ ∃ τ ∈ Abs.effT e, Is none τ := by
  induction e with
  | target sc hs => exact ⟨fun s t h => scope_some sc h, scope_none sc⟩
  | both x y ih₁ ih₂ =>
    simp only [Effect.needsTarget, Bool.or_eq_true] at h
    simp only [Abs.effT, Effect.accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    cases hx : x.needsTarget
    · have hy : y.needsTarget = true := h.resolve_left (by simp [hx])
      obtain ⟨h₁, h₂⟩ := ih₂ hy
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨fun s t h => h₁ s t (h.2.resolve_left (by simp [hy])), h₂⟩
    · obtain ⟨h₁, h₂⟩ := ih₁ hx
      simp only [ite_true]
      exact ⟨fun s t h => h₁ s t (h.1.resolve_left (by simp)), h₂⟩
  | _ => cases h

/-- 合法的目标一定属于 `effT` 里的某一类 -/
theorem targetOk_is {e : Effect} {bc : Bool} {s : State} {t : Option Target} (h : e.targetOk bc s t = true) :
    ∃ τ ∈ Abs.effT e, Is t τ := by
  cases hn : e.needsTarget with
  | false =>
    cases t with
    | none => exact ⟨.no, effT_no e hn, .inl rfl⟩
    | some t => simp [Effect.targetOk, Effect.validTargets, hn] at h
  | true =>
    obtain ⟨h₁, h₂⟩ := effT_some e hn
    cases t with
    | none => exact h₂
    | some t =>
      simp only [Effect.targetOk, Effect.validTargets, hn, ite_true, decide_eq_true_eq, List.mem_filter, Bool.and_eq_true] at h
      exact h₁ s t h.2.1

/-! ## 按一种打法打出一张牌 -/

theorem select_kinds (k : CardKind) (x y : Bool) : k.select x y ∈ Abs.kinds k := by
  cases k <;> cases x <;> cases y <;> simp [CardKind.select, Abs.kinds]

theorem Run.dormant {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (l : List Secret) :
    Run K p { s with me := { s.me with dormant := l } } a := by
  obtain ⟨hot, h⟩ := h
  exact ⟨hot, h.side0 (s' := { s with me := { s.me with dormant := l } }) (g' := zero) rfl (fun _ => Nat.le_refl _)
    { h.env with } rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- 这种打法的合法性（`State.canPlayAs` 里和牌有关的部分） -/
def kindOk (s : State) (t : Option Target) : CardKind → Bool
  | .spell e => e.targetOk false s t
  | .minion spec => decide (s.me.board.length < maxBoard) && Effect.battlecryOk spec.battlecry s t
  | .weapon spec => Effect.battlecryOk spec.battlecry s t
  | .secret x => t.isNone && s.me.canAddSecret x
  | _ => false

def okKind : CardKind → Bool
  | .minion m => decide (m.printedAtk ≤ m.atk) && decide (m.printedHp ≤ m.hp) && decide (0 < m.printedHp)
  | _ => true

theorem battlecry_is {b : Option Effect} {s : State} {t : Option Target} (h : Effect.battlecryOk b s t = true) :
    b = none ∨ ∃ e τ, b = some e ∧ τ ∈ Abs.effT e ∧ Is t τ := by
  cases b with
  | none => exact .inl rfl
  | some e => obtain ⟨τ, h₁, h₂⟩ := targetOk_is (e := e) h; exact .inr ⟨e, τ, rfl, h₁, h₂⟩

theorem Settled.resolve {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : Main p a) {name : String}
    {k : CardKind} (hk : okKind k = true) {s₀ : State} (hb : s₀.me.board.length = s.me.board.length) {t : Option Target}
    (hok : kindOk s₀ t k = true) (ov i : Nat) (hT : ∀ b ∈ a.playKind name k, b.T < 1000) :
    ∃ b ∈ a.playKind name k, Run K p (s.resolveCard name k t ov i) b := by
  have run : Run K p s a := ⟨0, h.mid⟩
  cases k with
  | spell e =>
    obtain ⟨τ, h₁, h₂⟩ := targetOk_is (e := e) hok
    have hm : a.cast (Abs.eff a.sd τ e) ∈ a.playKind name (.spell e) := List.mem_map.mpr ⟨τ, h₁, rfl⟩
    refine ⟨_, hm, ?_⟩
    refine run.cast (B := fun x => ((e.boost s.me.spellDamage).apply t x).owe ov) (A := Abs.eff a.sd τ e) fun x hx => ?_
    exact (hx.eff (spellDamage_le h.mid) h₂ e (Nat.lt_of_le_of_lt (ticks_T _ _) (hT _ hm))).owe ov
  | secret x =>
    have hm : a.cast id ∈ a.playKind name (.secret x) := List.mem_singleton.mpr rfl
    refine ⟨_, hm, ?_⟩
    exact run.cast (B := fun y => ({ y with me := { y.me with dormant := y.me.dormant ++ [x] } }).owe ov) (A := id)
      fun y hy => (hy.dormant _).owe ov
  | minion m =>
    simp only [kindOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [okKind, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hl : s.me.board.length < 7 := by rw [← hb]; exact hok.1
    rcases battlecry_is hok.2 with e₀ | ⟨e, τ, e₀, h₁, h₂⟩
    · have hm : Abs.ticks (a.arrive fun r => rate a.phase r (Minion.ofSpec name m)).Q
          (a.arrive fun r => rate a.phase r (Minion.ofSpec name m)) ∈ a.playKind name (.minion m) := by
        simp only [Abs.playKind, e₀]; exact List.mem_singleton.mpr rfl
      exact ⟨_, hm, h.minion hp ⟨hk.1.1, hk.1.2, hk.2⟩ hl i ov t _ rfl _ (.inl ⟨e₀, rfl⟩) (hT _ hm)⟩
    · have hm : Abs.ticks (a.arrive fun r => rate a.phase r (Minion.ofSpec name m)).Q
          (Abs.eff 0 τ e (a.arrive fun r => rate a.phase r (Minion.ofSpec name m))) ∈ a.playKind name (.minion m) := by
        simp only [Abs.playKind, e₀]; exact List.mem_map.mpr ⟨τ, h₁, rfl⟩
      exact ⟨_, hm, h.minion hp ⟨hk.1.1, hk.1.2, hk.2⟩ hl i ov t _ rfl _ (.inr ⟨e, τ, e₀, h₂, rfl⟩) (hT _ hm)⟩
  | weapon w =>
    rcases battlecry_is hok with e₀ | ⟨e, τ, e₀, h₁, h₂⟩
    · have hm : a.equip (Weapon.ofSpec name w) ∈ a.playKind name (.weapon w) := by
        simp only [Abs.playKind, e₀]; exact List.mem_singleton.mpr rfl
      exact ⟨_, hm, run.weapon hp i ov t a (.inl ⟨e₀, rfl⟩) (hT _ hm)⟩
    · have hm : (Abs.eff 0 τ e a).equip (Weapon.ofSpec name w) ∈ a.playKind name (.weapon w) := by
        simp only [Abs.playKind, e₀]; exact List.mem_map.mpr ⟨τ, h₁, rfl⟩
      exact ⟨_, hm, run.weapon hp i ov t _ (.inr ⟨e, τ, e₀, h₂, rfl⟩) (hT _ hm)⟩
  | _ => cases hok

/-! ## 打出一张牌 -/

theorem okKind_of {K : Kit} (hK : K.Ok) {c : Card} (hc : c = coin ∨ c ∈ K.pool) : ∀ k ∈ Abs.kinds c.kind, okKind k = true := by
  intro k hk
  rcases hc with rfl | hc
  · rw [List.mem_singleton.mp hk]; rfl
  · have := hK c hc
    simp only [okCard, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 k hk
    cases k <;> exact this

/-- 打出一张牌（先不管发现）：概括走 `Abs.play` 里的某一种可能 -/
theorem Settled.playAs {K : Kit} (hK : K.Ok) {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : Main p a) {i : Nat}
    {c : Card} (hc : s.me.hand[i]? = some c) {t : Option Target} {ch : Bool} (hok : s.canPlayAs c t ch = true) (j : Nat) :
    ∃ b₀, a.k ≠ 0 ∧ a.costOf c ≤ a.mana ∧
      Abs.useLim K.lim { a with k := a.k - 1, mana := a.mana - a.costOf c } c = some b₀ ∧
      ((∀ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), b.T < 1000) →
        ∃ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), Settled K p (s.playAs i c t ch j) b) := by
  have hok : (decide (s.me.costOf c ≤ s.me.avail) && (!ch || c.kind.isChoose) && kindOk s t (s.kindOf c ch)) = true := by
    rw [← hok]; unfold State.canPlayAs kindOk
    congr 1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h₁, h₂, b₀, h₃, h₄⟩ := h.spend hK hc hok.1.1
  refine ⟨b₀, h₁, h₂, h₃, fun hT => ?_⟩
  have hmem : s.kindOf c ch ∈ Abs.kinds c.kind := select_kinds _ _ _
  have hkind := okKind_of hK (h.mid.env.cards c (List.mem_append.mpr (.inl (List.mem_of_getElem? hc)))) _ hmem
  have hp' : Main p b₀ := hp.congr (h₄.mid.sta.two.trans h.mid.sta.two.symm)
  obtain ⟨b, hb, hr⟩ := h₄.resolve (name := c.name) hp' hkind (s₀ := s) rfl hok.2 c.overload j
    fun b hb => hT b (List.mem_flatMap.mpr ⟨_, hmem, hb⟩)
  refine ⟨b, List.mem_flatMap.mpr ⟨_, hmem, hb⟩, ?_⟩
  unfold State.playAs
  rw [afterPlay_nil hr.sec]
  exact hr.settle

/-- 随机打出 `n` 发飞弹的法术（`d`：真正的法术伤害，不超过估计） -/
theorem Settled.missiles {K : Kit} {p : Phase} {s : State} {b : Abs} (h : Settled K p s b) (ov : Nat) {n d : Nat} (hd : d ≤ b.sd)
    (x : Rat × State) (hx : x ∈ (s.owe ov).beforeSpell.missiles (n + d)) :
    Settled K p x.2.afterSpell.afterPlay.settle (b.cast fun a => { a with T := a.T + (n + a.sd) }) := by
  obtain ⟨hot, r₀⟩ : Run K p (s.owe ov) b := Run.owe ⟨0, h.mid⟩ _
  have r₁ : Run K p (s.owe ov).beforeSpell { b with T := b.T + b.gC } := ⟨hot, r₀.beforeSpell⟩
  obtain ⟨hot, r₂⟩ := r₁.missiles (n + d) x hx
  have r₃ : Run K p x.2 { b with T := b.T + b.gC + (n + b.sd) } :=
    ⟨hot, r₂.raiseT (T := b.T + b.gC + (n + b.sd)) (by dsimp only; omega)⟩
  have r₄ := r₃.afterSpell
  rw [afterPlay_nil r₄.sec]
  exact r₄.settle

theorem playRandom_some {s : State} {x : Action} {d : Dist State} (hd : s.playRandom x = some d) :
    ∃ (i : Nat) (c : Card) (n : Nat), s.me.hand[i]? = some c ∧ c.kind = .randomSpell (.missiles n) ∧ s.me.costOf c ≤ s.me.avail ∧
      d = (match (s.spend i c).counterspell with
        | some s' => Dist.pure s'.afterPlay.settle
        | none => Dist.mapOut (fun x => x.afterSpell.afterPlay.settle)
            (((s.spend i c).owe c.overload).beforeSpell.missiles (n + s.me.spellDamage))) := by
  unfold State.playRandom at hd
  split at hd
  · rename_i i
    split at hd
    · contradiction
    · rename_i c hc
      split at hd
      · rename_i r hr
        split at hd
        · contradiction
        · rename_i hl
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not] at hl
          cases r with
          | missiles n => exact ⟨i, c, n, hc, hr, hl.2, (Option.some.inj hd).symm⟩
      · contradiction
  · contradiction

/-- 打出一张随机法术 -/
theorem Settled.playRandom {K : Kit} (hK : K.Ok) {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) {x : Action}
    {d : Dist State} (hd : s.playRandom x = some d) :
    ∃ (i : Nat) (c : Card) (b₀ : Abs), s.me.hand[i]? = some c ∧ a.k ≠ 0 ∧ a.costOf c ≤ a.mana ∧
      Abs.useLim K.lim { a with k := a.k - 1, mana := a.mana - a.costOf c } c = some b₀ ∧
      ∀ y ∈ d, ∃ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), Settled K p y.2 b := by
  obtain ⟨i, c, n, hc, hr, hl, rfl⟩ := playRandom_some hd
  obtain ⟨h₁, h₂, b₀, h₃, h₄⟩ := h.spend hK hc hl
  refine ⟨i, c, b₀, hc, h₁, h₂, h₃, fun y hy => ?_⟩
  rw [counterspell_nil h₄.mid.env.oSec.1] at hy
  obtain ⟨x, hx, e⟩ := Dist.mem_mapOut hy
  have e : x.2.afterSpell.afterPlay.settle = y.2 := by rw [e]
  have hd : s.me.spellDamage ≤ b₀.sd := spellDamage_le (s := s.spend i c) h₄.mid
  refine ⟨b₀.cast fun a => { a with T := a.T + (n + a.sd) }, List.mem_flatMap.mpr ⟨.randomSpell (.missiles n), ?_, ?_⟩, ?_⟩
  · rw [hr]; exact List.mem_singleton.mpr rfl
  · exact List.mem_singleton.mpr rfl
  · exact e ▸ h₄.missiles (n := n) (d := s.me.spellDamage) c.overload hd x hx

/-! ## 发现 -/

theorem mem_subsets {α : Type} : ∀ (k : Nat) (l o : List α), o ∈ subsets k l → ∀ x ∈ o, x ∈ l := by
  intro k l
  induction l generalizing k with
  | nil =>
    intro o ho x hx
    cases k with
    | zero => rw [subsets, List.mem_singleton] at ho; subst ho; cases hx
    | succ k => rw [subsets] at ho; cases ho
  | cons y ys ih =>
    intro o ho x hx
    cases k with
    | zero => rw [subsets, List.mem_singleton] at ho; subst ho; cases hx
    | succ k =>
      rw [subsets] at ho
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih k o' ho' x hx)
      · exact List.mem_cons_of_mem _ (ih (k + 1) o ho x hx)

theorem mem_offers {α : Type} {cs : List α} {y : Rat × List α} (h : y ∈ Dist.offers cs) : ∀ x ∈ y.2, x ∈ cs := by
  unfold Dist.offers at h
  split at h
  · rw [Dist.mem_pure h]; exact fun _ h => h
  · rename_i o os e
    have := (Dist.mem_uniform h).2
    rw [← e] at this
    exact mem_subsets 3 cs _ this

theorem mem_candidates {s : State} {d : Discover} {x : Card} (h : x ∈ s.discoverCandidates d) :
    d.filter.ok x = true ∧ match d.source with
      | .pool => x ∈ s.me.pool ∧ x.discover.isNone = true
      | .deck => x ∈ s.me.deck
      | .deckCopy => x ∈ s.me.deck ∧ x.discover.isNone = true := by
  unfold State.discoverCandidates at h
  cases hs : d.source <;> rw [hs] at h <;> simp only [List.mem_eraseDups, List.mem_filter] at h
  · exact ⟨h.1.2, h.1.1, h.2⟩
  · exact ⟨h.2, h.1⟩
  · exact ⟨h.1.2, h.1.1, h.2⟩

theorem cnt_append (l₁ l₂ : List Card) (n : String) : cnt (l₁ ++ l₂) n = cnt l₁ n + cnt l₂ n := List.countP_append

theorem cnt_one (c : Card) (n : String) : cnt [c] n = if c.name = n then 1 else 0 := by simp [cnt, List.countP_cons]

theorem cnt_deck_erase (l : List Card) (c : Card) (n : String) (h : c ∈ l) :
    cnt (l.erase c) n + (if c.name = n then 1 else 0) = cnt l n := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases e : x = c
    · subst e
      simp [cnt, List.countP_cons]
    · rw [ite_eq_right (by simpa using e)]
      have := ih ((List.mem_cons.mp h).resolve_left fun h => e h.symm)
      simp only [cnt, List.countP_cons] at this ⊢
      omega

/-- 选了一张发现的牌：手牌、牌库换成 `H`、`D` -/
theorem Settled.gain {K : Kit} {p : Phase} {s : State} {b : Abs} (h : Settled K p s b) {H D : List Card} {c1 c2 u : Nat}
    (hH : H.length ≤ s.me.hand.length + 1) (hc : ∀ x ∈ H ++ D, x = coin ∨ x ∈ K.pool) (hD : ∀ x ∈ D, x ∈ K.pool)
    (h₀ : cnt (H ++ D) coinName ≤ b.c0) (h₁ : K.lim.l1 = "" ∨ cnt (H ++ D) K.lim.l1 ≤ c1)
    (h₂ : K.lim.l2 = "" ∨ cnt (H ++ D) K.lim.l2 ≤ c2) (hu : u ≠ 0 ∨ (u = b.hurt ∧ D = s.me.deck)) :
    Settled K p { s with me := { s.me with hand := H, deck := D } } { b with k := b.k + 1, c1, c2, hurt := u } := by
  obtain ⟨m, cm⟩ := h
  refine ⟨?_, ⟨cm.dmg, cm.heal, cm.fresh, cm.oDmg, cm.oFresh⟩⟩
  have hu' : u = 0 → b.hurt = 0 := fun h => by rcases hu with hu | hu <;> omega
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩, env⟩ := m
  refine ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, fun h0 => a₇ (hu' h0), a₈, ?_, b₁, b₂⟩, ⟨n₁, ?_, n₃, n₄, n₅, n₆, n₇⟩, ?_⟩
  · show b.bite = 0 ∨ u ≠ 0
    rcases a₉ with h | h
    · exact .inl h
    · exact .inr fun h0 => h (hu' h0)
  · show H.length + val p s.me.board zero .kap + owedK p s.me.board
      + 0 * (val p s.me.board zero .dD * val p s.me.board zero .px) ≤ b.k + 1
    omega
  · exact { env with
      cards := hc, deck := hD, c0 := h₀, c1 := h₁, c2 := h₂
      hurt := fun h0 => by
        rcases hu with hu | hu
        · exact absurd h0 hu
        · obtain ⟨h₁, h₂⟩ := env.hurt (hu' h0)
          exact ⟨h₁, fun hf => by show D ≠ []; rw [hu.2]; exact h₂ hf⟩ }

theorem Settled.discover {K : Kit} (hK : K.Ok) {p : Phase} {s : State} {b : Abs} (h : Settled K p s b) (d : Discover)
    {y : Rat × List State} (hy : y ∈ s.discover d) {s' : State} (hs : s' ∈ y.2) :
    Settled K p s' (Abs.disc K.lim K.pool b d) := by
  have env := h.mid.env
  have hm := h.mid
  unfold Abs.disc
  dsimp only
  generalize e₁ : (if d.source ≠ .deck ∧ (K.pool.any fun c => c.name == K.lim.l1 && d.filter.ok c && c.discover.isNone) = true
    then 1 else 0) = z₁
  generalize e₂ : (if d.source ≠ .deck ∧ (K.pool.any fun c => c.name == K.lim.l2 && d.filter.ok c && c.discover.isNone) = true
    then 1 else 0) = z₂
  have base : ∀ (H D : List Card), H.length ≤ s.me.hand.length + 1 → (∀ x ∈ H ++ D, x = coin ∨ x ∈ K.pool) → (∀ x ∈ D, x ∈ K.pool) →
      cnt (H ++ D) coinName ≤ cnt (s.me.hand ++ s.me.deck) coinName →
      (K.lim.l1 ≠ "" → cnt (H ++ D) K.lim.l1 ≤ cnt (s.me.hand ++ s.me.deck) K.lim.l1 + z₁) →
      (K.lim.l2 ≠ "" → cnt (H ++ D) K.lim.l2 ≤ cnt (s.me.hand ++ s.me.deck) K.lim.l2 + z₂) →
      (d.source = .deck ∨ D = s.me.deck) →
      Settled K p { s with me := { s.me with hand := H, deck := D } }
        { b with k := b.k + 1, c1 := b.c1 + z₁, c2 := b.c2 + z₂, hurt := if d.source = .deck then 1 else b.hurt } := by
    intro H D hH hc hD g₀ g₁ g₂ hs
    refine h.gain hH hc hD (Nat.le_trans g₀ env.c0) ?_ ?_ ?_
    · by_cases e : K.lim.l1 = ""
      · exact .inl e
      · have := g₁ e; have := env.c1.resolve_left e; exact .inr (by omega)
    · by_cases e : K.lim.l2 = ""
      · exact .inl e
      · have := g₂ e; have := env.c2.resolve_left e; exact .inr (by omega)
    · by_cases e : d.source = .deck
      · rw [ite_eq_left e]; exact .inl (by simp)
      · rw [ite_eq_right e]; exact .inr ⟨rfl, hs.resolve_left e⟩
  have same : Settled K p s { b with k := b.k + 1, c1 := b.c1 + z₁, c2 := b.c2 + z₂, hurt := if d.source = .deck then 1 else b.hurt } :=
    base s.me.hand s.me.deck (Nat.le_succ _) env.cards env.deck (Nat.le_refl _) (fun _ => Nat.le_add_right _ _)
      (fun _ => Nat.le_add_right _ _) (.inr rfl)
  unfold State.discover at hy
  split at hy
  · rw [Dist.mem_pure hy] at hs
    rw [List.mem_singleton.mp hs]; exact same
  · rename_i c cs hcs
    obtain ⟨o, ho, rfl⟩ := Dist.mem_mapOut hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    have hx := mem_offers ho x hx
    rw [← hcs] at hx
    obtain ⟨hf, hx⟩ := mem_candidates hx
    -- 加进手牌的一张牌 `x`
    have add : d.source ≠ .deck → x ∈ K.pool → x.discover.isNone = true →
        Settled K p { s with me := { s.me with hand := s.me.hand ++ [x], deck := s.me.deck } }
          { b with k := b.k + 1, c1 := b.c1 + z₁, c2 := b.c2 + z₂, hurt := if d.source = .deck then 1 else b.hurt } := by
      intro hd hp hn
      have cn : ∀ n, cnt (s.me.hand ++ [x] ++ s.me.deck) n = cnt (s.me.hand ++ s.me.deck) n + if x.name = n then 1 else 0 := fun n => by
        rw [cnt_append, cnt_append, cnt_append, cnt_one]; omega
      have has : ∀ n, x.name = n → (K.pool.any fun c => c.name == n && d.filter.ok c && c.discover.isNone) = true := fun n e =>
        List.any_eq_true.mpr ⟨x, hp, by simp [e, hf, hn]⟩
      refine base _ _ (by simp) (fun z hz => ?_) env.deck ?_ (fun _ => ?_) (fun _ => ?_) (.inr rfl)
      · rcases List.mem_append.mp hz with hz | hz
        · rcases List.mem_append.mp hz with hz | hz
          · exact env.cards z (List.mem_append.mpr (.inl hz))
          · rw [List.mem_singleton.mp hz]; exact .inr hp
        · exact env.cards z (List.mem_append.mpr (.inr hz))
      · rw [cn, ite_eq_right (hK.name hp).2]; exact Nat.le_refl _
      · rw [cn]
        by_cases e : x.name = K.lim.l1
        · rw [ite_eq_left e, ← e₁, ite_eq_left ⟨hd, has _ e⟩]; exact Nat.le_refl _
        · rw [ite_eq_right e]; omega
      · rw [cn]
        by_cases e : x.name = K.lim.l2
        · rw [ite_eq_left e, ← e₂, ite_eq_left ⟨hd, has _ e⟩]; exact Nat.le_refl _
        · rw [ite_eq_right e]; omega
    show Settled K p { s with me := s.me.gain d.source x } _
    unfold Player.gain
    cases hd : d.source with
    | pool =>
      rw [hd] at hx add same
      dsimp only
      split
      · exact add (by simp) (env.pool x hx.1) hx.2
      · exact same
    | deckCopy =>
      rw [hd] at hx add same
      dsimp only
      split
      · exact add (by simp) (env.deck x hx.1) hx.2
      · exact same
    | deck =>
      rw [hd] at hx base same
      dsimp only at hx ⊢
      rw [ite_eq_left hx]
      have ce := cnt_deck_erase s.me.deck x
      have sub : ∀ z ∈ s.me.deck.erase x, z ∈ s.me.deck := fun z hz => List.mem_of_mem_erase hz
      by_cases hl : s.me.hand.length < maxHand
      · rw [ite_eq_left hl]
        have cn : ∀ n, cnt (s.me.hand ++ [x] ++ s.me.deck.erase x) n = cnt (s.me.hand ++ s.me.deck) n := fun n => by
          have := ce n hx
          rw [cnt_append, cnt_append, cnt_append, cnt_one]; omega
        refine base _ _ (by simp) (fun z hz => ?_) (fun z hz => env.deck z (sub z hz)) ?_ (fun _ => ?_) (fun _ => ?_) (.inl rfl)
        · rcases List.mem_append.mp hz with hz | hz
          · rcases List.mem_append.mp hz with hz | hz
            · exact env.cards z (List.mem_append.mpr (.inl hz))
            · rw [List.mem_singleton.mp hz]; exact .inr (env.deck x hx)
          · exact .inr (env.deck z (sub z hz))
        · rw [cn]; exact Nat.le_refl _
        · rw [cn]; exact Nat.le_add_right _ _
        · rw [cn]; exact Nat.le_add_right _ _
      · rw [ite_eq_right hl]
        have cn : ∀ n, cnt (s.me.hand ++ s.me.deck.erase x) n ≤ cnt (s.me.hand ++ s.me.deck) n := fun n => by
          have := ce n hx
          rw [cnt_append, cnt_append]; omega
        refine base _ _ (Nat.le_succ _) (fun z hz => ?_) (fun z hz => env.deck z (sub z hz)) (cn _) (fun _ => ?_) (fun _ => ?_)
          (.inl rfl)
        · rcases List.mem_append.mp hz with hz | hz
          · exact env.cards z (List.mem_append.mpr (.inl hz))
          · exact .inr (env.deck z (sub z hz))
        · exact Nat.le_trans (cn _) (Nat.le_add_right _ _)
        · exact Nat.le_trans (cn _) (Nat.le_add_right _ _)

/-! ## 英雄技能 -/

theorem Settled.power {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : Main p a) {t : Option Target}
    {x : State} (hx : s.heroPower t = some x) (hT : ∀ b ∈ a.power K.power, b.T < 1000) :
    ∃ b ∈ a.power K.power, Run K p x b := by
  obtain ⟨hp', h₁, h₂, rfl⟩ := State.heroPower_some hx
  have env := h.mid.env
  rw [env.power] at h₁
  simp only [State.heroPowerOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h₂
  have hma := env.mana
  revert hT
  rw [h₁]
  simp only [Abs.power]
  rw [ite_eq_right (show ¬ a.mana < hp'.cost by omega)]
  intro hT
  have r₀ : Run K p { s with me := { s.me.pay hp'.cost with heroPowerUsed := true } } { a with mana := a.mana - hp'.cost } := by
    refine ⟨0, h.mid.side (s' := { s with me := { s.me.pay hp'.cost with heroPowerUsed := true } }) (g' := zero) (T := a.T)
      (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana - hp'.cost) (x := 0) rfl (fun _ => Nat.le_refl _) id id
      h.mid.sta.both ?_ rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
    have hm : (s.me.pay hp'.cost).avail ≤ a.mana - hp'.cost := by rw [pay_avail]; omega
    exact { env with mana := hm }
  have hp₀ : Main p { a with mana := a.mana - hp'.cost } := hp.congr rfl
  have fin : ∀ (s₁ : State) (b : Abs), Run K p s₁ b →
      (∀ c ∈ (match hp'.effect with | some e => (Abs.effT e).map fun t => Abs.eff 0 t e b | none => [b]), c.T < 1000) →
      ∃ c ∈ (match hp'.effect with | some e => (Abs.effT e).map fun t => Abs.eff 0 t e b | none => [b]),
        Run K p (Effect.applyOpt hp'.effect t s₁) c := by
    intro s₁ b r hT
    cases he : hp'.effect with
    | none => exact ⟨b, List.mem_singleton.mpr rfl, r⟩
    | some e =>
      rw [he] at hT h₂
      obtain ⟨τ, k₁, k₂⟩ := targetOk_is (e := e) h₂.2
      have hm : Abs.eff 0 τ e b ∈ (Abs.effT e).map fun t => Abs.eff 0 t e b := List.mem_map.mpr ⟨τ, k₁, rfl⟩
      refine ⟨_, hm, ?_⟩
      have := r.eff (k := 0) (b := 0) (Nat.le_refl _) k₂ e (hT _ hm)
      rwa [Effect.boost_zero] at this
  unfold State.useHeroPower
  cases hq : hp'.equip with
  | none => rw [hq] at hT; exact fin _ _ r₀ hT
  | some w =>
    rw [hq] at hT
    refine fin _ _ (r₀.equip hp₀ w ?_) hT
    -- 换上武器之后的估计不超过最后的估计
    dsimp only at hT
    cases he : hp'.effect with
    | none => rw [he] at hT; exact hT _ (List.mem_singleton.mpr rfl)
    | some e =>
      rw [he] at hT h₂
      obtain ⟨τ, k₁, -⟩ := targetOk_is (e := e) h₂.2
      exact Nat.lt_of_le_of_lt (eff_T 0 τ e _) (hT _ (List.mem_map.mpr ⟨τ, k₁, rfl⟩))

end Hearthstone.EarlyKill

import Hearthstone.EarlyKill.Turn
import Hearthstone.EarlyKill.Play

/-! # 总定理：清单封闭，伤害就到不了 30（第 20 条） -/

namespace Hearthstone.EarlyKill

/-! ## 更坏的估计也盖得住 -/

/-- `Abs.le` 拆开 -/
structure LE' (a b : Abs) : Prop where
  two : a.two = b.two
  T : a.T ≤ b.T
  mana : a.mana ≤ b.mana
  k : a.k ≤ b.k
  c0 : a.c0 ≤ b.c0
  c1 : a.c1 ≤ b.c1
  c2 : a.c2 ≤ b.c2
  sn : a.sn ≤ b.sn
  sr : a.sr ≤ b.sr
  sf : a.sf ≤ b.sf
  hl : a.hl ≤ b.hl
  au : a.au ≤ b.au
  sd : a.sd ≤ b.sd
  gC : a.gC ≤ b.gC
  gF : a.gF ≤ b.gF
  gD : a.gD ≤ b.gD
  gS : a.gS ≤ b.gS
  dD : a.dD ≤ b.dD
  ph : a.ph ≤ b.ph
  px : a.px ≤ b.px
  d : a.d ≤ b.d
  P : a.P ≤ b.P
  Q : a.Q ≤ b.Q
  n : a.n ≤ b.n ∨ 20 ≤ b.n
  X : a.X ≤ b.X
  un : a.un ≤ b.un
  uf : a.uf ≤ b.uf
  hurt : a.hurt ≤ b.hurt
  bite : a.bite ≤ b.bite
  wd : a.wd ≤ b.wd

theorem Abs.le_spec {a b : Abs} (h : a.le b = true) : LE' a b := by
  simp only [Abs.le, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, i₁⟩, i₂⟩, i₃⟩, i₄⟩, i₅⟩, i₆⟩, i₇⟩, i₈⟩, i₉⟩, j₁⟩, j₂⟩, j₃⟩, j₄⟩, j₅⟩, j₆⟩, j₇⟩, j₈⟩, j₉⟩, k₁⟩, k₂⟩, k₃⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, j₉, k₁, k₂, k₃⟩

theorem Settled.le {K : Kit} {p : Phase} {s : State} {a b : Abs} (h : Settled K p s a) (l : LE' a b)
    (both : b.bite = 0 ∨ b.hurt ≠ 0) : Settled K p s b := by
  obtain ⟨⟨sta, num, env⟩, calm⟩ := h
  have hu : b.hurt = 0 → a.hurt = 0 := fun h => by have := l.hurt; omega
  have hb : b.bite = 0 → a.bite = 0 := fun h => by have := l.bite; omega
  refine ⟨⟨⟨l.two.symm.trans sta.two, fun r hr => ?_, fun m hm => Nat.le_trans (sta.un m hm) l.un,
    fun m hm => Nat.le_trans (sta.uf m hm) l.uf, fun h => Nat.lt_of_lt_of_le (sta.uf1 h) l.uf, sta.bad, fun h => sta.hurt (hu h),
    fun h => sta.bite (hb h), both, sta.imp, sta.sane⟩,
    ⟨Nat.le_trans num.T l.T, Nat.le_trans num.k l.k, Nat.le_trans num.ph l.ph, ?_, Nat.le_trans num.X l.X, .inl rfl, num.cold⟩,
    { env with
      oBoard := fun m hm => ⟨(env.oBoard m hm).1, fun h => (env.oBoard m hm).2 (hb h)⟩
      mana := Nat.le_trans env.mana l.mana
      c0 := Nat.le_trans env.c0 l.c0
      c1 := env.c1.imp id fun h => Nat.le_trans h l.c1
      c2 := env.c2.imp id fun h => Nat.le_trans h l.c2
      hurt := fun h => env.hurt (hu h)
      weapon := fun w hw => ⟨(env.weapon w hw).1, (env.weapon w hw).2.imp id fun ⟨h₁, h₂⟩ => ⟨by have := l.wd; omega, h₂⟩⟩ }⟩, calm⟩
  · refine Nat.le_trans (sta.rt r hr) ?_
    cases r <;> first
      | (cases hr; done)
      | exact l.sn | exact l.sr | exact l.sf | exact l.hl | exact l.au | exact l.sd | exact l.gC | exact l.gF
      | exact l.gD | exact l.gS | exact l.dD | exact l.px | exact l.d | exact l.P | exact l.Q
  · rcases l.n with q | q
    · rcases num.n with h | h
      · exact .inl (Nat.le_trans h q)
      · exact .inr (Nat.le_trans h q)
    · exact .inl q

/-! ## 走一步 -/

/-- 打出手里的一张牌、用英雄技能、攻击：概括出来的局面可能变成什么 -/
def succs (K : Kit) (a : Abs) : List Abs :=
  (coin :: K.pool).flatMap (a.play K.lim K.pool) ++ a.power K.power ++ a.attacks

/-- 引擎的一步（可能带随机、发现）：从 `s` 可能走到 `s'` -/
def Move (s s' : State) : Prop := ∃ x d, s.stepR x = some d ∧ ∃ y ∈ d, s' ∈ y.2

/-- 一个回合里走任意多步 -/
inductive Moves : State → State → Prop
  | refl (s : State) : Moves s s
  | step {s₁ s₂ s₃ : State} : Moves s₁ s₂ → Move s₂ s₃ → Moves s₁ s₃

theorem disc_T (l : Lim) (pool : List Card) (a : Abs) (d : Discover) : (Abs.disc l pool a d).T = a.T := rfl

theorem play_mem {K : Kit} {a : Abs} {c : Card} (hc : c = coin ∨ c ∈ K.pool) {b₀ : Abs} (h₁ : a.k ≠ 0) (h₂ : a.costOf c ≤ a.mana)
    (h₃ : Abs.useLim K.lim { a with k := a.k - 1, mana := a.mana - a.costOf c } c = some b₀) :
    (∀ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), ∃ b' ∈ succs K a, b'.T = b.T) ∧
    (c.discover = none → ∀ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), b ∈ succs K a) ∧
    (∀ d, c.discover = some d → ∀ b ∈ (Abs.kinds c.kind).flatMap (b₀.playKind c.name), Abs.disc K.lim K.pool b d ∈ succs K a) := by
  have hp : a.play K.lim K.pool c = match c.discover with
      | none => (Abs.kinds c.kind).flatMap (b₀.playKind c.name)
      | some d => ((Abs.kinds c.kind).flatMap (b₀.playKind c.name)).map (Abs.disc K.lim K.pool · d) := by
    unfold Abs.play
    rw [ite_eq_right (by simp; exact ⟨h₁, h₂⟩), h₃]
    rfl
  have mem : ∀ b ∈ a.play K.lim K.pool c, b ∈ succs K a := fun b hb =>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨c, by rcases hc with rfl | hc <;> simp_all, hb⟩))))
  refine ⟨fun b hb => ?_, fun h b hb => mem b (by rw [hp, h]; exact hb), fun d h b hb => mem _ (by rw [hp, h]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)⟩
  cases hd : c.discover with
  | none => exact ⟨b, mem b (by rw [hp, hd]; exact hb), rfl⟩
  | some d => exact ⟨_, mem _ (by rw [hp, hd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩), disc_T _ _ b d⟩

/-- 打出会发现的牌却没有发现（随机法术）：手牌只会比估计的少 -/
theorem Settled.drop {K : Kit} {p : Phase} {s : State} {b : Abs} (h : Settled K p s b) (d : Discover) :
    Settled K p s (Abs.disc K.lim K.pool b d) := by
  have env := h.mid.env
  unfold Abs.disc
  dsimp only
  refine h.gain (H := s.me.hand) (D := s.me.deck) (Nat.le_succ _) env.cards env.deck env.c0
    (env.c1.imp id fun h => Nat.le_trans h (Nat.le_add_right _ _)) (env.c2.imp id fun h => Nat.le_trans h (Nat.le_add_right _ _)) ?_
  by_cases e : d.source = .deck
  · rw [ite_eq_left e]; exact .inl (by simp)
  · rw [ite_eq_right e]; exact .inr ⟨rfl, rfl⟩

/-- 引擎走一步，概括出来的局面原地不动，或者走到 `succs` 里的某一个 -/
theorem Settled.move {K : Kit} (hK : K.Ok) {p : Phase} {s s' : State} {a : Abs} (h : Settled K p s a) (hp : Main p a)
    (hT : ∀ b ∈ succs K a, b.T < 1000) (m : Move s s') :
    ∃ p' b, (b = a ∨ b ∈ succs K a) ∧ p'.fut = p.fut ∧ p'.now = true ∧ p'.ends = p.ends ∧ p'.hero ≤ p.hero ∧ Settled K p' s' b := by
  have cardOf : ∀ {i : Nat} {c : Card}, s.me.hand[i]? = some c → c = coin ∨ c ∈ K.pool := fun hc =>
    h.mid.env.cards _ (List.mem_append.mpr (.inl (List.mem_of_getElem? hc)))
  have stay : ∀ {b s'}, (b = a ∨ b ∈ succs K a) → Settled K p s' b → ∃ p' b, (b = a ∨ b ∈ succs K a) ∧ p'.fut = p.fut ∧
      p'.now = true ∧ p'.ends = p.ends ∧ p'.hero ≤ p.hero ∧ Settled K p' s' b := fun hb h =>
    ⟨p, _, hb, rfl, hp.now, rfl, Nat.le_refl _, h⟩
  have atk : ∀ b, b = a ∨ b ∈ a.attacks → b = a ∨ b ∈ succs K a := fun b hb => hb.imp id fun h => List.mem_append.mpr (.inr h)
  obtain ⟨x, d, hx, y, hy, hs⟩ := m
  unfold State.stepR at hx
  cases h₁ : s.step x with
  | some s₁ =>
    rw [h₁] at hx
    obtain rfl := Option.some.inj hx
    rw [Dist.mem_pure hy] at hs
    obtain rfl := List.mem_singleton.mp hs
    clear hx hy hs
    unfold State.step at h₁
    split at h₁
    · cases h₁
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h₁
      clear h₁
      cases x with
      | play i t ch sl =>
        obtain ⟨c, hc, hok, -, rfl⟩ := State.play_some hz
        unfold State.canPlay at hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨b₀, k₁, k₂, k₃, k₄⟩ := h.playAs hK hp hc hok.2 (s.slotPos sl)
        obtain ⟨q₁, q₂, -⟩ := play_mem (cardOf hc) k₁ k₂ k₃
        obtain ⟨b, hb, hr⟩ := k₄ fun b hb => by obtain ⟨b', hb', e⟩ := q₁ b hb; rw [← e]; exact hT b' hb'
        exact stay (.inr (q₂ (Option.isNone_iff_eq_none.mp hok.1) b hb)) hr
      | attack i d =>
        obtain ⟨b, hb, hr⟩ := h.attack hp.now hz
        exact stay (atk b hb) hr.settle
      | heroAttack d =>
        obtain ⟨b, hb, hr⟩ := h.heroAttack hp.now hz
        exact ⟨p.hit, b, atk b hb, rfl, hp.now, rfl, Nat.sub_le _ _, hr.settle⟩
      | heroPower t =>
        have mem : ∀ b ∈ a.power K.power, b ∈ succs K a := fun b hb => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hb)))
        obtain ⟨b, hb, hr⟩ := h.power hp hz fun b hb => hT b (mem b hb)
        exact stay (.inr (mem b hb)) hr.settle
  | none =>
    rw [h₁] at hx
    dsimp only at hx
    cases h₂ : s.playRandom x with
    | some e =>
      rw [h₂] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨z, hz, rfl⟩ := Dist.mem_mapOut hy
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨i, c, b₀, hc, k₁, k₂, k₃, k₄⟩ := h.playRandom hK h₂
      obtain ⟨b, hb, hr⟩ := k₄ z hz
      obtain ⟨-, q₂, q₃⟩ := play_mem (cardOf hc) k₁ k₂ k₃
      -- 随机法术不带发现
      cases hd : c.discover with
      | none => exact stay (.inr (q₂ hd b hb)) hr
      | some d' =>
        have := q₃ d' hd b hb
        exact stay (.inr this) (hr.drop d')
    | none =>
      rw [h₂] at hx
      obtain ⟨i, t, ch, sl, c, dsc, rfl, hc, hd, hx⟩ := State.playDiscover_some hx
      unfold State.discoverPlay at hx
      split at hx
      · cases hx
      · rename_i g₁
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at g₁
        have hok : s.canPlayAs c t ch = true := g₁.1.2
        obtain ⟨b₀, k₁, k₂, k₃, k₄⟩ := h.playAs hK hp hc hok (s.slotPos sl)
        obtain ⟨q₁, -, q₃⟩ := play_mem (cardOf hc) k₁ k₂ k₃
        obtain ⟨b, hb, hr⟩ := k₄ fun b hb => by obtain ⟨b', hb', e⟩ := q₁ b hb; rw [← e]; exact hT b' hb'
        rw [ite_eq_right (by rw [counterspell_nil h.mid.env.oSec.1]; simp)] at hx
        obtain rfl := Option.some.inj hx
        exact stay (.inr (q₃ dsc hd b hb)) (hr.discover hK dsc hy hs)

/-! ## 开局 -/

/-- 合法的牌组：只用自己职业的牌和中立牌，同名的牌最多两张 -/
def Legal (c : HeroClass) (D : List Card) : Prop := (∀ x ∈ D, x ∈ c.pool) ∧ ∀ n, cnt D n ≤ 2

/-- 第一个回合刚开始的局面。`D` 是整副牌组。先手：手里 4 张牌；后手：手里 5 张牌和一张幸运币。
哪些牌在手里、牌库是什么顺序，都是任意的（所以起手换牌怎么换都包括在内）。
对手 30 点生命值，场上什么也没有，牌库里至少还有一张牌。 -/
structure Opening (c : HeroClass) (D : List Card) (s : State) : Prop where
  legal : Legal c D
  cards : (s.me.hand.length ≤ 4 ∧ (s.me.hand ++ s.me.deck).Perm D) ∨
    (s.me.hand.length ≤ 6 ∧ (s.me.hand ++ s.me.deck).Perm (coin :: D) ∧ coin ∈ s.me.hand)
  deck : s.me.deck ≠ []
  me : s.me = { hand := s.me.hand, deck := s.me.deck, heroPower := c.power, pool := s.me.pool, mana := 1, maxMana := 1 }
  pool : ∀ x ∈ s.me.pool, x ∈ c.pool
  hero : s.opp.hero = {}
  board : s.opp.board = []
  secrets : s.opp.secrets = [] ∧ s.opp.dormant = []
  oDeck : s.opp.deck ≠ []

/-- 一个职业的卡池、英雄技能、要数张数的牌 -/
def kit (c : HeroClass) : Kit := ⟨c.pool, c.power, HeroClass.lim c⟩

/-- 开局的概括（后手的，它盖得住先手的） -/
def opening (l : Lim) : Abs := { c0 := 1, k := 6, c1 := if l.l1 = "" then 0 else 2, c2 := if l.l2 = "" then 0 else 2 }

theorem cnt_perm {l₁ l₂ : List Card} (h : l₁.Perm l₂) (n : String) : cnt l₁ n = cnt l₂ n := h.countP_eq _

theorem Opening.settled {c : HeroClass} (hK : (kit c).Ok) {D : List Card} {s : State} (h : Opening c D s) :
    Settled (kit c) ⟨true, true, 2, 2⟩ s (opening (kit c).lim) := by
  obtain ⟨⟨hD, h2⟩, hc, hd, hm, hpool, hh, hb, hs, ho⟩ := h
  have d0 : cnt D coinName = 0 := by
    unfold cnt
    rw [List.countP_eq_zero]
    intro x hx
    simpa using (hK.name (hD x hx)).2
  have cards : s.me.hand.length ≤ 6 ∧ (∀ x ∈ s.me.hand ++ s.me.deck, x = coin ∨ x ∈ c.pool) ∧ (∀ x ∈ s.me.deck, x ∈ c.pool) ∧
      (∀ n, cnt (s.me.hand ++ s.me.deck) n ≤ (if coinName = n then 1 else 0) + cnt D n) := by
    rcases hc with ⟨l, q⟩ | ⟨l, q, q'⟩
    · exact ⟨by omega, fun x hx => .inr (hD x (q.mem_iff.mp hx)), fun x hx => hD x (q.mem_iff.mp (List.mem_append.mpr (.inr hx))),
        fun n => by rw [cnt_perm q]; omega⟩
    · have k : ∀ n, cnt (s.me.hand ++ s.me.deck) n = (if coinName = n then 1 else 0) + cnt D n := fun n => by
        rw [cnt_perm q]
        show cnt ([coin] ++ D) n = _
        rw [cnt_append, cnt_one]; rfl
      have m : ∀ x ∈ s.me.hand ++ s.me.deck, x = coin ∨ x ∈ c.pool := fun x hx => by
        rcases List.mem_cons.mp (q.mem_iff.mp hx) with h | h
        · exact .inl h
        · exact .inr (hD x h)
      refine ⟨l, m, fun x hx => ?_, fun n => Nat.le_of_eq (k n)⟩
      rcases m x (List.mem_append.mpr (.inr hx)) with rfl | h
      · have h₁ := k coinName
        rw [d0, ite_eq_left rfl, cnt_append] at h₁
        have h₂ : 0 < cnt s.me.hand coinName := List.countP_pos_iff.mpr ⟨coin, q', by simp [coin]⟩
        have h₃ : 0 < cnt s.me.deck coinName := List.countP_pos_iff.mpr ⟨coin, hx, by simp [coin]⟩
        omega
      · exact h
  obtain ⟨len, k₁, k₂, k₃⟩ := cards
  obtain ⟨me, opp⟩ := s
  dsimp only at *
  generalize me.hand = H at *
  generalize me.deck = Q at *
  generalize me.pool = P at *
  subst hm
  have lims : ∀ l : String, l = "" ∨ cnt (H ++ Q) l ≤ if l = "" then 0 else 2 := fun l => by
    by_cases e : l = ""
    · exact .inl e
    · right
      rw [ite_eq_right e]
      have := k₃ l; have := h2 l
      by_cases e' : coinName = l
      · subst e'; rw [d0] at *; rw [ite_eq_left rfl] at *; omega
      · rw [ite_eq_right e'] at *; omega
  refine ⟨⟨⟨rfl, fun r _ => Nat.zero_le _, fun m hm => (by cases hm), fun m hm => (by cases hm), fun h => absurd h (Nat.lt_irrefl 0), rfl,
      fun _ => rfl, fun _ => rfl, .inl rfl, fun _ => rfl, fun m hm => (by cases hm)⟩,
    ⟨?_, ?_, Nat.le_refl 0, .inr (Nat.le_refl 0), Nat.le_refl 0, .inl rfl, fun _ => ⟨rfl, fun m hm => (by cases hm)⟩⟩, ?_⟩, ?_⟩
  · cases opp
    dsimp only at hh hb
    subst hh hb
    exact Nat.le_refl 0
  · show H.length + 0 ≤ 6; omega
  · refine ⟨by show opp.hero.maxHp = 30; rw [hh], by show opp.hero.hp ≤ 30; rw [hh]; exact Nat.le_refl _, hs, fun _ => ho,
      fun m hm => (by have hm : m ∈ opp.board := hm; rw [hb] at hm; cases hm), Nat.le_refl 1, fun _ => rfl, rfl, hpool, k₁, k₂, ?_, lims _, lims _,
      fun _ => ⟨Nat.le_refl 30, fun _ => hd⟩, fun w hw => (by cases hw), rfl, Nat.zero_le _⟩
    have := k₃ coinName; rw [d0, ite_eq_left rfl] at this; exact this
  · refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · show healCount [] + healCount opp.board + 0 + opp.hero.healed = 0
      rw [hb, hh]; rfl
    · show dmgCount opp.board = 0; rw [hb]; rfl
    · show freshCount opp.board = 0; rw [hb]; rfl

/-! ## 清单 -/

/-- 「安全局面」的清单 `L`：开局在里面；不管打什么牌、怎么攻击、结束回合，都走不出去；里面的伤害都不到 30 -/
structure Cert (K : Kit) (L : List Abs) : Prop where
  ok : K.Ok
  good : ∀ a ∈ L, a.T ≤ 29 ∧ (a.bite = 0 ∨ a.hurt ≠ 0)
  closed : ∀ a ∈ L, ∀ b ∈ succs K a, ∃ c ∈ L, b.le c = true
  next : ∀ a ∈ L, a.two = false → ∃ c ∈ L, a.endT1.le c = true
  start : ∃ c ∈ L, (opening K.lim).le c = true

/-- 真实局面 `s` 在清单里（`two`：是不是第二个回合） -/
def At (K : Kit) (L : List Abs) (two : Bool) (s : State) : Prop := ∃ p a, a ∈ L ∧ a.two = two ∧ Main p a ∧ Settled K p s a

theorem At.move {K : Kit} {L : List Abs} (hL : Cert K L) {two : Bool} {s s' : State} (h : At K L two s) (m : Move s s') : At K L two s' := by
  obtain ⟨p, a, ha, h2, hp, h⟩ := h
  have hT : ∀ b ∈ succs K a, b.T < 1000 := fun b hb => by
    obtain ⟨c, hc, l⟩ := hL.closed a ha b hb
    have := (Abs.le_spec l).T; have := (hL.good c hc).1; omega
  obtain ⟨p', b, hb, f₁, f₂, f₃, f₄, h'⟩ := h.move hL.ok hp hT m
  have e : b.two = a.two := by rw [h'.mid.sta.two, h.mid.sta.two, f₁]
  have main : Main p' b := ⟨f₂, by rw [f₁, e]; exact hp.fut, by rw [f₃, e]; exact hp.ends, by rw [e]; exact Nat.le_trans f₄ hp.hero⟩
  rcases hb with rfl | hb
  · exact ⟨p', b, ha, h2, main, h'⟩
  · obtain ⟨c, hc, l⟩ := hL.closed a ha b hb
    have l := Abs.le_spec l
    exact ⟨p', c, hc, by rw [← l.two, e]; exact h2, main.congr l.two.symm, h'.le l (hL.good c hc).2⟩

theorem At.moves {K : Kit} {L : List Abs} (hL : Cert K L) {two : Bool} {s s' : State} (h : At K L two s) (m : Moves s s') : At K L two s' := by
  induction m with
  | refl => exact h
  | step _ m ih => exact ih.move hL m

theorem Settled.alive {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hT : a.T ≤ 29) : 0 < s.opp.hero.hp := by
  have := h.nums.1
  unfold dealt at this; omega

theorem At.finish {K : Kit} {L : List Abs} (hL : Cert K L) {two : Bool} {s : State} (h : At K L two s) :
    0 < s.finishTurn.opp.hero.hp ∧ (two = false → s.finishTurn.gameOver = false → At K L true (pass s)) := by
  obtain ⟨p, a, ha, h2, hp, h⟩ := h
  have hT := (hL.good a ha).1
  cases hg : s.gameOver with
  | true =>
    have e : s.finishTurn = s := by unfold State.finishTurn; rw [hg]; rfl
    rw [e, hg]
    exact ⟨h.alive hT, fun _ h => by cases h⟩
  | false =>
    obtain ⟨now, fut, ends, hero⟩ := p
    obtain ⟨m₁, m₂, m₃, m₄⟩ := hp
    dsimp only at m₁ m₂ m₃ m₄
    subst m₁ m₂ m₃
    obtain ⟨h₁, h₂⟩ := h.finish (by cases a.two <;> rfl) hg
    refine ⟨h₁.alive hT, fun ht _ => ?_⟩
    have e : a.two = false := h2.trans ht
    have h₃ : Settled K gap s.finishTurn a := by rw [e] at h₁; exact h₁
    obtain ⟨c, hc, l⟩ := hL.next a ha e
    have l := Abs.le_spec l
    have e₁ : c.two = true := l.two.symm
    exact ⟨last, c, hc, e₁, ⟨rfl, by rw [e₁]; rfl, by rw [e₁]; rfl, by rw [e₁]; exact Nat.le_refl 1⟩, (h₃.pass h₂).le l (hL.good c hc).2⟩

/-- **总定理**：一个职业有清单，那么不管用哪副合法的牌组、抽到什么牌、怎么打、随机结果如何，
对手（什么也不做）在我的前两个回合都活着，算上回合结束时的触发器。先手、后手都成立。 -/
theorem no_early_kill {c : HeroClass} {L : List Abs} (hL : Cert (kit c) L) {D : List Card} {s : State} (h : Opening c D s) :
    (∀ s₁, Moves s s₁ → 0 < s₁.finishTurn.opp.hero.hp) ∧
    (∀ s₁, Moves s s₁ → s₁.finishTurn.gameOver = false → ∀ s₂, Moves (pass s₁) s₂ → 0 < s₂.finishTurn.opp.hero.hp) := by
  have h₀ : At (kit c) L false s := by
    obtain ⟨a, ha, l⟩ := hL.start
    have l := Abs.le_spec l
    have e : a.two = false := l.two.symm
    exact ⟨⟨true, true, 2, 2⟩, a, ha, e, ⟨rfl, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; exact Nat.le_refl 2⟩,
      (h.settled hL.ok).le l (hL.good a ha).2⟩
  refine ⟨fun s₁ m => ((h₀.moves hL m).finish hL).1, fun s₁ m g s₂ m₂ => ?_⟩
  exact ((((h₀.moves hL m).finish hL).2 rfl g).moves hL m₂ |>.finish hL).1

end Hearthstone.EarlyKill

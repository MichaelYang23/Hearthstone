import Hearthstone.Rules

/-!
# 框架关系：操作只会让局面「变小」

很多性质（法力只减不增、场面上限、死亡结算一定会结束、一回合的动作数有上界）
都依赖同一件事：除了「打出随从」和复生以外，引擎里的每个操作，对双方的每一方都
* 不增加法力；
* 不增加「亡语数 + 2 × 复生数」（`livesCount`；衍生物没有亡语和复生）；
* 场上的随从数不超过 `max (原来的随从数) 7`（召唤最多把场面补到 7 个）；
* 不增加「手牌数 + 牌库数」（抽牌只是把牌从牌库移到手牌，或者爆掉）；
* 不增加「随从剩余的攻击次数之和 + 2 × 复生数」（`potential`；衍生物有召唤失调、
  没有冲锋和突袭，剩余攻击次数为 0）；
* 不减少英雄本回合已经攻击的次数，用过的英雄技能不会变成没用过
  （所以英雄剩余的行动 `heroBudget` 不增加）。

这里把它定义成一个关系 `State.Le s t`（读作「`t` 不超过 `s`」），
对每个操作证明一次，其他文件直接使用。复生会让一个随从回到场上，
但它是用掉了死去随从的复生换来的，所以整轮死亡结算仍然满足这个关系（`State.deathRound_le`）。

另外定义了一个更强的关系 `State.Calm`：场上的随从数和受伤次数都不增加。
「安静的」触发器效果（不召唤）满足它，死亡结算的终止性证明要用到。
-/

namespace Hearthstone

/-! ## 剩余的攻击次数、手牌 + 牌库、英雄的行动 -/

/-- 一个随从本回合最多还能攻击几次（上界：不考虑冻结）。
有召唤失调、又没有冲锋和突袭时为 0；否则是「每回合最多攻击次数 − 本回合已经攻击的次数」。 -/
def Minion.attacksLeft (m : Minion) : Nat :=
  if m.sick && !m.charge && !m.rush then 0 else m.maxAttacks - m.attacks

theorem Minion.attacksLeft_le (m : Minion) : m.attacksLeft ≤ 2 := by
  unfold Minion.attacksLeft Minion.maxAttacks
  split
  · omega
  · split <;> omega

/-- 能攻击的随从，剩余攻击次数大于 0 -/
theorem Minion.canAttack_attacksLeft {m : Minion} {b : Bool} (h : m.canAttack b = true) :
    0 < m.attacksLeft := by
  simp only [Minion.canAttack, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hlt⟩, hs⟩ := h
  unfold Minion.attacksLeft
  split
  · rename_i hc
    cases hsk : m.sick <;> cases hch : m.charge <;> cases hr : m.rush <;> simp_all
  · omega

/-- 一个随从还能带来的攻击次数：本回合剩余的攻击次数，有复生再加 2（复生回来的随从可能有冲锋） -/
def Minion.pot (m : Minion) : Nat := m.attacksLeft + (if m.reborn.isSome then 2 else 0)

theorem Minion.pot_le (m : Minion) : m.pot ≤ 4 := by
  have := m.attacksLeft_le
  unfold Minion.pot
  split <;> omega

/-- 场上所有随从还能带来的攻击次数之和 -/
def potential (l : List Minion) : Nat := (l.map Minion.pot).sum

/-- 有复生的随从个数 -/
def rebornCount (l : List Minion) : Nat := (l.map fun m => if m.reborn.isSome then 1 else 0).sum

/-- 手牌数 + 牌库数，会发现的牌算 2 张（`Card.weight`） -/
def Player.cards (p : Player) : Nat := (p.hand.map Card.weight).sum + (p.deck.map Card.weight).sum

/-- 去掉第 `i` 张牌，牌数恰好少了这张牌的分量 -/
theorem weight_eraseIdx {l : List Card} {i : Nat} {c : Card} (h : l[i]? = some c) :
    ((l.eraseIdx i).map Card.weight).sum + c.weight = (l.map Card.weight).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.eraseIdx_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- 去掉第 `i` 张牌，牌数不增加 -/
theorem weight_eraseIdx_le (l : List Card) (i : Nat) :
    ((l.eraseIdx i).map Card.weight).sum ≤ (l.map Card.weight).sum := by
  cases h : l[i]? with
  | none =>
    rw [List.eraseIdx_of_length_le (by simpa using h)]
    exact Nat.le_refl _
  | some c => have := weight_eraseIdx h; omega

/-- 去掉一张在列表里的牌 `c`，牌数恰好少了它的分量 -/
theorem weight_erase {l : List Card} {c : Card} (h : c ∈ l) :
    ((l.erase c).map Card.weight).sum + c.weight = (l.map Card.weight).sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
      omega
    · have hc : c ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hc
      rw [List.erase_cons_tail (by simpa using hx)]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- 英雄本回合剩余的行动：还能攻击的次数（最多 2 次），加上英雄技能还能不能用 -/
def Player.heroBudget (p : Player) : Nat := (2 - p.heroAttacks) + (if p.heroPowerUsed then 0 else 1)

/-! ## 随从列表上求和的引理 -/

section Sums

theorem sum_map_append (f : Minion → Nat) (l₁ l₂ : List Minion) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  simp [List.map_append, List.sum_append]

theorem sum_map_filter_le (f : Minion → Nat) (p : Minion → Bool) (l : List Minion) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- 随从要么活着、要么死了 -/
theorem sum_map_split (f : Minion → Nat) (l : List Minion) :
    ((l.filter fun m => decide (0 < m.hp)).map f).sum + ((l.filter Minion.isDead).map f).sum =
      (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases h : m.hp = 0
    · have h1 : decide (0 < m.hp) = false := by simp [h]
      have h2 : m.isDead = true := by simp [Minion.isDead, h]
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have h1 : decide (0 < m.hp) = true := by simp; omega
      have h2 : m.isDead = false := by simp [Minion.isDead, h]
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem sum_map_map_le (f : Minion → Nat) (φ : Minion → Minion) (h : ∀ m, f (φ m) ≤ f m)
    (l : List Minion) : ((l.map φ).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    have := h m
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_map_eq (f : Minion → Nat) (φ : Minion → Minion) (h : ∀ m, f (φ m) = f m)
    (l : List Minion) : ((l.map φ).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, List.sum_cons, ih, h]

theorem sum_map_updateAt_le (f : Minion → Nat) (φ : Minion → Minion) (h : ∀ m, f (φ m) ≤ f m)
    (l : List Minion) (i : Nat) : ((updateAt φ l i).map f).sum ≤ (l.map f).sum := by
  induction l generalizing i with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    cases i with
    | zero =>
      have := h m
      simp only [updateAt, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      have := ih i
      simp only [updateAt, List.map_cons, List.sum_cons]
      omega

theorem sum_map_updateAt_eq (f : Minion → Nat) (φ : Minion → Minion) (h : ∀ m, f (φ m) = f m)
    (l : List Minion) (i : Nat) : ((updateAt φ l i).map f).sum = (l.map f).sum := by
  induction l generalizing i with
  | nil => rfl
  | cons m ms ih =>
    cases i with
    | zero => simp only [updateAt, List.map_cons, List.sum_cons, h]
    | succ i => simp only [updateAt, List.map_cons, List.sum_cons, ih i]

end Sums

theorem potential_append (l₁ l₂ : List Minion) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := sum_map_append _ _ _

/-- 在第 `p` 个位置插入一个随从：总和恰好加上它的那一项 -/
theorem sum_map_insert (f : Minion → Nat) (l : List Minion) (p : Nat) (m : Minion) :
    ((l.take p ++ m :: l.drop p).map f).sum = (l.map f).sum + f m := by
  have h := congrArg (fun l => (l.map f).sum) (List.take_append_drop p l)
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h ⊢
  omega

theorem length_insert (l : List Minion) (p : Nat) (m : Minion) :
    (l.take p ++ m :: l.drop p).length = l.length + 1 := by
  have h := congrArg List.length (List.take_append_drop p l)
  simp only [List.length_append, List.length_cons] at h ⊢
  omega

theorem potential_singleton_le (m : Minion) : potential [m] ≤ 4 := by
  have := m.pot_le
  simp only [potential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem livesCount_append (l₁ l₂ : List Minion) :
    livesCount (l₁ ++ l₂) = livesCount l₁ + livesCount l₂ := sum_map_append _ _ _

/-- 有复生的随从，复生算 2 次「生命」 -/
theorem two_rebornCount_le_lives (l : List Minion) : 2 * rebornCount l ≤ livesCount l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [rebornCount, livesCount, Minion.lives, List.map_cons, List.sum_cons] at ih ⊢
    split <;> split <;> omega

/-- 有复生的随从，复生算 2 次攻击 -/
theorem two_rebornCount_le_pot (l : List Minion) : 2 * rebornCount l ≤ potential l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [rebornCount, potential, Minion.pot, List.map_cons, List.sum_cons] at ih ⊢
    split <;> omega

theorem livesCount_eq_zero {l : List Minion} (h : livesCount l = 0) :
    ∀ m ∈ l, m.deathrattle = none ∧ m.reborn = none := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons x xs ih =>
    simp only [livesCount, List.map_cons, List.sum_cons] at h
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hl : m.lives = 0 := by omega
      unfold Minion.lives at hl
      constructor
      · cases hd : m.deathrattle with
        | none => rfl
        | some e => simp [hd] at hl
      · cases hr : m.reborn with
        | none => rfl
        | some e => simp [hr] at hl
    · exact ih (by unfold livesCount; omega) m hm

theorem dmgCount_clearDamage (p : Player) : dmgCount p.clearDamage.board = 0 := by
  unfold Player.clearDamage dmgCount
  dsimp only
  induction p.board with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega

/-- 结算完受伤触发器之后，没有还没结算的受伤次数 -/
theorem State.fireDamage_dmg (s : State) :
    dmgCount s.fireDamage.me.board + dmgCount s.fireDamage.opp.board = 0 := by
  by_cases h : dmgCount s.me.board + dmgCount s.opp.board = 0
  · rw [State.fireDamage, ite_eq_left h]; exact h
  · rw [State.fireDamage, ite_eq_right h]
    dsimp only
    rw [dmgCount_clearDamage, dmgCount_clearDamage]

/-! ## 随从、玩家、局面上的关系 -/

/-- 随从 `m'` 不超过 `m`：「亡语数 + 2 × 复生数」不增加，还能带来的攻击次数不增加 -/
structure Minion.Le (m m' : Minion) : Prop where
  lives : m'.lives ≤ m.lives
  pot : m'.pot ≤ m.pot

/-- 最常见的情形：亡语、复生不变，剩余攻击次数不增加 -/
theorem Minion.Le.same {m m' : Minion} (dr : m'.deathrattle = m.deathrattle) (rb : m'.reborn = m.reborn)
    (left : m'.attacksLeft ≤ m.attacksLeft) : Minion.Le m m' := by
  refine ⟨?_, ?_⟩
  · unfold Minion.lives; rw [dr, rb]; exact Nat.le_refl _
  · unfold Minion.pot; rw [rb]; omega

theorem Minion.Le.refl (m : Minion) : Minion.Le m m := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Minion.Le.trans {a b c : Minion} (h₁ : Minion.Le a b) (h₂ : Minion.Le b c) :
    Minion.Le a c := ⟨Nat.le_trans h₂.lives h₁.lives, Nat.le_trans h₂.pot h₁.pot⟩

/-- 玩家 `q` 不超过 `p` -/
structure Player.Le (p q : Player) : Prop where
  mana : q.mana ≤ p.mana
  lives : livesCount q.board ≤ livesCount p.board
  len : q.board.length ≤ max p.board.length maxBoard
  cards : q.cards ≤ p.cards
  pot : potential q.board ≤ potential p.board
  ha : p.heroAttacks ≤ q.heroAttacks
  hpu : p.heroPowerUsed = true → q.heroPowerUsed = true

theorem Player.Le.refl (p : Player) : Player.Le p p :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

theorem Player.Le.trans {a b c : Player} (h₁ : Player.Le a b) (h₂ : Player.Le b c) :
    Player.Le a c := by
  have := h₁.len
  have := h₂.len
  exact ⟨Nat.le_trans h₂.mana h₁.mana, Nat.le_trans h₂.lives h₁.lives, by omega,
    Nat.le_trans h₂.cards h₁.cards, Nat.le_trans h₂.pot h₁.pot, Nat.le_trans h₁.ha h₂.ha,
    fun h => h₂.hpu (h₁.hpu h)⟩

/-- 英雄剩余的行动不增加 -/
theorem Player.Le.hb {p q : Player} (h : Player.Le p q) : q.heroBudget ≤ p.heroBudget := by
  have := h.ha
  have := h.hpu
  unfold Player.heroBudget
  cases hp : p.heroPowerUsed <;> cases hq : q.heroPowerUsed <;> simp_all <;> omega

/-- 局面 `t` 不超过 `s`：双方都不超过 -/
structure State.Le (s t : State) : Prop where
  me : Player.Le s.me t.me
  opp : Player.Le s.opp t.opp

theorem State.Le.refl (s : State) : State.Le s s := ⟨Player.Le.refl _, Player.Le.refl _⟩

theorem State.Le.trans {a b c : State} (h₁ : State.Le a b) (h₂ : State.Le b c) : State.Le a c :=
  ⟨h₁.me.trans h₂.me, h₁.opp.trans h₂.opp⟩

theorem State.Le.swap {s t : State} (h : State.Le s t) : State.Le s.swap t.swap := ⟨h.opp, h.me⟩

theorem State.Le.foldl {α : Type} (g : State → α → State) (hg : ∀ x a, State.Le x (g x a)) :
    ∀ (l : List α) (s : State), State.Le s (l.foldl g s)
  | [], s => State.Le.refl s
  | a :: as, s => (hg s a).trans (State.Le.foldl g hg as (g s a))

/-! ### 列表上的引理 -/

theorem livesCount_map_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) (l : List Minion) :
    livesCount (l.map f) ≤ livesCount l :=
  sum_map_map_le _ f (fun m => (hf m).lives) l

theorem potential_map_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) (l : List Minion) :
    potential (l.map f) ≤ potential l :=
  sum_map_map_le _ f (fun m => (hf m).pot) l

theorem livesCount_updateAt_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) (l : List Minion)
    (i : Nat) : livesCount (updateAt f l i) ≤ livesCount l :=
  sum_map_updateAt_le _ f (fun m => (hf m).lives) l i

theorem potential_updateAt_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) (l : List Minion)
    (i : Nat) : potential (updateAt f l i) ≤ potential l :=
  sum_map_updateAt_le _ f (fun m => (hf m).pot) l i

/-! ### 玩家上的引理 -/

/-- 只改英雄和场上随从的操作 -/
theorem Player.le_board (p : Player) (h : Hero) (l : List Minion)
    (h1 : livesCount l ≤ livesCount p.board) (h2 : potential l ≤ potential p.board)
    (h3 : l.length ≤ max p.board.length maxBoard) :
    Player.Le p { p with hero := h, board := l } :=
  ⟨Nat.le_refl _, h1, h3, Nat.le_refl _, h2, Nat.le_refl _, id⟩

theorem Player.le_hero (p : Player) (h : Hero) : Player.Le p { p with hero := h } :=
  Player.le_board p h p.board (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_left _ _)

theorem Player.le_weapon (p : Player) (w : Option Weapon) : Player.Le p { p with weapon := w } :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

theorem Player.le_map (p : Player) (h : Hero) (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    Player.Le p { p with hero := h, board := p.board.map f } :=
  Player.le_board p h _ (livesCount_map_le f hf _) (potential_map_le f hf _)
    (by rw [List.length_map]; exact Nat.le_max_left _ _)

theorem Player.le_updateAt (p : Player) (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m))
    (i : Nat) : Player.Le p { p with board := updateAt f p.board i } :=
  Player.le_board p p.hero _ (livesCount_updateAt_le f hf _ _) (potential_updateAt_le f hf _ _)
    (by rw [updateAt_length]; exact Nat.le_max_left _ _)

theorem Player.le_filter (p : Player) (q : Minion → Bool) :
    Player.Le p { p with board := p.board.filter q } :=
  Player.le_board p p.hero _ (sum_map_filter_le _ q _) (sum_map_filter_le _ q _)
    (Nat.le_trans (List.length_filter_le ..) (Nat.le_max_left _ _))

/-- 只改英雄和奥秘的操作 -/
theorem Player.le_heroSecrets (p : Player) (h : Hero) (l : List Secret) :
    Player.Le p { p with hero := h, secrets := l } :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

/-- 只改临时法力水晶的操作 -/
theorem Player.le_bonus (p : Player) (n : Nat) : Player.Le p { p with bonus := n } :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

/-- 只改奥秘的操作 -/
theorem Player.le_secrets (p : Player) (l : List Secret) : Player.Le p { p with secrets := l } :=
  Player.le_heroSecrets p p.hero l

theorem Player.damageHero_le (p : Player) (n : Nat) : Player.Le p (p.damageHero n) := by
  unfold Player.damageHero
  split
  · split
    · exact Player.le_heroSecrets _ _ _
    · exact Player.le_hero _ _
  · exact Player.le_hero _ _

theorem Player.damageHero_board (p : Player) (n : Nat) : (p.damageHero n).board = p.board := by
  unfold Player.damageHero
  split
  · split <;> rfl
  · rfl

theorem Hit.onPlayer_le (x : Hit) (p : Player) : Player.Le p (x.onPlayer p) := by
  cases x with
  | damage n => exact p.damageHero_le n
  | _ => exact Player.le_hero _ _

theorem Hit.onPlayer_board (x : Hit) (p : Player) : (x.onPlayer p).board = p.board := by
  cases x with
  | damage n => exact p.damageHero_board n
  | _ => rfl

theorem Hit.onPlayerAll_le (hits : List Hit) : ∀ p : Player, Player.Le p (Hit.onPlayerAll hits p) := by
  induction hits with
  | nil => exact Player.Le.refl
  | cons x xs ih =>
    intro p
    have h := ih (x.onPlayer p)
    simp only [Hit.onPlayerAll, List.foldl_cons] at h ⊢
    exact (Hit.onPlayer_le x p).trans h

theorem Hit.onPlayerAll_board (hits : List Hit) : ∀ p : Player, (Hit.onPlayerAll hits p).board = p.board := by
  induction hits with
  | nil => intro p; rfl
  | cons x xs ih =>
    intro p
    have h := ih (x.onPlayer p)
    simp only [Hit.onPlayerAll, List.foldl_cons] at h ⊢
    exact h.trans (Hit.onPlayer_board x p)

theorem Player.drawOne_le (p : Player) : Player.Le p p.drawOne := by
  unfold Player.drawOne
  split
  · exact (⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, id⟩ : Player.Le p { p with fatigue := p.fatigue + 1 }).trans (Player.damageHero_le _ _)
  · rename_i c rest hd
    split
    · refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _, Nat.le_refl _, id⟩
      simp [Player.cards, hd]
      omega
    · refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _, Nat.le_refl _, id⟩
      simp [Player.cards, hd]

theorem Player.drawN_le (n : Nat) : ∀ p : Player, Player.Le p (p.drawN n) := by
  induction n with
  | zero => exact Player.Le.refl
  | succ n ih => intro p; exact (Player.drawOne_le p).trans (ih _)

theorem Minion.ofToken_attacksLeft (t : Token) : (Minion.ofToken t).attacksLeft = 0 := rfl

theorem Player.summonToken_le (p : Player) (t : Token) : Player.Le p (p.summonToken t) := by
  unfold Player.summonToken
  split
  · rename_i hlt
    refine ⟨Nat.le_refl _, ?_, ?_, Nat.le_refl _, ?_, Nat.le_refl _, id⟩
    · show livesCount (p.board ++ [Minion.ofToken t]) ≤ _
      rw [livesCount_append]
      exact Nat.le_of_eq (by simp [livesCount, Minion.lives, Minion.ofToken])
    · show (p.board ++ [Minion.ofToken t]).length ≤ _
      simp only [List.length_append, List.length_singleton]
      omega
    · show potential (p.board ++ [Minion.ofToken t]) ≤ _
      have h0 : (Minion.ofToken t).pot = 0 := rfl
      rw [potential_append]
      simp only [potential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
      omega
  · exact Player.Le.refl p

theorem Player.summonTokens_le (t : Token) (n : Nat) : ∀ p : Player, Player.Le p (p.summonTokens t n) := by
  induction n with
  | zero => exact Player.Le.refl
  | succ n ih => intro p; exact (Player.summonToken_le p t).trans (ih _)

theorem Player.clearDamage_le (p : Player) : Player.Le p p.clearDamage :=
  Player.le_map p p.hero _ (fun _ => Minion.Le.same rfl rfl (Nat.le_of_eq rfl))

theorem Player.clearHeal_le (p : Player) : Player.Le p p.clearHeal :=
  Player.le_map p _ _ (fun _ => Minion.Le.same rfl rfl (Nat.le_of_eq rfl))

theorem Player.clearFresh_le (p : Player) : Player.Le p p.clearFresh :=
  Player.le_map p p.hero _ (fun _ => Minion.Le.same rfl rfl (Nat.le_of_eq rfl))

theorem Player.removeDead_le (p : Player) : Player.Le p p.removeDead := Player.le_filter p _

/-! ### 随从上的引理 -/

theorem Minion.takeDamage_le (m : Minion) (n : Nat) : Minion.Le m (m.takeDamage n) := by
  unfold Minion.takeDamage
  split
  · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
  · split
    · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
    · split
      · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
      · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)

theorem Minion.strike_le (m : Minion) (n : Nat) (p : Bool) : Minion.Le m (m.strike n p) := by
  unfold Minion.strike
  split
  · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
  · split
    · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
    · split
      · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
      · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)

theorem Minion.heal_le (m : Minion) (n : Nat) : Minion.Le m (m.heal n) := by
  unfold Minion.heal
  split
  · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
  · exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)

/-- 沉默：亡语和复生没了，冲锋、突袭、风怒也没了，剩余攻击次数不增加 -/
theorem Minion.silence_le (m : Minion) : Minion.Le m m.silence := by
  refine ⟨?_, ?_⟩
  · show (if (none : Option Effect).isSome then 1 else 0) + (if (none : Option MinionSpec).isSome then 2 else 0) ≤ _
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_le _
  · show (if m.sick && !false && !false then 0 else (if false then 2 else 1) - m.attacks) +
        (if (none : Option MinionSpec).isSome then 2 else 0) ≤ m.pot
    unfold Minion.pot Minion.attacksLeft Minion.maxAttacks
    simp only [Bool.not_false, Bool.and_true, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals first | omega | simp_all | (simp_all; omega)

theorem Hit.onMinion_le (x : Hit) (m : Minion) : Minion.Le m (x.onMinion m) := by
  cases x with
  | damage n => exact Minion.takeDamage_le m n
  | heal n => exact Minion.heal_le m n
  | silence => exact Minion.silence_le m
  | _ => exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)

theorem Hit.onMinionAll_le (hits : List Hit) : ∀ m : Minion, Minion.Le m (Hit.onMinionAll hits m) := by
  induction hits with
  | nil => intro m; exact Minion.Le.same rfl rfl (Nat.le_of_eq rfl)
  | cons x xs ih =>
    intro m
    have h := ih (x.onMinion m)
    simp only [Hit.onMinionAll, List.foldl_cons] at h ⊢
    exact (Hit.onMinion_le x m).trans h

theorem Minion.buff_le (m : Minion) (a h : Nat) : Minion.Le m (m.buff a h) := Minion.Le.same rfl rfl (Nat.le_of_eq rfl)

theorem Minion.markAttacked_le (m : Minion) :
    Minion.Le m { m with attacks := m.attacks + 1, stealth := false } := by
  refine Minion.Le.same rfl rfl ?_
  show (if m.sick && !m.charge && !m.rush then 0 else m.maxAttacks - (m.attacks + 1)) ≤
    (if m.sick && !m.charge && !m.rush then 0 else m.maxAttacks - m.attacks)
  split <;> omega

/-! ### 局面上的引理 -/

theorem State.le_me (s : State) (p : Player) (h : Player.Le s.me p) : State.Le s { s with me := p } :=
  ⟨h, Player.Le.refl _⟩

theorem State.le_opp (s : State) (p : Player) (h : Player.Le s.opp p) : State.Le s { s with opp := p } :=
  ⟨Player.Le.refl _, h⟩

theorem State.le_modify (s : State) (side : Side) (f : Player → Player)
    (h : ∀ p, Player.Le p (f p)) : State.Le s (s.modifyPlayer side f) := by
  cases side
  · exact s.le_me _ (h _)
  · exact s.le_opp _ (h _)

theorem State.hitTarget_le (s : State) (t : Target) (hits : List Hit) : State.Le s (s.hitTarget t hits) := by
  cases t with
  | hero side => unfold State.hitTarget; exact s.le_modify side _ fun q => Hit.onPlayerAll_le hits q
  | minion side i =>
    unfold State.hitTarget
    exact s.le_modify side _ fun q => Player.le_updateAt q _ (Hit.onMinionAll_le hits) i

theorem Player.hitAll_le (p : Player) (a b : Bool) (hits : List Hit) : Player.Le p (p.hitAll a b hits) := by
  unfold Player.hitAll
  have h₁ : Player.Le p (if a then Hit.onPlayerAll hits p else p) := by
    cases a
    · exact Player.Le.refl p
    · exact Hit.onPlayerAll_le hits p
  refine h₁.trans ?_
  cases b
  · exact Player.le_hero _ _
  · exact Player.le_map _ _ _ (Hit.onMinionAll_le hits)

theorem State.hitGroup_le (s : State) (g : Group) (hits : List Hit) : State.Le s (s.hitGroup g hits) :=
  ⟨Player.hitAll_le _ _ _ _, Player.hitAll_le _ _ _ _⟩

theorem State.dealDamage_le (s : State) (t : Target) (n : Nat) : State.Le s (s.dealDamage t n) := by
  cases t with
  | hero side => unfold State.dealDamage; exact s.le_modify side _ fun q => Player.damageHero_le q _
  | minion side i =>
    unfold State.dealDamage
    exact s.le_modify side _ fun q => Player.le_updateAt q _ (fun m => Minion.takeDamage_le m n) i

theorem Effect.apply_le (e : Effect) : ∀ (t : Option Target) (s : State), State.Le s (e.apply t s) := by
  induction e with
  | target sc hits =>
    intro t s
    cases t
    · exact State.Le.refl s
    · exact State.hitTarget_le _ _ _
  | all g hits => intro t s; exact State.hitGroup_le _ _ _
  | draw n => intro t s; exact s.le_me _ (Player.drawN_le n _)
  | gainArmor n => intro t s; exact s.le_me _ (Player.le_hero _ _)
  | gainMana n => intro t s; exact s.le_me _ (Player.le_bonus _ _)
  | summon n tk opp =>
    intro t s
    simp only [Effect.apply]
    split
    · exact s.le_opp _ (Player.summonTokens_le tk n _)
    · exact s.le_me _ (Player.summonTokens_le tk n _)
  | both e₁ e₂ ih₁ ih₂ => intro t s; exact (ih₁ t s).trans (ih₂ t _)

theorem Effect.applyAs_le (side : Side) (e : Effect) (s : State) : State.Le s (e.applyAs side s) := by
  cases side
  · exact Effect.apply_le e none s
  · exact (Effect.apply_le e none s.swap).swap

theorem Effect.applyOpt_le (b : Option Effect) (t : Option Target) (s : State) :
    State.Le s (Effect.applyOpt b t s) := by
  cases b
  · exact State.Le.refl s
  · exact Effect.apply_le _ _ _

/-! ### 触发器 -/

theorem State.react_le (s : State) (side : Side) (i : Nat) (r : Reaction) : State.Le s (s.react side i r) := by
  cases r with
  | gain a h =>
    unfold State.react
    exact s.le_modify side _ fun q => Player.le_updateAt q _ (fun m => Minion.buff_le m a h) i
  | gainTemp a =>
    unfold State.react
    exact s.le_modify side _ fun q => Player.le_updateAt q _ (Hit.onMinion_le (.tempAtk a)) i
  | draw n => exact Effect.applyAs_le _ _ _
  | gainArmor n => exact Effect.applyAs_le _ _ _
  | hero mine hits => exact Effect.applyAs_le _ _ _
  | summon n t => exact Effect.applyAs_le _ _ _
  | area g hits => exact Effect.applyAs_le _ _ _

theorem State.reactN_le (side : Side) (i : Nat) (r : Reaction) (k : Nat) :
    ∀ s : State, State.Le s (s.reactN side i r k) := by
  induction k with
  | zero => exact State.Le.refl
  | succ k ih => intro s; exact (s.react_le side i r).trans (ih _)

theorem State.fireAt_le (s : State) (side : Side) (ev : Event) (i : Nat) : State.Le s (s.fireAt side ev i) := by
  unfold State.fireAt
  split
  · split
    · split
      · exact s.react_le _ _ _
      · exact State.Le.refl s
    · exact State.Le.refl s
  · exact State.Le.refl s

theorem State.fireEventN_le (s : State) (side : Side) (ev : Event) (n : Nat) :
    State.Le s (s.fireEventN side ev n) :=
  State.Le.foldl _ (fun x i => x.fireAt_le side ev i) _ s

theorem State.fireEvent_le (s : State) (side : Side) (ev : Event) : State.Le s (s.fireEvent side ev) :=
  s.fireEventN_le side ev _

theorem State.fireEventExcept_le (s : State) (side : Side) (ev : Event) (p n : Nat) :
    State.Le s (s.fireEventExcept side ev p n) :=
  State.Le.foldl _ (fun x i => x.fireAt_le side ev i) _ s

theorem State.fireCountAt_le (s₀ : State) (side : Side) (count : Minion → Event → Nat) (quiet : Bool)
    (s : State) (i : Nat) : State.Le s (s₀.fireCountAt side count quiet s i) := by
  unfold State.fireCountAt
  split
  · split
    · split
      · exact State.reactN_le _ _ _ _ s
      · exact State.Le.refl s
    · exact State.Le.refl s
  · exact State.Le.refl s

theorem State.fireCounted_le (s : State) (count : Side → Minion → Event → Nat) (quiet : Bool) :
    State.Le s (s.fireCounted count quiet) :=
  (State.Le.foldl _ (s.fireCountAt_le .friendly (count .friendly) quiet) _ s).trans
    (State.Le.foldl _ (s.fireCountAt_le .enemy (count .enemy) quiet) _ _)

theorem State.fireDamage_le (s : State) : State.Le s s.fireDamage := by
  unfold State.fireDamage
  split
  · exact State.Le.refl s
  · exact (s.fireCounted_le _ _).trans ⟨Player.clearDamage_le _, Player.clearDamage_le _⟩

theorem State.fireHeal_le (s : State) : State.Le s s.fireHeal := by
  unfold State.fireHeal
  split
  · exact State.Le.refl s
  · exact (s.fireCounted_le _ _).trans ⟨Player.clearHeal_le _, Player.clearHeal_le _⟩

theorem State.fireSummon_le (s : State) : State.Le s s.fireSummon := by
  unfold State.fireSummon
  split
  · exact State.Le.refl s
  · exact (s.fireCounted_le _ _).trans ⟨Player.clearFresh_le _, Player.clearFresh_le _⟩

theorem State.firePending_le (s : State) : State.Le s s.firePending :=
  (s.fireDamage_le.trans (State.fireHeal_le _)).trans (State.fireSummon_le _)

theorem State.fireDeaths_le (s : State) (nm no : Nat) : State.Le s (s.fireDeaths nm no) :=
  s.fireCounted_le _ _

/-! ### 复生 -/

/-- 复生回来的随从：没有复生，所以「生命」至多是 1（亡语），剩余攻击次数至多是 2 -/
theorem Minion.reborned_lives (m : Minion) (spec : MinionSpec) : (m.reborned spec).lives ≤ 1 := by
  have h : ∀ b : Bool, ((if b = true then 1 else 0) + 0 : Nat) ≤ 1 := by decide
  exact h _

theorem Minion.reborned_pot (m : Minion) (spec : MinionSpec) : (m.reborned spec).pot ≤ 2 := by
  have := (m.reborned spec).attacksLeft_le
  simp only [Minion.pot, Minion.reborned, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at this ⊢
  omega

/-- 一个随从复生：多出的「生命」不超过 1、攻击次数不超过 2（它原来有复生时；否则什么也不变） -/
theorem Player.rebornOne_le (p : Player) (m : Minion) :
    (p.rebornOne m).mana = p.mana ∧
    livesCount (p.rebornOne m).board ≤ livesCount p.board + (if m.reborn.isSome then 1 else 0) ∧
    (p.rebornOne m).board.length ≤ max p.board.length maxBoard ∧
    (p.rebornOne m).cards = p.cards ∧
    potential (p.rebornOne m).board ≤ potential p.board + 2 * (if m.reborn.isSome then 1 else 0) ∧
    (p.rebornOne m).heroAttacks = p.heroAttacks ∧ (p.rebornOne m).heroPowerUsed = p.heroPowerUsed := by
  unfold Player.rebornOne
  split
  · rename_i spec hs
    have hr : (if m.reborn.isSome then 1 else 0) = 1 := by simp [hs]
    rw [hr]
    split
    · rename_i hlt
      refine ⟨rfl, ?_, ?_, rfl, ?_, rfl, rfl⟩
      · show livesCount (p.board ++ [m.reborned spec]) ≤ _
        have := m.reborned_lives spec
        rw [livesCount_append]
        simp only [livesCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
        omega
      · show (p.board ++ [m.reborned spec]).length ≤ _
        simp only [List.length_append, List.length_singleton]
        omega
      · show potential (p.board ++ [m.reborned spec]) ≤ _
        have := m.reborned_pot spec
        rw [potential_append]
        simp only [potential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
        omega
    · exact ⟨rfl, Nat.le_add_right _ _, Nat.le_max_left _ _, rfl, Nat.le_add_right _ _, rfl, rfl⟩
  · exact ⟨rfl, Nat.le_add_right _ _, Nat.le_max_left _ _, rfl, Nat.le_add_right _ _, rfl, rfl⟩

/-- 一组随从依次复生 -/
theorem Player.rebornAll_le (l : List Minion) :
    ∀ p : Player,
      (l.foldl Player.rebornOne p).mana = p.mana ∧
      livesCount (l.foldl Player.rebornOne p).board ≤ livesCount p.board + rebornCount l ∧
      (l.foldl Player.rebornOne p).board.length ≤ max p.board.length maxBoard ∧
      (l.foldl Player.rebornOne p).cards = p.cards ∧
      potential (l.foldl Player.rebornOne p).board ≤ potential p.board + 2 * rebornCount l ∧
      (l.foldl Player.rebornOne p).heroAttacks = p.heroAttacks ∧
      (l.foldl Player.rebornOne p).heroPowerUsed = p.heroPowerUsed := by
  induction l with
  | nil => intro p; exact ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, rfl, Nat.le_refl _, rfl, rfl⟩
  | cons m ms ih =>
    intro p
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := p.rebornOne_le m
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih (p.rebornOne m)
    simp only [List.foldl_cons, rebornCount, List.map_cons, List.sum_cons] at b1 b2 b3 b4 b5 b6 b7 ⊢
    refine ⟨b1.trans a1, by omega, by omega, b4.trans a4, by omega, b6.trans a6, b7.trans a7⟩

/-- 死亡结算中的一方：移除死亡随从、（中间满足框架关系的操作）、再让有复生的随从回来，
整体仍然满足框架关系：回来的随从用掉了死去随从的复生 -/
theorem Player.reborn_le (p x : Player) (hx : Player.Le p.removeDead x) :
    Player.Le p ((p.board.filter Minion.isDead).foldl Player.rebornOne x) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := Player.rebornAll_le (p.board.filter Minion.isDead) x
  have hl : livesCount (p.board.filter fun m => decide (0 < m.hp)) +
      livesCount (p.board.filter Minion.isDead) = livesCount p.board := sum_map_split _ _
  have hp : potential (p.board.filter fun m => decide (0 < m.hp)) +
      potential (p.board.filter Minion.isDead) = potential p.board := sum_map_split _ _
  have r1 := two_rebornCount_le_lives (p.board.filter Minion.isDead)
  have r2 := two_rebornCount_le_pot (p.board.filter Minion.isDead)
  have hlen : (p.board.filter fun m => decide (0 < m.hp)).length ≤ p.board.length :=
    List.length_filter_le ..
  have x1 : x.mana ≤ p.mana := hx.mana
  have x2 : livesCount x.board ≤ livesCount (p.board.filter fun m => decide (0 < m.hp)) := hx.lives
  have x3 : x.board.length ≤ max (p.board.filter fun m => decide (0 < m.hp)).length maxBoard := hx.len
  have x4 : x.cards ≤ p.cards := hx.cards
  have x5 : potential x.board ≤ potential (p.board.filter fun m => decide (0 < m.hp)) := hx.pot
  have x6 : p.heroAttacks ≤ x.heroAttacks := hx.ha
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => b7 ▸ hx.hpu h⟩

/-! ### 死亡结算 -/

theorem State.removeDead_le (s : State) :
    State.Le s { me := s.me.removeDead, opp := s.opp.removeDead } :=
  ⟨Player.removeDead_le _, Player.removeDead_le _⟩

theorem State.fireDeathrattle_le (s : State) (side : Side) (m : Minion) :
    State.Le s (s.fireDeathrattle side m) := by
  unfold State.fireDeathrattle
  split
  · exact Effect.applyAs_le _ _ _
  · exact State.Le.refl s

theorem State.fireAll_le (side : Side) (l : List Minion) : ∀ s : State, State.Le s (s.fireAll side l) := by
  induction l with
  | nil => exact State.Le.refl
  | cons m ms ih => intro s; exact (s.fireDeathrattle_le side m).trans (ih _)

/-- 一轮死亡结算满足框架关系（包括复生） -/
theorem State.deathRound_le (s : State) : State.Le s s.deathRound := by
  have hX := ((State.fireDeaths_le { me := s.me.removeDead, opp := s.opp.removeDead }
    (s.me.board.filter Minion.isDead).length (s.opp.board.filter Minion.isDead).length).trans
    (State.fireAll_le .friendly (s.me.board.filter Minion.isDead) _)).trans
    (State.fireAll_le .enemy (s.opp.board.filter Minion.isDead) _)
  unfold State.deathRound
  exact State.Le.trans ⟨Player.reborn_le s.me _ hX.me, Player.reborn_le s.opp _ hX.opp⟩
    (State.firePending_le _)

theorem State.resolveDeaths_le (n : Nat) : ∀ s : State, State.Le s (s.resolveDeaths n) := by
  induction n with
  | zero => exact State.Le.refl
  | succ n ih =>
    intro s
    simp only [State.resolveDeaths]
    split
    · exact s.deathRound_le.trans (ih _)
    · exact State.Le.refl s

theorem State.cleanup_le (s : State) : State.Le s s.cleanup := State.resolveDeaths_le _ s

theorem State.settle_le (s : State) : State.Le s s.settle := s.firePending_le.trans (State.cleanup_le _)

/-! ### 武器、出牌、攻击、英雄技能 -/

theorem State.destroyWeapon_le (s : State) : State.Le s s.destroyWeapon := by
  unfold State.destroyWeapon
  split
  · exact (s.le_me _ (Player.le_weapon _ _)).trans (Effect.applyOpt_le _ _ _)
  · exact State.Le.refl s

theorem State.equip_le (s : State) (w : Weapon) : State.Le s (s.equip w) :=
  s.destroyWeapon_le.trans (State.le_me _ _ (Player.le_weapon _ _))

theorem State.owe_le (s : State) (n : Nat) : State.Le s (s.owe n) :=
  s.le_me _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩

theorem State.spend_le (s : State) (i : Nat) (c : Card) : State.Le s (s.spend i c) := by
  refine s.le_me _ ⟨Nat.sub_le _ _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _, Nat.le_refl _, id⟩
  have := weight_eraseIdx_le s.me.hand i
  simp only [Player.cards, Player.pay]
  omega

theorem State.markAttacked_le (s : State) (i : Nat) : State.Le s (s.markAttacked i) :=
  s.le_me _ (Player.le_updateAt _ _ Minion.markAttacked_le i)

theorem State.strikeMinion_le (s : State) (side : Side) (i n : Nat) (p : Bool) :
    State.Le s (s.strikeMinion side i n p) :=
  by unfold State.strikeMinion; exact s.le_modify side _ fun q => Player.le_updateAt q _ (fun m => Minion.strike_le m n p) i

theorem State.lifesteal_le (s : State) (side : Side) (has : Bool) (n : Nat) :
    State.Le s (s.lifesteal side has n) := by
  unfold State.lifesteal
  split
  · exact s.le_modify side _ fun q => Player.le_hero q _
  · exact State.Le.refl s

theorem State.combat_le (s : State) (m : Minion) (ai : Nat) (d : Target) : State.Le s (s.combat m ai d) := by
  unfold State.combat
  split
  · split
    · exact State.Le.refl s
    · exact (((s.strikeMinion_le _ _ _ _).trans (State.strikeMinion_le _ _ _ _ _)).trans
        (State.lifesteal_le _ _ _ _)).trans (State.lifesteal_le _ _ _ _)
  · exact (s.dealDamage_le _ _).trans (State.lifesteal_le _ _ _ _)

/-! ### 奥秘 -/

theorem State.Le.foldlPair {α β : Type} (g : State × β → α → State × β)
    (hg : ∀ x a, State.Le x.1 (g x a).1) : ∀ (l : List α) (x : State × β), State.Le x.1 (l.foldl g x).1
  | [], _ => State.Le.refl _
  | a :: as, x => (hg x a).trans (State.Le.foldlPair g hg as (g x a))

theorem State.destroy_le (s : State) (t : Target) : State.Le s (s.destroy t) := by
  cases t with
  | minion side i =>
    unfold State.destroy
    exact s.le_modify side _ fun q =>
      Player.le_updateAt q (fun m : Minion => { m with hp := 0 }) (fun _ => Minion.Le.same rfl rfl (Nat.le_of_eq rfl)) i
  | hero side => exact State.Le.refl s

theorem State.secretEffect_le (s : State) (a : SecretAction) (it : Option Target) (d : Target) :
    State.Le s (s.secretEffect a it d).1 := by
  unfold State.secretEffect
  split
  · exact State.le_opp _ _ (Player.summonToken_le _ _)
  · exact State.destroy_le _ _
  · exact State.dealDamage_le _ _ _
  · exact Effect.applyAs_le .enemy _ s
  · exact State.Le.refl s

theorem State.springSecret_le (s : State) (x : Secret) (it : Option Target) (d : Target) :
    State.Le s (s.springSecret x it d).1 :=
  (s.le_opp _ (Player.le_secrets _ _)).trans (State.secretEffect_le _ _ _ _)

theorem State.fireSecrets_le (s : State) (f : Secret → Bool) (it : Option Target) (d : Target) :
    State.Le s (s.fireSecrets f it d).1 := by
  unfold State.fireSecrets
  refine State.Le.foldlPair _ (fun acc x => ?_) _ (s, d)
  split
  · exact State.springSecret_le _ _ _ _
  · exact State.Le.refl _

theorem State.fireSecretsOn_le (s : State) (tr : SecretTrigger) (it : Option Target) :
    State.Le s (s.fireSecretsOn tr it) := s.fireSecrets_le _ _ _

theorem State.attackSecrets_le (s : State) (a d : Target) (b : Bool) :
    State.Le s (s.attackSecrets a d b).1 := s.fireSecrets_le _ _ _

theorem State.counterspell_le {s s' : State} (h : s.counterspell = some s') : State.Le s s' := by
  unfold State.counterspell at h
  split at h
  · cases h; exact s.le_opp _ (Player.le_secrets _ _)
  · cases h

theorem State.beforeSpell_le (s : State) : State.Le s s.beforeSpell :=
  (s.fireSecretsOn_le _ _).trans (State.fireEvent_le _ _ _)

theorem State.afterSpell_le (s : State) : State.Le s s.afterSpell :=
  (s.fireSecretsOn_le _ _).trans (State.fireEvent_le _ _ _)

/-- 施放法术满足框架关系（法术本身满足的话） -/
theorem State.cast_le (s : State) (body : State → State) (hb : ∀ x, State.Le x (body x)) :
    State.Le s (s.cast body) := by
  unfold State.cast
  split
  · rename_i s' h
    exact State.counterspell_le h
  · exact ((s.beforeSpell_le).trans (hb _)).trans (State.afterSpell_le _)

theorem State.afterPlay_le (s : State) : State.Le s s.afterPlay := by
  unfold State.afterPlay
  split
  · exact s.fireSecretsOn_le _ _
  · exact State.Le.refl s

/-- 攻击：标记攻击者之后的部分满足框架关系 -/
theorem State.doAttack_le_marked (s : State) (m : Minion) (ai : Nat) (d : Target) :
    State.Le (s.markAttacked ai) (s.doAttack m ai d) := by
  have h₁ := (State.attackSecrets_le (s.markAttacked ai) (.minion .friendly ai) d true).trans
    (State.firePending_le _)
  unfold State.doAttack
  dsimp only
  split
  · split
    · exact (h₁.trans (State.fireAt_le _ _ _ _)).trans (State.combat_le _ _ _ _)
    · exact h₁.trans (State.fireAt_le _ _ _ _)
  · exact h₁

theorem State.doAttack_le (s : State) (m : Minion) (ai : Nat) (d : Target) :
    State.Le s (s.doAttack m ai d) :=
  (s.markAttacked_le ai).trans (s.doAttack_le_marked m ai d)

/-- 光环只改攻击力，不改剩余的攻击次数 -/
theorem Player.boosted_attacksLeft (p : Player) (i : Nat) (m : Minion) :
    (p.boosted i m).attacksLeft = m.attacksLeft := rfl

theorem State.heroCombat_le (s : State) (d : Target) : State.Le s (s.heroCombat d) := by
  unfold State.heroCombat
  split
  · split
    · exact State.Le.refl s
    · exact (((s.strikeMinion_le _ _ _ _).trans (State.dealDamage_le _ _ _)).trans
        (State.lifesteal_le _ _ _ _)).trans (State.lifesteal_le _ _ _ _)
  · exact (s.dealDamage_le _ _).trans (State.lifesteal_le _ _ _ _)

theorem State.wearWeapon_le (s : State) : State.Le s s.wearWeapon := by
  unfold State.wearWeapon
  split
  · split
    · exact s.destroyWeapon_le
    · exact s.le_me _ (Player.le_weapon _ _)
  · exact State.Le.refl s

theorem State.markHeroAttacked_le (s : State) : State.Le s s.markHeroAttacked := by
  exact s.le_me _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_succ _, id⟩

theorem State.useHeroPower_le (s : State) (hp : HeroPower) (t : Option Target) :
    State.Le s (s.useHeroPower hp t) := by
  unfold State.useHeroPower
  have h₁ : State.Le s { s with me := { s.me.pay hp.cost with heroPowerUsed := true } } := by
    exact s.le_me _ ⟨Nat.sub_le _ _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, fun _ => rfl⟩
  refine h₁.trans (State.Le.trans ?_ (Effect.applyOpt_le _ _ _))
  split
  · exact State.equip_le _ _
  · exact State.Le.refl _

/-! ### 推论 -/

theorem State.Le.me_mana {s t : State} (h : State.Le s t) : t.me.mana ≤ s.me.mana := h.me.mana

/-- 场面上限：开始时不超过 7 个，之后也不超过 7 个 -/
theorem State.Le.me_board {s t : State} (h : State.Le s t) (hs : s.me.board.length ≤ maxBoard) :
    t.me.board.length ≤ maxBoard := by
  have := h.me.len
  omega

/-! ## 安静的操作：随从数、受伤次数都不增加 -/

/-- 局面 `t` 和 `s` 相比，双方场上的随从数、没结算的受伤次数都没有增加 -/
structure State.Calm (s t : State) : Prop where
  me : t.me.board.length ≤ s.me.board.length
  opp : t.opp.board.length ≤ s.opp.board.length
  dmg : dmgCount t.me.board + dmgCount t.opp.board ≤ dmgCount s.me.board + dmgCount s.opp.board

theorem State.Calm.refl (s : State) : State.Calm s s := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem State.Calm.trans {a b c : State} (h₁ : State.Calm a b) (h₂ : State.Calm b c) : State.Calm a c :=
  ⟨Nat.le_trans h₂.me h₁.me, Nat.le_trans h₂.opp h₁.opp, Nat.le_trans h₂.dmg h₁.dmg⟩

theorem State.Calm.foldl {α : Type} (g : State → α → State) (hg : ∀ x a, State.Calm x (g x a)) :
    ∀ (l : List α) (s : State), State.Calm s (l.foldl g s)
  | [], s => State.Calm.refl s
  | a :: as, s => (hg s a).trans (State.Calm.foldl g hg as (g s a))

/-- 场上的随从不变 -/
theorem State.calm_of_boards {s t : State} (h₁ : t.me.board = s.me.board) (h₂ : t.opp.board = s.opp.board) :
    State.Calm s t :=
  ⟨Nat.le_of_eq (by rw [h₁]), Nat.le_of_eq (by rw [h₂]), Nat.le_of_eq (by rw [h₁, h₂])⟩

theorem State.calm_modify (s : State) (side : Side) (f : Player → Player)
    (h₁ : ∀ p, (f p).board.length ≤ p.board.length) (h₂ : ∀ p, dmgCount (f p).board ≤ dmgCount p.board) :
    State.Calm s (s.modifyPlayer side f) := by
  cases side
  · have := h₂ s.me
    exact ⟨h₁ s.me, Nat.le_refl _,
      show dmgCount (f s.me).board + dmgCount s.opp.board ≤ dmgCount s.me.board + dmgCount s.opp.board by omega⟩
  · have := h₂ s.opp
    exact ⟨Nat.le_refl _, h₁ s.opp,
      show dmgCount s.me.board + dmgCount (f s.opp).board ≤ dmgCount s.me.board + dmgCount s.opp.board by omega⟩

theorem dmgCount_updateAt (f : Minion → Minion) (hf : ∀ m, (f m).damaged = m.damaged) (l : List Minion)
    (i : Nat) : dmgCount (updateAt f l i) = dmgCount l := sum_map_updateAt_eq _ f hf l i

theorem Player.drawOne_board (p : Player) : p.drawOne.board = p.board := by
  unfold Player.drawOne
  split
  · exact Player.damageHero_board _ _
  · split <;> rfl

theorem Player.drawN_board (n : Nat) : ∀ p : Player, (p.drawN n).board = p.board := by
  induction n with
  | zero => intro p; rfl
  | succ n ih => intro p; exact (ih _).trans p.drawOne_board

/-- 不碰随从的效果：结算前后场上的随从完全一样 -/
def Effect.BoardFree (e : Effect) : Prop :=
  ∀ s : State, (e.apply none s).me.board = s.me.board ∧ (e.apply none s).opp.board = s.opp.board

theorem Effect.BoardFree.applyAs {e : Effect} (h : e.BoardFree) (side : Side) (s : State) :
    State.Calm s (e.applyAs side s) := by
  cases side
  · exact State.calm_of_boards (h s).1 (h s).2
  · exact State.calm_of_boards (h s.swap).2 (h s.swap).1

theorem Effect.draw_boardFree (n : Nat) : (Effect.draw n).BoardFree :=
  fun s => ⟨Player.drawN_board n s.me, rfl⟩

theorem Effect.gainArmor_boardFree (n : Nat) : (Effect.gainArmor n).BoardFree := fun _ => ⟨rfl, rfl⟩

theorem Effect.heroOnly_boardFree (mine : Bool) (hits : List Hit) :
    (Effect.all (if mine then .myHeroOnly else .enemyHeroOnly) hits).BoardFree := by
  intro s
  cases mine
  · exact ⟨rfl, Hit.onPlayerAll_board hits s.opp⟩
  · exact ⟨Hit.onPlayerAll_board hits s.me, rfl⟩

/-- 安静的触发器效果（不召唤）不改变随从数和受伤次数 -/
theorem State.react_calm (s : State) (side : Side) (i : Nat) (r : Reaction) (hq : r.quiet = true) :
    State.Calm s (s.react side i r) := by
  cases r with
  | gain a h =>
    unfold State.react
    refine s.calm_modify side _ (fun p => Nat.le_of_eq (updateAt_length _ _ _)) (fun p => ?_)
    exact Nat.le_of_eq (dmgCount_updateAt (fun m : Minion => m.buff a h) (fun _ => rfl) _ _)
  | gainTemp a =>
    unfold State.react
    refine s.calm_modify side _ (fun p => Nat.le_of_eq (updateAt_length _ _ _)) (fun p => ?_)
    exact Nat.le_of_eq (dmgCount_updateAt (Hit.onMinion (.tempAtk a)) (fun _ => rfl) _ _)
  | draw n => exact (Effect.draw_boardFree n).applyAs side s
  | gainArmor n => exact (Effect.gainArmor_boardFree n).applyAs side s
  | hero mine hits => exact (Effect.heroOnly_boardFree mine hits).applyAs side s
  | summon n t => simp [Reaction.quiet] at hq
  | area g hits => simp [Reaction.quiet] at hq

theorem State.reactN_calm (side : Side) (i : Nat) (r : Reaction) (hq : r.quiet = true) (k : Nat) :
    ∀ s : State, State.Calm s (s.reactN side i r k) := by
  induction k with
  | zero => exact State.Calm.refl
  | succ k ih => intro s; exact (s.react_calm side i r hq).trans (ih _)

theorem State.fireCountAt_calm (s₀ : State) (side : Side) (count : Minion → Event → Nat)
    (s : State) (i : Nat) : State.Calm s (s₀.fireCountAt side count true s i) := by
  unfold State.fireCountAt
  split
  · split
    · split
      · rename_i h
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
        exact State.reactN_calm _ _ _ h.2 _ s
      · exact State.Calm.refl s
    · exact State.Calm.refl s
  · exact State.Calm.refl s

theorem State.fireCounted_calm (s : State) (count : Side → Minion → Event → Nat) :
    State.Calm s (s.fireCounted count true) :=
  (State.Calm.foldl _ (s.fireCountAt_calm .friendly (count .friendly)) _ s).trans
    (State.Calm.foldl _ (s.fireCountAt_calm .enemy (count .enemy)) _ _)

theorem State.fireDeaths_calm (s : State) (nm no : Nat) : State.Calm s (s.fireDeaths nm no) :=
  s.fireCounted_calm _

theorem dmgCount_map (f : Minion → Minion) (hf : ∀ m, (f m).damaged = m.damaged) (l : List Minion) :
    dmgCount (l.map f) = dmgCount l := sum_map_map_eq _ f hf l

theorem State.calm_players (s : State) (f : Player → Player)
    (h₁ : ∀ p, (f p).board.length ≤ p.board.length) (h₂ : ∀ p, dmgCount (f p).board ≤ dmgCount p.board) :
    State.Calm s { me := f s.me, opp := f s.opp } := by
  have := h₂ s.me
  have := h₂ s.opp
  exact ⟨h₁ s.me, h₁ s.opp,
    show dmgCount (f s.me).board + dmgCount (f s.opp).board ≤ dmgCount s.me.board + dmgCount s.opp.board by omega⟩

theorem State.fireHeal_calm (s : State) : State.Calm s s.fireHeal := by
  unfold State.fireHeal
  split
  · exact State.Calm.refl s
  · refine (s.fireCounted_calm _).trans (State.calm_players _ Player.clearHeal ?_ ?_)
    · intro p; simp [Player.clearHeal]
    · intro p
      exact Nat.le_of_eq (dmgCount_map (fun m : Minion => { m with healed := 0 }) (fun _ => rfl) p.board)

theorem State.fireSummon_calm (s : State) : State.Calm s s.fireSummon := by
  unfold State.fireSummon
  split
  · exact State.Calm.refl s
  · refine (s.fireCounted_calm _).trans (State.calm_players _ Player.clearFresh ?_ ?_)
    · intro p; simp [Player.clearFresh]
    · intro p
      exact Nat.le_of_eq (dmgCount_map (fun m : Minion => { m with fresh := false }) (fun _ => rfl) p.board)

/-- 结算完受伤、治疗、召唤触发器之后，没有还没结算的受伤次数 -/
theorem State.firePending_dmg (s : State) :
    dmgCount s.firePending.me.board + dmgCount s.firePending.opp.board = 0 := by
  have h := (s.fireDamage.fireHeal_calm.trans (State.fireSummon_calm _)).dmg
  have := s.fireDamage_dmg
  unfold State.firePending
  omega

/-- 没有受伤次数时，`firePending` 是安静的 -/
theorem State.firePending_calm (s : State) (h : dmgCount s.me.board + dmgCount s.opp.board = 0) :
    State.Calm s s.firePending := by
  unfold State.firePending State.fireDamage
  rw [ite_eq_left h]
  exact s.fireHeal_calm.trans (State.fireSummon_calm _)

theorem State.fireAll_none (side : Side) :
    ∀ (l : List Minion) (s : State), (∀ m ∈ l, m.deathrattle = none) → s.fireAll side l = s
  | [], s, _ => rfl
  | m :: ms, s, h => by
    have hm := h m (List.mem_cons_self ..)
    simp only [State.fireAll, State.fireDeathrattle, hm]
    exact State.fireAll_none side ms s fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Player.rebornAll_none :
    ∀ (l : List Minion) (p : Player), (∀ m ∈ l, m.reborn = none) → l.foldl Player.rebornOne p = p
  | [], p, _ => rfl
  | m :: ms, p, h => by
    have hm := h m (List.mem_cons_self ..)
    simp only [List.foldl_cons, Player.rebornOne, hm]
    exact Player.rebornAll_none ms p fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem State.rebornAll_none (s : State) (side : Side) (l : List Minion) (h : ∀ m ∈ l, m.reborn = none) :
    s.rebornAll side l = s := by
  unfold State.rebornAll
  cases side
  · show { s with me := l.foldl Player.rebornOne s.me } = s; rw [Player.rebornAll_none l _ h]
  · show { s with opp := l.foldl Player.rebornOne s.opp } = s; rw [Player.rebornAll_none l _ h]

end Hearthstone

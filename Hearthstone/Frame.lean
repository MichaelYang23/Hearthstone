import Hearthstone.Rules

/-!
# 框架关系：操作只会让局面「变小」

很多性质（法力只减不增、场面上限、死亡结算一定会结束、一回合的动作数有上界）
都依赖同一件事：除了「打出随从」以外，引擎里的每个操作，对双方的每一方都
* 不增加法力；
* 不增加有亡语的随从数（衍生物没有亡语）；
* 场上的随从数不超过 `max (原来的随从数) 7`（召唤最多把场面补到 7 个）；
* 不增加「手牌数 + 牌库数」（抽牌只是把牌从牌库移到手牌，或者爆掉）；
* 不增加剩余的攻击次数之和（衍生物有召唤失调、没有冲锋和突袭，剩余攻击次数为 0）。

这里把它定义成一个关系 `State.Le s t`（读作「`t` 不超过 `s`」），
对每个操作证明一次，其他文件直接使用。
-/

namespace Hearthstone

/-! ## 剩余的攻击次数、手牌 + 牌库 -/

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

/-- 场上所有随从剩余的攻击次数之和 -/
def potential : List Minion → Nat
  | [] => 0
  | m :: ms => m.attacksLeft + potential ms

theorem potential_append (l₁ l₂ : List Minion) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := by
  induction l₁ with
  | nil => simp only [potential, List.nil_append]; omega
  | cons m ms ih => simp only [potential, List.cons_append, ih]; omega

theorem potential_singleton_le (m : Minion) : potential [m] ≤ 2 := by
  have := m.attacksLeft_le
  simp only [potential]
  omega

theorem potential_filter_le (p : Minion → Bool) (l : List Minion) :
    potential (l.filter p) ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · simp only [potential]; omega
    · simp only [potential]; omega

/-- 手牌数 + 牌库数 -/
def Player.cards (p : Player) : Nat := p.hand.length + p.deck.length

/-! ## 亡语数、受伤次数 -/

theorem drCount_cons (m : Minion) (l : List Minion) :
    drCount (m :: l) = (if m.deathrattle.isSome then 1 else 0) + drCount l := by
  unfold drCount
  rw [List.filter_cons]
  split <;> simp_all <;> omega

theorem drCount_append (l₁ l₂ : List Minion) : drCount (l₁ ++ l₂) = drCount l₁ + drCount l₂ := by
  simp [drCount, List.filter_append]

theorem drCount_filter_le (p : Minion → Bool) (l : List Minion) :
    drCount (l.filter p) ≤ drCount l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · rw [drCount_cons, drCount_cons]; omega
    · rw [drCount_cons]; omega

/-- 有亡语的随从，要么活着、要么死了 -/
theorem drCount_split (l : List Minion) :
    drCount (l.filter fun m => decide (0 < m.hp)) + drCount (l.filter Minion.isDead) = drCount l := by
  induction l with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons, List.filter_cons, drCount_cons]
    by_cases h : m.hp = 0
    · have h1 : decide (0 < m.hp) = false := by simp [h]
      have h2 : m.isDead = true := by simp [Minion.isDead, h]
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [drCount_cons]
      omega
    · have h1 : decide (0 < m.hp) = true := by simp; omega
      have h2 : m.isDead = false := by simp [Minion.isDead, h]
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [drCount_cons]
      omega

theorem drCount_eq_zero {l : List Minion} (h : drCount l = 0) : ∀ m ∈ l, m.deathrattle = none := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons x xs ih =>
    rw [drCount_cons] at h
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · cases hd : m.deathrattle with
      | none => rfl
      | some e => simp [hd] at h
    · exact ih (by omega) m hm

theorem dmgCount_cons (m : Minion) (l : List Minion) :
    dmgCount (m :: l) = m.damaged + dmgCount l := by
  simp [dmgCount]

theorem dmgCount_filter_le (p : Minion → Bool) (l : List Minion) :
    dmgCount (l.filter p) ≤ dmgCount l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · rw [dmgCount_cons, dmgCount_cons]; omega
    · rw [dmgCount_cons]; omega

theorem dmgCount_clearDamage (p : Player) : dmgCount p.clearDamage.board = 0 := by
  unfold Player.clearDamage
  dsimp only
  induction p.board with
  | nil => rfl
  | cons m ms ih => rw [List.map_cons, dmgCount_cons, ih]

/-- 结算完受伤触发器之后，没有还没结算的受伤次数 -/
theorem State.fireDamage_dmg (s : State) :
    dmgCount s.fireDamage.me.board + dmgCount s.fireDamage.opp.board = 0 := by
  by_cases h : dmgCount s.me.board + dmgCount s.opp.board = 0
  · rw [State.fireDamage, ite_eq_left h]; exact h
  · rw [State.fireDamage, ite_eq_right h]
    dsimp only
    rw [dmgCount_clearDamage, dmgCount_clearDamage]

/-! ## 随从、玩家、局面上的关系 -/

/-- 随从 `m'` 不超过 `m`：亡语不变，剩余攻击次数不增加 -/
structure Minion.Le (m m' : Minion) : Prop where
  dr : m'.deathrattle = m.deathrattle
  left : m'.attacksLeft ≤ m.attacksLeft

theorem Minion.Le.refl (m : Minion) : Minion.Le m m := ⟨rfl, Nat.le_refl _⟩

theorem Minion.Le.trans {a b c : Minion} (h₁ : Minion.Le a b) (h₂ : Minion.Le b c) :
    Minion.Le a c := ⟨h₂.dr.trans h₁.dr, Nat.le_trans h₂.left h₁.left⟩

/-- 玩家 `q` 不超过 `p` -/
structure Player.Le (p q : Player) : Prop where
  mana : q.mana ≤ p.mana
  dr : drCount q.board ≤ drCount p.board
  len : q.board.length ≤ max p.board.length maxBoard
  cards : q.cards ≤ p.cards
  pot : potential q.board ≤ potential p.board

theorem Player.Le.refl (p : Player) : Player.Le p p :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _⟩

theorem Player.Le.trans {a b c : Player} (h₁ : Player.Le a b) (h₂ : Player.Le b c) :
    Player.Le a c := by
  have := h₁.len
  have := h₂.len
  exact ⟨Nat.le_trans h₂.mana h₁.mana, Nat.le_trans h₂.dr h₁.dr, by omega,
    Nat.le_trans h₂.cards h₁.cards, Nat.le_trans h₂.pot h₁.pot⟩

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

theorem drCount_map_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    ∀ l : List Minion, drCount (l.map f) ≤ drCount l
  | [] => Nat.le_refl _
  | m :: ms => by
    have := drCount_map_le f hf ms
    rw [List.map_cons, drCount_cons, drCount_cons, (hf m).dr]
    omega

theorem potential_map_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    ∀ l : List Minion, potential (l.map f) ≤ potential l
  | [] => Nat.le_refl _
  | m :: ms => by
    have := potential_map_le f hf ms
    have := (hf m).left
    simp only [List.map_cons, potential]
    omega

theorem drCount_updateAt_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    ∀ (l : List Minion) (i : Nat), drCount (updateAt f l i) ≤ drCount l
  | [], _ => Nat.le_refl _
  | m :: ms, 0 => by
    simp only [updateAt]
    rw [drCount_cons, drCount_cons, (hf m).dr]
    exact Nat.le_refl _
  | m :: ms, i + 1 => by
    have := drCount_updateAt_le f hf ms i
    simp only [updateAt]
    rw [drCount_cons, drCount_cons]
    omega

theorem potential_updateAt_le (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    ∀ (l : List Minion) (i : Nat), potential (updateAt f l i) ≤ potential l
  | [], _ => Nat.le_refl _
  | m :: ms, 0 => by
    have := (hf m).left
    simp only [updateAt, potential]
    omega
  | m :: ms, i + 1 => by
    have := potential_updateAt_le f hf ms i
    simp only [updateAt, potential]
    omega

/-! ### 玩家上的引理 -/

/-- 只改英雄和场上随从的操作 -/
theorem Player.le_board (p : Player) (h : Hero) (l : List Minion)
    (h1 : drCount l ≤ drCount p.board) (h2 : potential l ≤ potential p.board)
    (h3 : l.length ≤ max p.board.length maxBoard) :
    Player.Le p { p with hero := h, board := l } :=
  ⟨Nat.le_refl _, h1, h3, Nat.le_refl _, h2⟩

theorem Player.le_hero (p : Player) (h : Hero) : Player.Le p { p with hero := h } :=
  Player.le_board p h p.board (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_left _ _)

theorem Player.le_map (p : Player) (h : Hero) (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m)) :
    Player.Le p { p with hero := h, board := p.board.map f } :=
  Player.le_board p h _ (drCount_map_le f hf _) (potential_map_le f hf _)
    (by rw [List.length_map]; exact Nat.le_max_left _ _)

theorem Player.le_updateAt (p : Player) (f : Minion → Minion) (hf : ∀ m, Minion.Le m (f m))
    (i : Nat) : Player.Le p { p with board := updateAt f p.board i } :=
  Player.le_board p p.hero _ (drCount_updateAt_le f hf _ _) (potential_updateAt_le f hf _ _)
    (by rw [updateAt_length]; exact Nat.le_max_left _ _)

theorem Player.le_filter (p : Player) (q : Minion → Bool) :
    Player.Le p { p with board := p.board.filter q } :=
  Player.le_board p p.hero _ (drCount_filter_le q _) (potential_filter_le q _)
    (Nat.le_trans (List.length_filter_le ..) (Nat.le_max_left _ _))

theorem Player.drawOne_le (p : Player) : Player.Le p p.drawOne := by
  unfold Player.drawOne
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, by simp [Player.cards], Nat.le_refl _⟩
  · rename_i c rest hd
    split
    · refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _⟩
      simp [Player.cards, hd]
      omega
    · refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _⟩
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
    refine ⟨Nat.le_refl _, ?_, ?_, Nat.le_refl _, ?_⟩
    · show drCount (p.board ++ [Minion.ofToken t]) ≤ _
      rw [drCount_append]
      exact Nat.le_of_eq (by simp [drCount, Minion.ofToken])
    · show (p.board ++ [Minion.ofToken t]).length ≤ _
      simp only [List.length_append, List.length_singleton]
      omega
    · show potential (p.board ++ [Minion.ofToken t]) ≤ _
      rw [potential_append]
      simp [potential, Minion.ofToken_attacksLeft]
  · exact Player.Le.refl p

theorem Player.summonTokens_le (t : Token) (n : Nat) : ∀ p : Player, Player.Le p (p.summonTokens t n) := by
  induction n with
  | zero => exact Player.Le.refl
  | succ n ih => intro p; exact (Player.summonToken_le p t).trans (ih _)

theorem Player.clearDamage_le (p : Player) : Player.Le p p.clearDamage :=
  Player.le_map p p.hero _ (fun _ => ⟨rfl, Nat.le_refl _⟩)

theorem Player.removeDead_le (p : Player) : Player.Le p p.removeDead := Player.le_filter p _

/-! ### 随从上的引理 -/

theorem Minion.takeDamage_le (m : Minion) (n : Nat) : Minion.Le m (m.takeDamage n) := by
  unfold Minion.takeDamage
  split
  · exact Minion.Le.refl _
  · split
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_refl _⟩

theorem Minion.strike_le (m : Minion) (n : Nat) (p : Bool) : Minion.Le m (m.strike n p) := by
  unfold Minion.strike
  split
  · exact Minion.Le.refl _
  · split
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_refl _⟩

theorem Hit.onMinion_le (x : Hit) (m : Minion) : Minion.Le m (x.onMinion m) := by
  cases x with
  | damage n => exact Minion.takeDamage_le m n
  | _ => exact ⟨rfl, Nat.le_refl _⟩

theorem Hit.onMinionAll_le (hits : List Hit) : ∀ m : Minion, Minion.Le m (Hit.onMinionAll hits m) := by
  induction hits with
  | nil => intro m; exact Minion.Le.refl m
  | cons x xs ih =>
    intro m
    have h := ih (x.onMinion m)
    simp only [Hit.onMinionAll, List.foldl_cons] at h ⊢
    exact (Hit.onMinion_le x m).trans h

theorem Minion.buff_le (m : Minion) (a h : Nat) : Minion.Le m (m.buff a h) := ⟨rfl, Nat.le_refl _⟩

theorem Minion.markAttacked_le (m : Minion) :
    Minion.Le m { m with attacks := m.attacks + 1, stealth := false } := by
  refine ⟨rfl, ?_⟩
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
  | hero side => unfold State.hitTarget; exact s.le_modify side _ fun q => Player.le_hero q _
  | minion side i =>
    unfold State.hitTarget
    exact s.le_modify side _ fun q => Player.le_updateAt q _ (Hit.onMinionAll_le hits) i

theorem Player.hitAll_le (p : Player) (a b : Bool) (hits : List Hit) : Player.Le p (p.hitAll a b hits) := by
  unfold Player.hitAll
  cases b
  · exact Player.le_hero p _
  · exact Player.le_map p _ _ (Hit.onMinionAll_le hits)

theorem State.hitGroup_le (s : State) (g : Group) (hits : List Hit) : State.Le s (s.hitGroup g hits) :=
  ⟨Player.hitAll_le _ _ _ _, Player.hitAll_le _ _ _ _⟩

theorem State.dealDamage_le (s : State) (t : Target) (n : Nat) : State.Le s (s.dealDamage t n) := by
  cases t with
  | hero side => unfold State.dealDamage; exact s.le_modify side _ fun q => Player.le_hero q _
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

theorem State.fireEvent_le (s : State) (side : Side) (ev : Event) : State.Le s (s.fireEvent side ev) :=
  State.Le.foldl _ (fun x i => x.fireAt_le side ev i) _ s

theorem State.fireDamageAt_le (s₀ : State) (side : Side) (s : State) (i : Nat) :
    State.Le s (s₀.fireDamageAt side s i) := by
  unfold State.fireDamageAt
  split
  · split
    · exact State.reactN_le _ _ _ _ s
    · exact State.Le.refl s
  · exact State.Le.refl s

theorem State.fireDamage_le (s : State) : State.Le s s.fireDamage := by
  unfold State.fireDamage
  split
  · exact State.Le.refl s
  · dsimp only
    have h₁ := State.Le.foldl _ (State.fireDamageAt_le s .friendly) (List.range s.me.board.length) s
    have h₂ := State.Le.foldl _ (State.fireDamageAt_le s .enemy) (List.range s.opp.board.length)
      ((List.range s.me.board.length).foldl (s.fireDamageAt .friendly) s)
    exact h₁.trans (h₂.trans ⟨Player.clearDamage_le _, Player.clearDamage_le _⟩)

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

theorem State.deathRound_le (s : State) : State.Le s s.deathRound :=
  (s.removeDead_le.trans ((State.fireAll_le _ _ _).trans (State.fireAll_le _ _ _))).trans
    (State.fireDamage_le _)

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

theorem State.settle_le (s : State) : State.Le s s.settle := s.fireDamage_le.trans (State.cleanup_le _)

/-! ### 出牌、攻击 -/

theorem State.spend_le (s : State) (i : Nat) (c : Card) : State.Le s (s.spend i c) := by
  refine s.le_me _ ⟨Nat.sub_le _ _, Nat.le_refl _, Nat.le_max_left _ _, ?_, Nat.le_refl _⟩
  simp only [Player.cards, List.length_eraseIdx]
  split <;> omega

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

theorem State.doAttack_le (s : State) (m : Minion) (ai : Nat) (d : Target) :
    State.Le s (s.doAttack m ai d) :=
  ((s.markAttacked_le ai).trans (State.fireAt_le _ _ _ _)).trans (State.combat_le _ _ _ _)

/-! ### 推论 -/

theorem State.Le.me_mana {s t : State} (h : State.Le s t) : t.me.mana ≤ s.me.mana := h.me.mana

/-- 场面上限：开始时不超过 7 个，之后也不超过 7 个 -/
theorem State.Le.me_board {s t : State} (h : State.Le s t) (hs : s.me.board.length ≤ maxBoard) :
    t.me.board.length ≤ maxBoard := by
  have := h.me.len
  omega

end Hearthstone

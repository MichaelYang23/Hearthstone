import YuGiOh.TurnBound

/-!
# 游戏王：规则定理

`Rules.lean` 把规则写成了一个可执行的函数 `State.step`。这个文件证明这个函数确实满足游戏王规则书里的
那些「一句话规则」。这些定理不是对某几个局面测试出来的，而是对**所有**局面、**所有**动作序列成立。
动作序列里双方的动作交替出现（谁有优先权谁行动），所以这些定理对**对方的任何应对**（连锁、陷阱、手坑）都成立。

* **通常召唤每回合最多一次**（`State.run_normalSummons_le_one`）：任何合法的动作序列里，
  通常召唤和盖放加起来最多一次；这回合已经通常召唤过的话，一次也没有（`State.run_no_normalSummon`）。
* **解放的数量**（`State.summon_tributes`）：通常召唤或盖放一只 `L` 星怪兽，解放的怪兽正好是 `tributesFor L` 只，
  它们进了墓地（装备在它们身上的卡也从魔法与陷阱区进了墓地，所以「墓地 + 魔法与陷阱区」的卡数正好多了解放的数目）；
  之后自己场上的怪兽数是原来的数目减去解放的数目再加 1。
* **先攻的第一个回合不能战斗**（`State.firstTurn_no_attack`）：任何合法的动作序列里都没有攻击。
* **「不能宣言攻击」**（`State.cannotAttack_no_attack`，威吓咆哮）：生效之后这回合再也没有攻击宣言。
* **怪兽区最多 5 只**（`State.run_monsters_le`）：一开始双方都不超过 5 只的话，怎么打
  （包括用死者苏生苏生对方墓地的怪兽）都不会超过。
* **连锁的咒文速度**（`State.run_chain_speeds`）：后加入连锁的每一环速度都不低于它下面的那一环，
  并且至少是 2：通常魔法只能是连锁 1，反击陷阱上面只能连锁反击陷阱。
* **对方总是可以放弃**（`State.opp_can_pass`）：轮到对方有优先权时一定是在响应窗口里，放弃总是合法的，
  所以「对方怎么应对都输」不是空洞的。
* **战斗伤害**（攻击力、守备力是伤害计算时的数值 `State.atkOf`、`State.defOf`，包括装备卡、场地魔法的修正）：
  攻击表示之间，攻击力高的一方破坏对方并造成差值的伤害（`State.fight_attack`）；
  攻击守备表示的怪兽，没有贯穿（自己的能力或者装备卡给的）就不给对方造成战斗伤害（`State.fight_defense_no_damage`），
  有贯穿时造成攻击力超过守备力的数值（`State.fight_piercing`），攻击力低于守备力时自己受到差值的伤害
  （`State.fight_rebound`）；对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击（`State.direct_attack_cond`）。
* **栗子球、和睦的使者**：这次战斗不受伤害，或者对方这回合不受战斗伤害的话，伤害计算不改变对方的基本分
  （`State.damageCalc_no_damage`）；对方的怪兽这回合不会被战斗破坏的话，伤害计算之后一只也不少
  （`State.damageCalc_protected`）。
-/

namespace YuGiOh

/-! ## 列表小引理 -/

theorem length_updateAt {α : Type} (f : α → α) : ∀ (l : List α) (i : Nat),
    (updateAt f l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by simp [updateAt, length_updateAt f xs n]

theorem length_pickIdxs_add_dropIdxs {α : Type} (idxs : List Nat) : ∀ (l : List α) (base : Nat),
    (pickIdxs idxs l base).length + (dropIdxs idxs l base).length = l.length
  | [], _ => rfl
  | _ :: xs, b => by
    have := length_pickIdxs_add_dropIdxs idxs xs (b + 1)
    simp only [pickIdxs, dropIdxs]
    split <;> simp <;> omega

theorem pickIdxs_nil {α : Type} : ∀ (l : List α) (b : Nat), pickIdxs [] l b = []
  | [], _ => rfl
  | _ :: xs, b => by simp [pickIdxs, pickIdxs_nil xs]

/-- 编号已经小于当前位置的元素不会再被选到 -/
theorem pickIdxs_cons_lt {α : Type} (t : Nat) (rest : List Nat) : ∀ (l : List α) (b : Nat),
    t < b → pickIdxs (t :: rest) l b = pickIdxs rest l b
  | [], _, _ => rfl
  | _ :: xs, b, h => by
    have ih := pickIdxs_cons_lt t rest xs (b + 1) (by omega)
    have hne : b ≠ t := by omega
    simp [pickIdxs, ih, hne]

theorem strictlyIncreasing_cons : ∀ {t : Nat} {rest : List Nat},
    strictlyIncreasing (t :: rest) = true → strictlyIncreasing rest = true ∧ ∀ u ∈ rest, t < u
  | _, [], _ => ⟨rfl, by simp⟩
  | t, u :: rest, h => by
    simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := strictlyIncreasing_cons h.2
    refine ⟨h.2, ?_⟩
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h.1
    · have := h2 v hv
      omega

/-- 编号严格递增、都在范围里时，正好选出 `ts.length` 个元素 -/
theorem length_pickIdxs {α : Type} : ∀ (l : List α) (ts : List Nat) (b : Nat),
    strictlyIncreasing ts = true → (∀ t ∈ ts, b ≤ t ∧ t < b + l.length) →
    (pickIdxs ts l b).length = ts.length
  | [], [], _, _, _ => rfl
  | [], t :: _, _, _, h => by
    have := h t (by simp)
    simp at this
    omega
  | _ :: xs, [], b, _, _ => by simp [pickIdxs, pickIdxs_nil]
  | _ :: xs, t :: rest, b, hs, h => by
    obtain ⟨hs', hlt⟩ := strictlyIncreasing_cons hs
    have ht := h t (by simp)
    by_cases htb : t = b
    · subst htb
      have h1 : pickIdxs (t :: rest) xs (t + 1) = pickIdxs rest xs (t + 1) :=
        pickIdxs_cons_lt t rest xs (t + 1) (by omega)
      have ih := length_pickIdxs xs rest (t + 1) hs' (fun u hu => by
        have := hlt u hu
        have := h u (by simp [hu])
        simp only [List.length_cons] at this
        omega)
      simp [pickIdxs, h1, ih]
    · have hb : b ∉ t :: rest := by
        intro hm
        simp only [List.mem_cons] at hm
        rcases hm with h1 | h1
        · omega
        · have := hlt b h1
          omega
      have ih := length_pickIdxs xs (t :: rest) (b + 1) hs (fun u hu => by
        have := h u hu
        simp only [List.mem_cons] at hu
        simp only [List.length_cons] at this
        rcases hu with rfl | hu
        · omega
        · have := hlt u hu
          omega)
      simp [pickIdxs, hb, ih]

theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have := length_filter_add_not p xs
    cases h : p x <;> simp [h] <;> omega


/-! ## 效果结算不改变什么 -/

/-- 一名玩家在一次操作前后：这回合有没有通常召唤过不变，「不能宣言攻击」不会解除，怪兽不会变多 -/
structure Player.Le (p q : Player) : Prop where
  normalSummoned : q.normalSummoned = p.normalSummoned
  cannotAttack : p.cannotAttack = true → q.cannotAttack = true
  monsters : q.monsters.length ≤ p.monsters.length

theorem Player.Le.refl (p : Player) : p.Le p := ⟨rfl, id, Nat.le_refl _⟩

/-- 每一步（除了通常召唤和进入战斗阶段）都保持的性质 -/
structure State.Keeps (s t : State) : Prop where
  firstTurn : t.firstTurn = s.firstTurn
  phase : t.phase = s.phase ∨ t.phase = .main2
  normalSummoned : t.me.normalSummoned = s.me.normalSummoned
  cannotAttack : s.me.cannotAttack = true → t.me.cannotAttack = true
  meMonsters : s.me.monsters.length ≤ maxMonsters → t.me.monsters.length ≤ maxMonsters
  oppMonsters : s.opp.monsters.length ≤ maxMonsters → t.opp.monsters.length ≤ maxMonsters

/-- 效果结算、伤害计算还保持响应窗口、连锁和优先权 -/
structure State.Frame (s t : State) : Prop extends s.Keeps t where
  window : t.window = s.window
  chain : t.chain = s.chain
  priority : t.priority = s.priority
  passes : t.passes = s.passes

theorem State.Keeps.refl (s : State) : s.Keeps s := ⟨rfl, Or.inl rfl, rfl, id, id, id⟩

theorem State.Keeps.trans {s t u : State} (h1 : s.Keeps t) (h2 : t.Keeps u) : s.Keeps u where
  firstTurn := h2.firstTurn.trans h1.firstTurn
  phase := by
    rcases h2.phase with h | h
    · rw [h]; exact h1.phase
    · exact Or.inr h
  normalSummoned := h2.normalSummoned.trans h1.normalSummoned
  cannotAttack := fun h => h2.cannotAttack (h1.cannotAttack h)
  meMonsters := fun h => h2.meMonsters (h1.meMonsters h)
  oppMonsters := fun h => h2.oppMonsters (h1.oppMonsters h)

theorem State.Frame.refl (s : State) : s.Frame s := ⟨State.Keeps.refl s, rfl, rfl, rfl, rfl⟩

theorem State.Frame.trans {s t u : State} (h1 : s.Frame t) (h2 : t.Frame u) : s.Frame u :=
  ⟨h1.toKeeps.trans h2.toKeeps, h2.window.trans h1.window, h2.chain.trans h1.chain,
    h2.priority.trans h1.priority, h2.passes.trans h1.passes⟩

/-! 下面这些引理的形式都是「`s.Frame t` 推出 `s.Frame (操作 t)`」，用来一层层剥开（`frame_tac`）。 -/

theorem State.Frame.modifyPlayer {s t : State} {side : Side} {f : Player → Player}
    (hf : ∀ p : Player, p.Le (f p)) (h : s.Frame t) : s.Frame (t.modifyPlayer side f) := by
  refine h.trans ?_
  cases side with
  | mine =>
    exact ⟨⟨rfl, Or.inl rfl, (hf t.me).normalSummoned, (hf t.me).cannotAttack,
      fun h => Nat.le_trans (hf t.me).monsters h, id⟩, rfl, rfl, rfl, rfl⟩
  | opp =>
    exact ⟨⟨rfl, Or.inl rfl, rfl, id, id, fun h => Nat.le_trans (hf t.opp).monsters h⟩,
      rfl, rfl, rfl, rfl⟩

theorem Player.put_le (p : Player) (b : Bool) (cs : List Card) : p.Le (p.put b cs) := by
  unfold Player.put
  split
  · exact ⟨rfl, id, Nat.le_refl _⟩
  · exact ⟨rfl, id, Nat.le_refl _⟩

theorem Player.Le.put {p q : Player} (b : Bool) (cs : List Card) (h : p.Le q) : p.Le (q.put b cs) := by
  unfold Player.put
  split
  · exact ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩
  · exact ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩

theorem State.Frame.toGrave {s t : State} {side : Side} {ms : List Monster} {b : Bool}
    (h : s.Frame t) : s.Frame (t.toGrave side ms b) :=
  State.Frame.modifyPlayer (fun p => Player.put_le p _ _)
    (State.Frame.modifyPlayer (fun p => Player.put_le p _ _) h)

theorem State.Frame.dropMonsters {s t : State} {side : Side} {pred : Monster → Bool} {b : Bool}
    (h : s.Frame t) : s.Frame (t.dropMonsters side pred b) :=
  State.Frame.toGrave (State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.length_filter_le _ _⟩) h)

theorem State.Frame.dropSpellTraps {s t : State} {side : Side} {pred : SetCard → Bool} {b : Bool}
    (h : s.Frame t) : s.Frame (t.dropSpellTraps side pred b) :=
  State.Frame.modifyPlayer (fun _ => Player.Le.put _ _ ⟨rfl, fun h => h, Nat.le_refl _⟩) h

theorem State.Frame.detach {s t : State} {pred : SetCard → Bool} (h : s.Frame t) :
    s.Frame (t.detach pred) :=
  State.Frame.dropSpellTraps (State.Frame.dropSpellTraps h)

theorem State.Frame.removeMonsters {s t : State} {side : Side} {pred : Monster → Bool} {b : Bool}
    (h : s.Frame t) : s.Frame (t.removeMonsters side pred b) :=
  State.Frame.detach (State.Frame.dropMonsters h)

theorem State.Frame.removeSpellTraps {s t : State} {side : Side} {pred : SetCard → Bool} {b : Bool}
    (h : s.Frame t) : s.Frame (t.removeSpellTraps side pred b) :=
  State.Frame.removeMonsters (State.Frame.removeMonsters (State.Frame.dropSpellTraps h))

theorem State.Frame.updateMonster {s t : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (h : s.Frame t) : s.Frame (t.updateMonster side id f) :=
  State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, by simp⟩) h

theorem State.Frame.hurt {s t : State} {side : Side} {b : Attack} {n : Nat}
    (h : s.Frame t) : s.Frame (t.hurt side b n) := by
  unfold State.hurt
  split
  · exact h
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, Nat.le_refl _⟩) h

theorem State.Frame.battleDestroy {s t : State} {side : Side} {id : Nat}
    (h : s.Frame t) : s.Frame (t.battleDestroy side id) := by
  unfold State.battleDestroy
  split
  · exact h
  · exact State.Frame.removeMonsters h

theorem State.Frame.finishLink {s t : State} {l : Link} (h : s.Frame t) : s.Frame (t.finishLink l) := by
  unfold State.finishLink
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, Nat.le_refl _⟩) h
  · exact h

theorem State.Frame.setBattle {s t : State} {b : Option Attack} (h : s.Frame t) :
    s.Frame { t with battle := b } :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl⟩

theorem State.Frame.setNextId {s t : State} {n : Nat} (h : s.Frame t) :
    s.Frame { t with nextId := n } :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl⟩

/-- 把 `s.Frame (f (g s))` 这样的目标一层层拆开 -/
syntax "frame_tac" : tactic
macro_rules
  | `(tactic| frame_tac) => `(tactic| (
    repeat (first
      | with_reducible exact State.Frame.refl _
      | with_reducible refine State.Frame.modifyPlayer (fun _ => by
          with_unfolding_all first
            | exact ⟨rfl, fun h => h, Nat.le_refl _⟩
            | exact ⟨rfl, fun _ => rfl, Nat.le_refl _⟩
            | exact Player.put_le _ _ _) ?_
      | with_reducible refine State.Frame.toGrave ?_
      | with_reducible refine State.Frame.removeMonsters ?_
      | with_reducible refine State.Frame.removeSpellTraps ?_
      | with_reducible refine State.Frame.dropSpellTraps ?_
      | with_reducible refine State.Frame.detach ?_
      | with_reducible refine State.Frame.updateMonster ?_
      | with_reducible refine State.Frame.hurt ?_
      | with_reducible refine State.Frame.battleDestroy ?_
      | with_reducible refine State.Frame.finishLink ?_)))

theorem State.Frame.endAttack {s t : State} {endBattle : Bool} (h : s.Frame t) :
    s.Frame { t with battle := none, phase := if endBattle then .main2 else t.phase } := by
  refine h.trans ⟨⟨rfl, ?_, rfl, fun h => h, fun h => h, fun h => h⟩, rfl, rfl, rfl, rfl⟩
  cases endBattle
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 死者苏生：只有怪兽区有空位时才特殊召唤 -/
theorem State.Frame.reborn {s : State} {who side : Side} {i : Nat} {m : Monster}
    (hlt : (s.player who).monsters.length < maxMonsters) :
    s.Frame { (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).modifyPlayer who
      (fun p => { p with monsters := p.monsters ++ [m] }) with nextId := s.nextId + 1 } := by
  have h1 : s.Frame (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }) := by
    frame_tac
  have hl : ((s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).player who).monsters.length
      < maxMonsters := by
    cases side <;> cases who <;> exact hlt
  generalize (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }) = t at h1 hl
  refine h1.trans ?_
  cases who <;> refine ⟨⟨rfl, Or.inl rfl, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩ <;>
    simp only [State.modifyPlayer, State.player] at hl ⊢ <;> simp <;> omega

set_option maxHeartbeats 1000000 in
/-- 效果结算不改变框架 -/
theorem State.resolve_frame (s : State) (who : Side) (e : Effect) (r : Option Ref) :
    s.Frame (s.resolve who e r) := by
  cases e with
  | destroyMonsters a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> frame_tac
  | destroySpellTraps a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> frame_tac
  | reborn own =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    split
    · split
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact State.Frame.reborn hok.2
      · frame_tac
    · frame_tac
  | negateAttack endBattle reward =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    split
    · split
      · cases reward <;> simp only <;> frame_tac <;> exact State.Frame.endAttack (State.Frame.refl _)
      · frame_tac
    · frame_tac
  | noBattleDamage =>
    simp only [State.resolve]
    split
    · exact State.Frame.setBattle (State.Frame.refl _)
    · frame_tac
  | removeAttacker banish burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    split <;> frame_tac
  | _ =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      frame_tac

theorem State.Frame.place {s t : State} {who : Side} {c : Card} {src a : Option Nat} (h : s.Frame t) :
    s.Frame (t.place who c src a) := by
  unfold State.place
  dsimp only
  have h1 : s.Frame (if c.kind.isField = true then
      t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) else t) := by
    split
    · exact State.Frame.dropSpellTraps h
    · exact h
  generalize (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) else t) = t' at h1
  exact State.Frame.setNextId (State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, Nat.le_refl _⟩) h1)

theorem State.Frame.settle {s t u : State} {l : Link} (h : s.Frame t) : s.Frame (t.settle u l) := by
  unfold State.settle
  split
  · split
    · split
      · exact State.Frame.place h
      · exact State.Frame.finishLink h
    · exact State.Frame.finishLink h
  · exact h

theorem State.resolveLink_frame (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    s.Frame (s.resolveLink neg pos l).1 := by
  unfold State.resolveLink
  split
  · frame_tac
  · split
    · refine State.Frame.finishLink ?_
      split
      · frame_tac
      · exact State.Frame.refl _
    · exact State.Frame.settle (State.resolve_frame _ _ _ _)

theorem State.resolveChain_frame (ls : List Link) :
    ∀ (s : State) (neg : List Nat), s.Frame (s.resolveChain neg ls) := by
  induction ls with
  | nil => intro s neg; exact State.Frame.refl _
  | cons l ls ih =>
    intro s neg
    exact (State.resolveLink_frame s neg ls.length l).trans (ih _ _)

theorem State.fight_frame (s : State) (b : Attack) (a d : Monster) : s.Frame (s.fight b a d) := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;> frame_tac

theorem State.damageCalc_frame (s : State) (b : Attack) : s.Frame (s.damageCalc b) := by
  unfold State.damageCalc
  split
  · split
    · frame_tac
    · split
      · exact State.fight_frame _ _ _ _
      · exact State.Frame.refl _
  · exact State.Frame.refl _

/-! ## 每一步保持什么 -/

theorem State.Keeps.ctrl {s t : State} (h : s.Keeps t) (b : Option Attack) (w : Option Event)
    (c : List Link) (p : Side) (n : Nat) :
    s.Keeps { t with battle := b, window := w, chain := c, priority := p, passes := n } :=
  h.trans ⟨rfl, Or.inl rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem State.closeWindow_keeps (s : State) : s.Keeps s.closeWindow := by
  have h0 := (State.resolveChain_frame s.chain s []).toKeeps
  unfold State.closeWindow
  dsimp only
  generalize s.resolveChain [] s.chain = s1 at h0
  have h1 := h0.ctrl s1.battle none [] .mine 0
  split
  · exact h1
  · split
    · exact h1.ctrl _ _ _ _ _
    · split
      · split
        · exact h1.ctrl _ _ _ _ _
        · exact h1.ctrl _ _ _ _ _
      · exact (h1.trans (State.damageCalc_frame _ _).toKeeps).ctrl _ _ _ _ _

theorem State.pass_keeps {s x : State} (h : s.pass = some x) : s.Keeps x := by
  unfold State.pass at h
  split at h
  · contradiction
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact (State.Keeps.refl s).ctrl _ _ _ _ _
    · simp only [Option.some.injEq] at h
      subst h
      exact State.closeWindow_keeps s

theorem Player.payFor_le (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    p.Le (p.payFor fromHand i c) := by
  have h1 : (c.kind.cost.pay p).normalSummoned = p.normalSummoned := by cases c.kind.cost <;> rfl
  have h2 : (c.kind.cost.pay p).cannotAttack = p.cannotAttack := by cases c.kind.cost <;> rfl
  have h3 : (c.kind.cost.pay p).monsters = p.monsters := by cases c.kind.cost <;> rfl
  unfold Player.payFor
  cases fromHand <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨h1, fun h => h2 ▸ h, by rw [h3]; exact Nat.le_refl _⟩
  · split
    · exact ⟨h1, fun h => h2 ▸ h, by simp [h3]⟩
    · exact ⟨h1, fun h => h2 ▸ h, by simp [h3]⟩

theorem State.activateFrom_keeps {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    (h : s.activateFrom fromHand i t = some x) : s.Keeps x := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · unfold State.activateCard at h
    split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Option.some.injEq] at h
            subst h
            unfold State.pushLink
            exact (State.Frame.modifyPlayer (fun p => Player.payFor_le p _ _ _)
              (State.Frame.refl s)).toKeeps.ctrl _ _ _ _ _
      · contradiction

@[simp] theorem Player.put_monsters (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).monsters = p.monsters := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.put_normalSummoned (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).normalSummoned = p.normalSummoned := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.put_cannotAttack (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).cannotAttack = p.cannotAttack := by
  unfold Player.put; split <;> rfl

/-- 解放的选择合法时，正好解放 `ts.length` 只怪兽，剩下 `怪兽数 - ts.length` 只 -/
theorem State.tributeOk_lengths {s : State} {level : Nat} {ts : List Nat}
    (h : s.tributeOk level ts = true) :
    (pickIdxs ts s.me.monsters).length = tributesFor level ∧
      (dropIdxs ts s.me.monsters).length + tributesFor level = s.me.monsters.length ∧
      s.me.monsters.length - tributesFor level < maxMonsters := by
  simp only [State.tributeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hinc, hall⟩, hlen⟩, hroom⟩ := h
  have hp := length_pickIdxs s.me.monsters ts 0 hinc (fun t ht => ⟨Nat.zero_le _, by
    have := hall t ht
    omega⟩)
  have hs := length_pickIdxs_add_dropIdxs ts s.me.monsters 0
  refine ⟨by omega, by omega, by omega⟩

/-- 通常召唤和盖放的结果 -/
theorem State.normalSummon_facts {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    x.firstTurn = s.firstTurn ∧ x.phase = s.phase ∧ s.me.normalSummoned = false ∧
      x.me.normalSummoned = true ∧ x.me.cannotAttack = s.me.cannotAttack ∧
      x.me.monsters.length ≤ maxMonsters ∧ x.opp.monsters = s.opp.monsters := by
  unfold State.normalSummon at h
  split at h
  · rename_i hmain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmain
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | trap _ _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · rename_i hok
          have hl := State.tributeOk_lengths hok
          simp only [Option.some.injEq] at h
          subst h
          split <;> refine ⟨rfl, rfl, hmain.2, rfl, rfl, ?_, rfl⟩ <;>
            simp only [State.openWindow, State.toGrave, State.detach, State.dropSpellTraps,
              State.modifyPlayer, Side.other, Player.put_monsters, List.length_append, List.length_cons,
              List.length_nil] <;>
            unfold maxMonsters at * <;> omega
        · contradiction
  · contradiction

theorem State.changePosition_keeps {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    s.Keeps x := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      have h1 : s.Keeps (s.modifyPlayer .mine fun p =>
          { p with monsters := updateAt (fun m => { m with pos := m.pos.flip, posChanged := true }) p.monsters i }) :=
        by
          refine (State.Frame.modifyPlayer ?_ (State.Frame.refl s)).toKeeps
          intro p; exact ⟨rfl, fun h => h, by simp [length_updateAt]⟩
      split
      · exact h1.ctrl _ _ _ _ _
      · exact h1
    · contradiction

theorem State.attack_keeps {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    s.Keeps x ∧ s.phase = .battle ∧ s.me.cannotAttack = false := by
  unfold State.attack at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
    cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, hp.1, hp.2⟩
          have h1 : s.Keeps (s.modifyPlayer .mine fun p =>
              { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }) :=
            by
              refine (State.Frame.modifyPlayer ?_ (State.Frame.refl s)).toKeeps
              intro p; exact ⟨rfl, fun h => h, by simp [length_updateAt]⟩
          exact h1.ctrl _ _ _ _ _
        · contradiction
      · contradiction
  · contradiction

/-- 这个动作是通常召唤或盖放 -/
def Action.isNormalSummon : Action → Bool
  | .summon _ _ => true
  | .set _ _ => true
  | _ => false

/-- 这个动作是宣言攻击 -/
def Action.isAttack : Action → Bool
  | .attack _ _ => true
  | _ => false

/-- 一步之后的局面和之前的关系 -/
structure State.StepFacts (a : Action) (s t : State) : Prop where
  /-- 是不是先攻的第一个回合不变 -/
  firstTurn : t.firstTurn = s.firstTurn
  /-- 阶段不变，或者进入了主要阶段 2，或者（不是先攻的第一个回合）进入了战斗阶段 -/
  phase : t.phase = s.phase ∨ t.phase = .main2 ∨ (a = .toBattle ∧ s.firstTurn = false)
  normalSummoned : a.isNormalSummon = false → t.me.normalSummoned = s.me.normalSummoned
  /-- 通常召唤和盖放：之前这回合没有通常召唤过，之后通常召唤过了 -/
  summoned : a.isNormalSummon = true → s.me.normalSummoned = false ∧ t.me.normalSummoned = true
  /-- 「不能宣言攻击」不会解除 -/
  cannotAttack : s.me.cannotAttack = true → t.me.cannotAttack = true
  /-- 宣言攻击：只能在战斗阶段，并且没有被「不能宣言攻击」限制 -/
  attack : a.isAttack = true → s.phase = .battle ∧ s.me.cannotAttack = false
  meMonsters : s.me.monsters.length ≤ maxMonsters → t.me.monsters.length ≤ maxMonsters
  oppMonsters : s.opp.monsters.length ≤ maxMonsters → t.opp.monsters.length ≤ maxMonsters

theorem State.Keeps.facts {s t : State} {a : Action} (h : s.Keeps t) (hs : a.isNormalSummon = false)
    (ha : a.isAttack = false) : State.StepFacts a s t where
  firstTurn := h.firstTurn
  phase := by
    rcases h.phase with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  normalSummoned := fun _ => h.normalSummoned
  summoned := fun h' => by rw [hs] at h'; contradiction
  cannotAttack := h.cannotAttack
  attack := fun h' => by rw [ha] at h'; contradiction
  meMonsters := h.meMonsters
  oppMonsters := h.oppMonsters

theorem State.summon_stepFacts {s x : State} {a : Action} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) (ha : a.isNormalSummon = true) (hb : a.isAttack = false) :
    State.StepFacts a s x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := State.normalSummon_facts h
  exact ⟨h1, Or.inl h2, fun h => by rw [ha] at h; contradiction, fun _ => ⟨h3, h4⟩,
    fun h => h5 ▸ h, fun h => by rw [hb] at h; contradiction, fun _ => h6, fun h => h7 ▸ h⟩

/-- **每一步**（任何一方的任何合法动作）之后的局面和之前的关系 -/
theorem State.step_facts {s s' : State} {a : Action} (h : s.step a = some s') : State.StepFacts a s s' := by
  have hc := State.step_core h
  cases a with
  | pass => exact (State.pass_keeps hc).facts rfl rfl
  | activate i t => exact (State.activateFrom_keeps hc).facts rfl rfl
  | activateSet i t => exact (State.activateFrom_keeps hc).facts rfl rfl
  | summon i ts =>
    simp only [State.stepCore] at hc
    split at hc
    · exact State.summon_stepFacts hc rfl rfl
    · contradiction
  | set i ts =>
    simp only [State.stepCore] at hc
    split at hc
    · exact State.summon_stepFacts hc rfl rfl
    · contradiction
  | changePosition i =>
    simp only [State.stepCore] at hc
    split at hc
    · exact (State.changePosition_keeps hc).facts rfl rfl
    · contradiction
  | attack i t =>
    simp only [State.stepCore] at hc
    split at hc
    · obtain ⟨hk, hp, hca⟩ := State.attack_keeps hc
      exact ⟨hk.firstTurn, by rcases hk.phase with h | h <;> simp [h], fun _ => hk.normalSummoned,
        fun h => by simp [Action.isNormalSummon] at h, hk.cannotAttack, fun _ => ⟨hp, hca⟩,
        hk.meMonsters, hk.oppMonsters⟩
    · contradiction
  | toBattle =>
    simp only [State.stepCore] at hc
    split at hc
    · simp only [State.turnAction] at hc
      split at hc
      · rename_i hp
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
        simp only [Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hp.2⟩), fun _ => rfl, fun h => by simp [Action.isNormalSummon] at h,
          fun h => h, fun h => by simp [Action.isAttack] at h, fun h => h, fun h => h⟩
      · contradiction
    · contradiction
  | toMain2 =>
    simp only [State.stepCore] at hc
    split at hc
    · simp only [State.turnAction] at hc
      split at hc
      · simp only [Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, Or.inr (Or.inl rfl), fun _ => rfl, fun h => by simp [Action.isNormalSummon] at h,
          fun h => h, fun h => by simp [Action.isAttack] at h, fun h => h, fun h => h⟩
      · contradiction
    · contradiction

/-! ## 规则定理：对任何合法的动作序列（双方的动作交替出现）都成立 -/

theorem State.run_cons {s t : State} {a : Action} {as : List Action} (h : s.run (a :: as) = some t) :
    ∃ s', s.step a = some s' ∧ s'.run as = some t := by
  simp only [State.run] at h
  cases hs : s.step a with
  | none => simp [hs] at h
  | some s' => exact ⟨s', rfl, by simpa [hs] using h⟩

/-- **通常召唤每回合最多一次**：任何合法的动作序列里（不管对方怎么响应），通常召唤和盖放加起来最多一次；
这回合已经通常召唤过的话，一次也没有。 -/
theorem State.run_normalSummons {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length + (if s.me.normalSummoned then 1 else 0) ≤ 1 := by
  induction as generalizing s with
  | nil => simp only [List.filter_nil, List.length_nil]; split <;> omega
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have ih := ih hr
    have hf := State.step_facts hs
    cases ha : a.isNormalSummon
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
      rw [hf.normalSummoned ha] at ih
      exact ih
    · obtain ⟨h1, h2⟩ := hf.summoned ha
      simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons, h1, h2,
        Bool.false_eq_true] at ih ⊢
      omega

theorem State.run_normalSummons_le_one {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length ≤ 1 := by
  have := State.run_normalSummons h
  omega

theorem State.run_no_normalSummon {s t : State} {as : List Action} (h : s.run as = some t)
    (hns : s.me.normalSummoned = true) : ∀ a ∈ as, a.isNormalSummon = false := by
  have := State.run_normalSummons h
  simp only [hns, ↓reduceIte] at this
  have h0 : (as.filter Action.isNormalSummon).length = 0 := by omega
  intro a ha
  cases hb : a.isNormalSummon
  · rfl
  · have : a ∈ as.filter Action.isNormalSummon := List.mem_filter.mpr ⟨ha, hb⟩
    simp_all

/-- **先攻的第一个回合不能战斗**：任何合法的动作序列里都没有攻击宣言，
结束时也不在战斗阶段 -/
theorem State.firstTurn_no_attack {s t : State} {as : List Action} (h : s.run as = some t)
    (hf : s.firstTurn = true) (hp : s.phase ≠ .battle) :
    (∀ a ∈ as, a.isAttack = false) ∧ t.phase ≠ .battle := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hp⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    have hna : a.isAttack = false := by
      cases hb : a.isAttack
      · rfl
      · exact absurd (hfa.attack hb).1 hp
    have hp' : s'.phase ≠ .battle := by
      rcases hfa.phase with h1 | h1 | ⟨-, h1⟩
      · rw [h1]; exact hp
      · rw [h1]; simp
      · rw [hf] at h1; contradiction
    obtain ⟨ih1, ih2⟩ := ih hr (hfa.firstTurn ▸ hf) hp'
    refine ⟨?_, ih2⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hna
    · exact ih1 b hb

/-- **「不能宣言攻击」**（威吓咆哮）：一旦生效，这回合剩下的任何合法动作序列里都没有攻击宣言 -/
theorem State.cannotAttack_no_attack {s t : State} {as : List Action} (h : s.run as = some t)
    (hc : s.me.cannotAttack = true) : ∀ a ∈ as, a.isAttack = false := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · cases hb' : b.isAttack
      · rfl
      · have := (hfa.attack hb').2
        rw [hc] at this
        contradiction
    · exact ih hr (hfa.cannotAttack hc) b hb

/-- **怪兽区最多 5 只**：一开始双方都不超过 5 只的话，怎么打（连锁、陷阱、苏生）都不会超过 -/
theorem State.run_monsters_le {s t : State} {as : List Action} (h : s.run as = some t)
    (h1 : s.me.monsters.length ≤ maxMonsters) (h2 : s.opp.monsters.length ≤ maxMonsters) :
    t.me.monsters.length ≤ maxMonsters ∧ t.opp.monsters.length ≤ maxMonsters := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨h1, h2⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    exact ih hr (hfa.meMonsters h1) (hfa.oppMonsters h2)

/-- 双方墓地和魔法与陷阱区的卡数之和 -/
def State.graveAndZones (s : State) : Nat :=
  s.me.grave.length + s.opp.grave.length + s.me.spellTraps.length + s.opp.spellTraps.length

/-- 送去墓地：双方墓地的卡加起来正好多了 `ms.length` 张，怪兽区和魔法与陷阱区不变 -/
theorem State.toGrave_mine_graves (s : State) (ms : List Monster) :
    (s.toGrave .mine ms false).graveAndZones = s.graveAndZones + ms.length ∧
    (s.toGrave .mine ms false).me.monsters = s.me.monsters := by
  have := length_filter_add_not (fun m : Monster => m.foreign) ms
  simp only [State.graveAndZones, State.toGrave, State.modifyPlayer, Side.other, Player.put,
    Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map]
  exact ⟨by omega, trivial⟩

/-- 魔法与陷阱区的卡送去墓地：双方墓地和魔法与陷阱区的卡数之和不变，怪兽区不变 -/
theorem State.dropSpellTraps_graves (s : State) (side : Side) (pred : SetCard → Bool) :
    (s.dropSpellTraps side pred).graveAndZones = s.graveAndZones ∧
    (s.dropSpellTraps side pred).me.monsters = s.me.monsters := by
  have h1 := length_filter_add_not pred s.me.spellTraps
  have h2 := length_filter_add_not pred s.opp.spellTraps
  cases side <;>
    simp only [State.graveAndZones, State.dropSpellTraps, State.modifyPlayer, Player.put,
      Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map] <;>
    exact ⟨by omega, trivial⟩

theorem State.detach_graves (s : State) (pred : SetCard → Bool) :
    (s.detach pred).graveAndZones = s.graveAndZones ∧ (s.detach pred).me.monsters = s.me.monsters := by
  have h1 := State.dropSpellTraps_graves s .mine pred
  have h2 := State.dropSpellTraps_graves (s.dropSpellTraps .mine pred) .opp pred
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **解放的数量**：通常召唤或盖放一只 `L` 星怪兽，正好解放 `tributesFor L` 只怪兽，它们进了墓地
（装备在它们身上的卡也从魔法与陷阱区送去墓地，所以「墓地 + 魔法与陷阱区」的卡数正好多了解放的数目）；
之后自己场上的怪兽数是原来的数目减去解放的数目再加 1 -/
theorem State.summon_tributes {s s' : State} {i : Nat} {ts : List Nat} {c : Card}
    {spec : MonsterSpec}
    (h : s.step (.summon i ts) = some s' ∨ s.step (.set i ts) = some s')
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) :
    (pickIdxs ts s.me.monsters).length = tributesFor spec.level ∧
      s'.me.monsters.length + tributesFor spec.level = s.me.monsters.length + 1 ∧
      s'.graveAndZones = s.graveAndZones + tributesFor spec.level := by
  suffices key : ∀ pos, s.normalSummon i ts pos = some s' →
      (pickIdxs ts s.me.monsters).length = tributesFor spec.level ∧
      s'.me.monsters.length + tributesFor spec.level = s.me.monsters.length + 1 ∧
      s'.graveAndZones = s.graveAndZones + tributesFor spec.level by
    rcases h with h | h <;>
    · have hc := State.step_core h
      simp only [State.stepCore] at hc
      split at hc
      · exact key _ hc
      · contradiction
  intro pos h
  unfold State.normalSummon at h
  split at h
  · rw [hc] at h
    simp only [hk] at h
    split at h
    · rename_i hok
      obtain ⟨hp, hd, -⟩ := State.tributeOk_lengths hok
      simp only [Option.some.injEq] at h
      subst h
      let s1 := s.modifyPlayer .mine fun p =>
          { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                   normalSummoned := true }
      have hg := State.toGrave_mine_graves s1 (pickIdxs ts s.me.monsters)
      have hd := State.detach_graves (s1.toGrave .mine (pickIdxs ts s.me.monsters) false)
        (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))
      generalize (s1.toGrave .mine (pickIdxs ts s.me.monsters) false).detach
        (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id)) = s2 at hd
      have h1 : s1.graveAndZones = s.graveAndZones := rfl
      have h1m : s1.me.monsters = dropIdxs ts s.me.monsters := rfl
      rw [hg.2, h1m] at hd
      rw [hg.1, h1] at hd
      split <;>
      · simp only [State.graveAndZones, State.openWindow, State.modifyPlayer, List.length_append,
          List.length_cons, List.length_nil, hd.2] at hd ⊢
        refine ⟨hp, by omega, by omega⟩
    · contradiction
  · contradiction

/-! ## 连锁的形状 -/

/-- 连锁合法：每一环（列表里靠前的是后加入的）的咒文速度都不低于它下面的每一环，并且至少是 2。
也就是说，速度 1 的卡（通常魔法）只能是连锁 1；反击陷阱（速度 3）上面只能连锁反击陷阱。 -/
def ChainOk (ls : List Link) : Prop := ls.Pairwise fun l l' => l'.speed ≤ l.speed ∧ 2 ≤ l.speed

/-- 局面良好：没有响应窗口时没有连锁、回合玩家有优先权；连锁合法 -/
structure State.WF (s : State) : Prop where
  idle : s.window = none → s.chain = [] ∧ s.priority = .mine
  chain : ChainOk s.chain

theorem State.setup_WF (me opp : Player) (ft : Bool) : (State.setup me opp ft).WF :=
  ⟨fun _ => ⟨rfl, rfl⟩, List.Pairwise.nil⟩

@[simp] theorem State.modifyPlayer_window (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).window = s.window := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_chain (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).chain = s.chain := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_priority (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).priority = s.priority := by cases side <;> rfl

theorem State.closeWindow_ctl (s : State) :
    s.closeWindow.chain = [] ∧ s.closeWindow.priority = .mine := by
  unfold State.closeWindow
  dsimp only
  generalize s.resolveChain [] s.chain = s1
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · split
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · have hf := State.damageCalc_frame
          { s1 with chain := [], window := none, priority := .mine, passes := 0 } ‹_›
        exact ⟨hf.chain, hf.priority⟩

theorem State.pass_WF {s x : State} (hs : s.WF) (h : s.pass = some x) : x.WF := by
  unfold State.pass at h
  split at h
  · contradiction
  · rename_i w hw
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun h' => by simp [hw] at h', hs.chain⟩
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := State.closeWindow_ctl s
      exact ⟨fun _ => ⟨h1, h2⟩, h1 ▸ List.Pairwise.nil⟩

/-- 速度 1 的卡（通常魔法）只能在开放状态下发动 -/
theorem CardKind.speed_one {s : State} {who : Side} {fromHand : Bool} {k : CardKind}
    (hk : k.speed < 2) (ht : s.timingOk who fromHand k = true) : s.window = none := by
  cases k with
  | monster _ => simp [CardKind.speed] at hk
  | trap c _ _ _ _ => cases c <;> simp [CardKind.speed] at hk
  | spell q _ _ _ =>
    cases q <;> simp [CardKind.speed] at hk <;> simp_all [State.timingOk, State.isOpen]

theorem State.pushLink_WF {s : State} {fromHand : Bool} {i : Nat} {c : Card} {e : Effect}
    {r : Option Ref} {src : Option Nat} {t : Option Target} (hs : s.WF)
    (hc : s.canActivate fromHand c t = true) : (s.pushLink fromHand i c e r src).WF := by
  simp only [State.canActivate, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, -⟩, ht⟩, hsp⟩, -⟩ := hc
  refine ⟨fun h => by simp [State.pushLink] at h, ?_⟩
  simp only [State.pushLink]
  refine List.Pairwise.cons ?_ hs.chain
  intro l' hl'
  have hok := hs.chain
  cases hch : s.chain with
  | nil => rw [hch] at hl'; contradiction
  | cons h tl =>
    rw [hch] at hl' hok
    have htop : s.topSpeed = h.speed := by simp [State.topSpeed, hch]
    refine ⟨?_, ?_⟩
    · show l'.speed ≤ c.kind.speed
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · omega
      · have := ((List.pairwise_cons.mp hok).1 l' hl').1
        omega
    · show 2 ≤ c.kind.speed
      apply Classical.byContradiction
      intro hlt
      have hw := CardKind.speed_one (Nat.lt_of_not_le hlt) ht
      have := (hs.idle hw).1
      rw [hch] at this
      contradiction

theorem State.activateFrom_WF {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    (hs : s.WF) (h : s.activateFrom fromHand i t = some x) : x.WF := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · unfold State.activateCard at h
    split at h
    · contradiction
    · split at h
      · rename_i hc
        split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Option.some.injEq] at h
            subst h
            exact State.pushLink_WF hs hc
      · contradiction

@[simp] theorem State.toGrave_window (s : State) (side : Side) (ms : List Monster) (b : Bool) :
    (s.toGrave side ms b).window = s.window := by simp [State.toGrave]
@[simp] theorem State.toGrave_chain (s : State) (side : Side) (ms : List Monster) (b : Bool) :
    (s.toGrave side ms b).chain = s.chain := by simp [State.toGrave]
@[simp] theorem State.toGrave_priority (s : State) (side : Side) (ms : List Monster) (b : Bool) :
    (s.toGrave side ms b).priority = s.priority := by simp [State.toGrave]

/-- 回合玩家的动作不改变连锁；之后没有响应窗口的话，优先权也不变 -/
theorem State.turnAction_ctl {s x : State} {a : Action} (h : s.turnAction a = some x) :
    x.chain = s.chain ∧ (x.window = none → x.priority = s.priority) := by
  cases a with
  | summon i ts | set i ts =>
    simp only [State.turnAction, State.normalSummon] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            split <;> simp [State.openWindow, State.detach, State.dropSpellTraps]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | changePosition i =>
    simp only [State.turnAction, State.changePosition] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        split <;> simp [State.openWindow]
      · contradiction
    · contradiction
  | attack i t =>
    simp only [State.turnAction, State.attack] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp [State.openWindow]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | toBattle =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [State.openWindow]
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ => rfl⟩
    · contradiction
  | pass | activate _ _ | activateSet _ _ => simp [State.turnAction] at h

/-- **每一步都保持局面良好**：任何一方的任何合法动作之后，连锁仍然合法 -/
theorem State.step_WF {s s' : State} {a : Action} (hs : s.WF) (h : s.step a = some s') : s'.WF := by
  have hc := State.step_core h
  cases a with
  | pass => exact State.pass_WF hs hc
  | activate i t => exact State.activateFrom_WF hs hc
  | activateSet i t => exact State.activateFrom_WF hs hc
  | _ =>
    simp only [State.stepCore] at hc
    split at hc
    · rename_i ho
      simp only [Bool.and_eq_true, beq_iff_eq, State.isOpen, Option.isNone_iff_eq_none] at ho
      obtain ⟨hch, hp⟩ := hs.idle ho.1
      obtain ⟨h1, h2⟩ := State.turnAction_ctl hc
      exact ⟨fun hw => ⟨h1.trans hch, (h2 hw).trans hp⟩, by rw [h1, hch]; exact List.Pairwise.nil⟩
    · contradiction

theorem State.run_WF {s t : State} {as : List Action} (hs : s.WF) (h : s.run as = some t) : t.WF := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    exact h ▸ hs
  | cons a as ih =>
    obtain ⟨s', h1, h2⟩ := State.run_cons h
    exact ih (State.step_WF hs h1) h2

/-- **连锁的咒文速度**：从摆好的残局出发，不管双方怎么连锁，后加入的每一环的速度都不低于它下面的那一环，
并且至少是 2（通常魔法不能连锁，也不能被当成连锁 2 以上发动） -/
theorem State.run_chain_speeds {s t : State} {as : List Action} (hs : s.WF) (h : s.run as = some t) :
    ∀ l l' rest, t.chain = l :: l' :: rest → l'.speed ≤ l.speed ∧ 2 ≤ l.speed := by
  intro l l' rest hc
  have := (State.run_WF hs h).chain
  rw [hc] at this
  exact (List.pairwise_cons.mp this).1 l' (List.mem_cons_self ..)

/-- **对方总是可以放弃**：轮到对方有优先权时，一定是在响应窗口里，放弃（`pass`）总是合法的。
所以「对方怎么应对都输」的证明里，对方至少有一种应对，不是空洞的。 -/
theorem State.opp_can_pass {s : State} (hs : s.WF) (hp : s.priority = .opp) (hg : s.gameOver = false) :
    ∃ s', s.step .pass = some s' := by
  apply State.pass_ok _ hg
  cases hw : s.window with
  | none => rw [(hs.idle hw).2] at hp; contradiction
  | some _ => rfl

/-! ## 战斗伤害 -/

theorem State.battleDestroy_opp (s : State) (side : Side) (id : Nat) :
    (s.battleDestroy side id).opp.lp = s.opp.lp ∧
      (s.battleDestroy side id).opp.noBattleDamage = s.opp.noBattleDamage ∧
      (s.battleDestroy side id).opp.battleProtected = s.opp.battleProtected := by
  unfold State.battleDestroy
  split
  · exact ⟨rfl, rfl, rfl⟩
  · cases side <;> simp [State.removeMonsters, State.dropMonsters, State.detach, State.dropSpellTraps, State.toGrave,
    State.modifyPlayer, Player.put, Side.other]

theorem State.battleDestroy_me (s : State) (side : Side) (id : Nat) :
    (s.battleDestroy side id).me.lp = s.me.lp ∧
      (s.battleDestroy side id).me.noBattleDamage = s.me.noBattleDamage := by
  unfold State.battleDestroy
  split
  · exact ⟨rfl, rfl⟩
  · cases side <;> simp [State.removeMonsters, State.dropMonsters, State.detach, State.dropSpellTraps, State.toGrave,
    State.modifyPlayer, Player.put, Side.other]

/-- 和睦的使者：战斗破坏不了受保护一方的怪兽 -/
theorem State.battleDestroy_protected (s : State) (id : Nat) (h : s.opp.battleProtected = true) :
    s.battleDestroy .opp id = s := by
  simp [State.battleDestroy, State.player, h]

theorem State.battleDestroy_mine_oppMonsters (s : State) (id : Nat) :
    (s.battleDestroy .mine id).opp.monsters = s.opp.monsters := by
  unfold State.battleDestroy
  split
  · rfl
  · simp [State.removeMonsters, State.dropMonsters, State.detach, State.dropSpellTraps, State.toGrave,
    State.modifyPlayer, Player.put, Side.other]

theorem State.updateMonster_opp (s : State) (side : Side) (id : Nat) (f : Monster → Monster) :
    (s.updateMonster side id f).opp.lp = s.opp.lp ∧
      (s.updateMonster side id f).opp.noBattleDamage = s.opp.noBattleDamage ∧
      (s.updateMonster side id f).opp.battleProtected = s.opp.battleProtected ∧
      (s.updateMonster side id f).opp.monsters.length = s.opp.monsters.length ∧
      (s.updateMonster side id f).me.lp = s.me.lp ∧
      (s.updateMonster side id f).me.noBattleDamage = s.me.noBattleDamage := by
  cases side <;> simp [State.updateMonster, State.modifyPlayer]

/-- 持续效果的修正只看魔法与陷阱区，改动怪兽不影响别的怪兽的修正 -/
theorem State.mods_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) : (s.updateMonster side id f).mods who m = s.mods who m := by
  cases side <;> rfl

theorem State.atkOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) : (s.updateMonster side id f).atkOf who m = s.atkOf who m := by
  simp only [State.atkOf, State.mods_updateMonster]

theorem State.defOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) : (s.updateMonster side id f).defOf who m = s.defOf who m := by
  simp only [State.defOf, State.mods_updateMonster]

theorem State.piercingOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) : (s.updateMonster side id f).piercingOf who m = s.piercingOf who m := by
  simp only [State.piercingOf, State.mods_updateMonster]

theorem State.hurt_opp (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).opp.noBattleDamage = s.opp.noBattleDamage ∧
      (s.hurt side b n).opp.battleProtected = s.opp.battleProtected ∧
      (s.hurt side b n).opp.monsters = s.opp.monsters ∧
      (s.hurt side b n).me.noBattleDamage = s.me.noBattleDamage := by
  unfold State.hurt
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · cases side <;> simp [State.modifyPlayer, Player.damage]

theorem State.hurt_mine_opp (s : State) (b : Attack) (n : Nat) : (s.hurt .mine b n).opp = s.opp := by
  unfold State.hurt
  split <;> rfl

theorem State.hurt_opp_me (s : State) (b : Attack) (n : Nat) : (s.hurt .opp b n).me = s.me := by
  unfold State.hurt
  split <;> rfl

/-- 对方受到的战斗伤害：这次战斗不受伤害（栗子球）或者对方这回合不受战斗伤害（和睦的使者）的话是 0 -/
theorem State.hurt_opp_lp (s : State) (b : Attack) (n : Nat) :
    (s.hurt .opp b n).opp.lp = if b.noDamage || s.opp.noBattleDamage then s.opp.lp else s.opp.lp - n := by
  cases h1 : b.noDamage <;> cases h2 : s.opp.noBattleDamage <;>
    simp [State.hurt, State.player, State.modifyPlayer, Player.damage, h1, h2]

theorem State.hurt_mine_lp (s : State) (b : Attack) (n : Nat) :
    (s.hurt .mine b n).me.lp = if s.me.noBattleDamage then s.me.lp else s.me.lp - n := by
  cases h2 : s.me.noBattleDamage <;>
    simp [State.hurt, State.player, State.modifyPlayer, Player.damage, h2]

/-- **攻击表示之间的战斗**：攻击力高的一方破坏对方的怪兽，差值是对方受到的战斗伤害。
攻击力是伤害计算时的数值 `State.atkOf`（原本的攻击力加上突进、装备卡、场地魔法这些修正）。 -/
theorem State.fight_attack (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hlt : s.atkOf .opp d < s.atkOf .mine a) (hb : b.noDamage = false)
    (hn : s.opp.noBattleDamage = false) :
    (s.fight b a d).opp.lp = s.opp.lp - (s.atkOf .mine a - s.atkOf .opp d) := by
  simp [State.fight, hpos, hlt, State.hurt_opp_lp, State.battleDestroy_opp, hb, hn]

/-- **攻击守备表示的怪兽**：没有贯穿（自己的能力或者装备卡给的）的话，不管胜负都不给对方造成战斗伤害 -/
theorem State.fight_defense_no_damage (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hp : s.piercingOf .mine a = false) : (s.fight b a d).opp.lp = s.opp.lp := by
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp only [State.fight, hd, State.piercingOf_updateMonster, hp]
    split
    · simp [State.battleDestroy_opp, State.updateMonster_opp]
    · split
      · rw [State.hurt_mine_opp, (State.updateMonster_opp ..).1]
      · exact (State.updateMonster_opp ..).1

/-- **贯穿**：攻击力超过守备力的部分作为战斗伤害。守备力是里侧的怪兽翻开之后的数值。 -/
theorem State.fight_piercing (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hp : s.piercingOf .mine a = true) (hlt : s.defOf .opp { d with pos := .defense } < s.atkOf .mine a)
    (hb : b.noDamage = false) (hn : s.opp.noBattleDamage = false) :
    (s.fight b a d).opp.lp = s.opp.lp - (s.atkOf .mine a - s.defOf .opp { d with pos := .defense }) := by
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp [State.fight, hd, hlt, hp, State.atkOf_updateMonster, State.defOf_updateMonster,
      State.piercingOf_updateMonster, State.hurt_opp_lp, State.battleDestroy_opp, State.updateMonster_opp,
      hb, hn]

/-- **反弹伤害**：攻击力低于对方守备力时，差值是自己受到的战斗伤害 -/
theorem State.fight_rebound (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hlt : s.atkOf .mine a < s.defOf .opp { d with pos := .defense }) (hn : s.me.noBattleDamage = false) :
    (s.fight b a d).me.lp = s.me.lp - (s.defOf .opp { d with pos := .defense } - s.atkOf .mine a) := by
  have hnot : ¬ s.defOf .opp { d with pos := .defense } < s.atkOf .mine a := by omega
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp [State.fight, hd, hlt, hnot, State.atkOf_updateMonster, State.defOf_updateMonster,
      State.hurt_mine_lp, State.updateMonster_opp, hn]

/-- **栗子球、和睦的使者（不受伤害）**：这次战斗不受伤害，或者对方这回合不受战斗伤害的话，
伤害计算不改变对方的基本分 -/
theorem State.damageCalc_no_damage (s : State) (b : Attack)
    (h : b.noDamage = true ∨ s.opp.noBattleDamage = true) : (s.damageCalc b).opp.lp = s.opp.lp := by
  have hc : ∀ t : State, t.opp.noBattleDamage = s.opp.noBattleDamage →
      (b.noDamage || t.opp.noBattleDamage) = true := by
    intro t ht
    rcases h with h | h <;> simp [h, ht]
  unfold State.damageCalc
  split
  · split
    · rw [State.hurt_opp_lp, ite_eq_left (hc s rfl)]
    · split
      · unfold State.fight
        split <;> dsimp only
        · split
          · rw [State.hurt_opp_lp, ite_eq_left (hc _ (State.battleDestroy_opp ..).2.1),
              (State.battleDestroy_opp ..).1]
          · split
            · rw [State.hurt_mine_opp, (State.battleDestroy_opp ..).1]
            · split
              · rfl
              · rw [(State.battleDestroy_opp ..).1, (State.battleDestroy_opp ..).1]
        · split
          · split
            · rw [State.hurt_opp_lp, ite_eq_left (hc _ (by
                rw [(State.battleDestroy_opp ..).2.1, (State.updateMonster_opp ..).2.1])),
                (State.battleDestroy_opp ..).1, (State.updateMonster_opp ..).1]
            · rw [(State.battleDestroy_opp ..).1, (State.updateMonster_opp ..).1]
          · split
            · rw [State.hurt_mine_opp, (State.updateMonster_opp ..).1]
            · exact (State.updateMonster_opp ..).1
      · rfl
  · rfl

/-- **和睦的使者（不被战斗破坏）**：对方的怪兽这回合不会被战斗破坏的话，伤害计算之后对方的怪兽一只也不少 -/
theorem State.damageCalc_protected (s : State) (b : Attack) (h : s.opp.battleProtected = true) :
    (s.damageCalc b).opp.monsters.length = s.opp.monsters.length := by
  unfold State.damageCalc
  split
  · split
    · rw [(State.hurt_opp ..).2.2.1]
    · split
      · unfold State.fight
        split
        · dsimp only
          split
          · rw [State.battleDestroy_protected _ _ h, (State.hurt_opp ..).2.2.1]
          · split
            · rw [State.hurt_mine_opp, State.battleDestroy_mine_oppMonsters]
            · split
              · rfl
              · rw [State.battleDestroy_mine_oppMonsters, State.battleDestroy_protected _ _ h]
        · rename_i d _ _ _
          have hu := State.updateMonster_opp s .opp d.id (fun m => { m with pos := .defense })
          dsimp only
          split
          · rw [State.battleDestroy_protected _ _ (hu.2.2.1.trans h)]
            split
            · rw [(State.hurt_opp ..).2.2.1, hu.2.2.2.1]
            · exact hu.2.2.2.1
          · split
            · rw [State.hurt_mine_opp, hu.2.2.2.1]
            · exact hu.2.2.2.1
      · rfl
  · rfl

/-- **直接攻击**：对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击 -/
theorem State.direct_attack_cond {s s' : State} {i : Nat} (h : s.step (.attack i none) = some s') :
    ∃ a, s.me.monsters[i]? = some a ∧ (s.opp.monsters = [] ∨ a.spec.directAttack = true) := by
  have hc := State.step_core h
  simp only [State.stepCore] at hc
  split at hc
  · simp only [State.turnAction, State.attack] at hc
    split at hc
    · cases ha : s.me.monsters[i]? with
      | none => simp [ha] at hc
      | some a =>
        rw [ha] at hc
        simp only at hc
        split at hc
        · split at hc
          · rename_i hx
            refine ⟨a, rfl, ?_⟩
            split at hx
            · rename_i hy
              simp only [Bool.or_eq_true, List.isEmpty_iff] at hy
              exact hy
            · contradiction
          · contradiction
        · contradiction
    · contradiction
  · contradiction

end YuGiOh

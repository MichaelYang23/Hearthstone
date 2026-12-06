import YuGiOh.Solver

/-!
# 游戏王：一回合内的动作数有上界，以及求解器的完备性

定义一个「预算」（`State.budget`）：

* 双方每张手卡、卡组里的每张卡、魔法与陷阱区里每张盖放着的卡：14
  （表侧表示留在场上的卡不能再发动，不计入）；
* 双方每只怪兽的「潜力」（`Monster.pot`）：剩余的攻击次数 × 5，还能手动改变表示形式时再加 3；
* 阶段的剩余步数 × 3（主要阶段 1 为 2、战斗阶段为 1、主要阶段 2 为 0）；
* 连锁上的每一环：11；
* 打开着的响应窗口：还没有人放弃时 2，有一方放弃了时 1；刚宣言攻击（还没到伤害计算）时再加 2。

证明了**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 发动：卡离开手卡或魔法与陷阱区（-14），加入连锁（+11），窗口重新开始（最多 +2）；
* 放弃：窗口的预算减 1；第二次放弃时连锁结算。每一环结算之后离开连锁（-11），
  效果最多让预算增加 10（死者苏生特殊召唤的怪兽最多带来 2 次攻击），其他效果只会让卡离场、
  在手卡和卡组之间移动，或者改变基本分、攻击力和表示形式；留在场上的卡表侧表示放回场上，不增加预算；
* 通常召唤：卡离开手卡（-14），新的怪兽最多带来 2 次攻击（+10），打开窗口（+2）；
* 改变表示形式（-3），反转召唤再打开窗口（+2）；进入下一个阶段（-3），进入战斗阶段再打开窗口（+2）；
* 宣言攻击：剩余攻击次数减一（-5），打开窗口（+2），刚宣言攻击（+2）；
  攻击宣言的窗口关闭、进入伤害计算的窗口时，「刚宣言攻击」的 2 变成新窗口的 2，旧窗口的 1 没有了。

于是双方任何合法的动作序列长度都不超过 `budget s`，博弈树的深度也不超过 `budget s`。
把搜索深度取成 `budget s`，求解器就**判定**了「回合玩家能不能赢」（`State.hasWin_iff`）。
-/

namespace YuGiOh

/-! ## 预算 -/

/-- 一只怪兽这回合还能带来的动作：剩余的攻击次数，还能不能手动改变表示形式 -/
def Monster.pot (m : Monster) : Nat :=
  5 * (m.spec.maxAttacks - m.attacks) + (if m.summoned || m.posChanged then 0 else 3)

def potential (l : List Monster) : Nat := (l.map Monster.pot).sum

def Phase.rank : Phase → Nat
  | .main1 => 2
  | .battle => 1
  | .main2 => 0

/-- 魔法与陷阱区里盖放着的卡的数量 -/
def faceDowns (l : List SetCard) : Nat := l.countP fun c => !c.faceUp

def Player.weight (p : Player) : Nat :=
  14 * (p.hand.length + p.deck.length + faceDowns p.spellTraps) + potential p.monsters

def State.battleBudget (s : State) : Nat :=
  match s.battle with
  | some b => if b.step == .declared then 2 else 0
  | none => 0

def State.windowBudget (s : State) : Nat :=
  match s.window with
  | some _ => if s.passes == 0 then 2 else 1
  | none => 0

/-- 和连锁、窗口无关的部分 -/
def State.core (s : State) : Nat :=
  s.me.weight + s.opp.weight + 3 * s.phase.rank + s.battleBudget

def State.budget (s : State) : Nat := s.core + 11 * s.chain.length + s.windowBudget

/-! ## 潜力 -/

theorem potential_cons (m : Monster) (l : List Monster) :
    potential (m :: l) = m.pot + potential l := by
  simp [potential]

theorem potential_append (l₁ l₂ : List Monster) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := by
  simp [potential, List.sum_append]

theorem potential_filter_le (l : List Monster) (f : Monster → Bool) :
    potential (l.filter f) ≤ potential l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp only [potential_cons] <;> omega

theorem potential_map_eq (l : List Monster) (f : Monster → Monster) (hf : ∀ m, (f m).pot = m.pot) :
    potential (l.map f) = potential l := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [potential_cons, hf, ih]

theorem potential_dropIdxs_le (idxs : List Nat) (l : List Monster) (base : Nat) :
    potential (dropIdxs idxs l base) ≤ potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs]
  | cons x xs ih =>
    have := ih (base + 1)
    simp only [dropIdxs]
    split <;> simp only [potential_cons] <;> omega

/-- 改动第 `i` 只怪兽：潜力之和的变化就是这只怪兽潜力的变化 -/
theorem potential_updateAt (f : Monster → Monster) {l : List Monster} {i : Nat} {m : Monster}
    (hm : l[i]? = some m) : potential (updateAt f l i) + m.pot = potential l + (f m).pot := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp only [updateAt, potential_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      simp only [updateAt, potential_cons]
      have := ih hm
      omega

/-- 这回合上场的怪兽不能改变表示形式，最多带来 2 次攻击 -/
theorem Monster.pot_summoned (m : Monster) (h : m.summoned = true) : m.pot ≤ 10 := by
  unfold Monster.pot MonsterSpec.maxAttacks
  simp only [h, Bool.true_or, ↓reduceIte]
  split <;> omega

/-! ## 盖放着的卡 -/

theorem faceDowns_filter_le (l : List SetCard) (f : SetCard → Bool) :
    faceDowns (l.filter f) ≤ faceDowns l :=
  (List.filter_sublist).countP_le

theorem faceDowns_append_faceUp (l : List SetCard) (c : SetCard) (h : c.faceUp = true) :
    faceDowns (l ++ [c]) = faceDowns l := by
  simp [faceDowns, List.countP_append, h]

theorem faceDowns_eraseIdx {l : List SetCard} {i : Nat} {c : SetCard} (hc : l[i]? = some c)
    (hf : c.faceUp = false) : faceDowns (l.eraseIdx i) + 1 = faceDowns l := by
  induction l generalizing i with
  | nil => simp at hc
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      simp [faceDowns, hf]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih hc
      simp only [faceDowns, List.eraseIdx_cons_succ, List.countP_cons] at this ⊢
      omega

/-! ## 各种操作对预算的影响 -/

theorem State.modifyPlayer_core_eq (s : State) (side : Side) (f : Player → Player)
    (h : ∀ p, (f p).weight = p.weight) : (s.modifyPlayer side f).core = s.core := by
  cases side <;> simp [State.core, State.modifyPlayer, State.battleBudget, h]

theorem State.modifyPlayer_core_le (s : State) (side : Side) (f : Player → Player)
    (h : ∀ p, (f p).weight ≤ p.weight) : (s.modifyPlayer side f).core ≤ s.core := by
  have := h s.me
  have := h s.opp
  cases side <;> simp only [State.core, State.modifyPlayer, State.battleBudget] <;> omega

theorem Player.put_weight (p : Player) (b : Bool) (cs : List Card) : (p.put b cs).weight = p.weight := by
  unfold Player.put
  split <;> rfl

theorem Player.draw_weight (p : Player) (n : Nat) : (p.draw n).weight = p.weight := by
  simp only [Player.draw, Player.weight, List.length_append, List.length_take, List.length_drop]
  omega

theorem State.toGrave_core (s : State) (side : Side) (ms : List Monster) (b : Bool) :
    (s.toGrave side ms b).core = s.core := by
  unfold State.toGrave
  rw [State.modifyPlayer_core_eq _ _ _ (fun p => Player.put_weight p _ _),
    State.modifyPlayer_core_eq _ _ _ (fun p => Player.put_weight p _ _)]

theorem State.dropMonsters_core (s : State) (side : Side) (pred : Monster → Bool) (b : Bool) :
    (s.dropMonsters side pred b).core ≤ s.core := by
  unfold State.dropMonsters
  rw [State.toGrave_core]
  apply State.modifyPlayer_core_le
  intro p
  have := potential_filter_le p.monsters (fun m => !pred m)
  simp only [Player.weight]
  omega

theorem State.dropSpellTraps_core (s : State) (side : Side) (pred : SetCard → Bool) (b : Bool) :
    (s.dropSpellTraps side pred b).core ≤ s.core := by
  unfold State.dropSpellTraps
  apply State.modifyPlayer_core_le
  intro p
  rw [Player.put_weight]
  have := faceDowns_filter_le p.spellTraps (fun c => !pred c)
  simp only [Player.weight]
  omega

theorem State.detach_core (s : State) (pred : SetCard → Bool) : (s.detach pred).core ≤ s.core :=
  Nat.le_trans (State.dropSpellTraps_core _ _ _ _) (State.dropSpellTraps_core _ _ _ _)

theorem State.removeMonsters_core (s : State) (side : Side) (pred : Monster → Bool) (b : Bool) :
    (s.removeMonsters side pred b).core ≤ s.core :=
  Nat.le_trans (State.detach_core _ _) (State.dropMonsters_core _ _ _ _)

theorem State.removeSpellTraps_core (s : State) (side : Side) (pred : SetCard → Bool) (b : Bool) :
    (s.removeSpellTraps side pred b).core ≤ s.core := by
  unfold State.removeSpellTraps
  dsimp only
  exact Nat.le_trans (State.removeMonsters_core _ _ _ _) (Nat.le_trans (State.removeMonsters_core _ _ _ _)
    (State.dropSpellTraps_core _ _ _ _))

theorem State.updateMonster_core (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot = m.pot) : (s.updateMonster side id f).core = s.core := by
  unfold State.updateMonster
  apply State.modifyPlayer_core_eq
  intro p
  simp only [Player.weight]
  rw [potential_map_eq]
  intro m
  split
  · exact hf m
  · rfl

theorem State.hurt_core (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).core = s.core := by
  unfold State.hurt
  split
  · rfl
  · exact State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)

theorem State.battleDestroy_core (s : State) (side : Side) (id : Nat) :
    (s.battleDestroy side id).core ≤ s.core := by
  unfold State.battleDestroy
  split
  · exact Nat.le_refl _
  · exact State.removeMonsters_core _ _ _ _

/-! 下面这些引理的形式都是「`s.core ≤ k` 推出 `(操作 s).core ≤ k`」，
用来把 `(f (g s)).core ≤ s.core + k` 这样的目标一层层拆开（`core_le`）。 -/

theorem State.core_modifyPlayer {s : State} {side : Side} {f : Player → Player} {k : Nat}
    (hf : ∀ p, (f p).weight = p.weight) (h : s.core ≤ k) : (s.modifyPlayer side f).core ≤ k := by
  rw [State.modifyPlayer_core_eq _ _ _ hf]
  exact h

theorem State.core_toGrave {s : State} {side : Side} {ms : List Monster} {b : Bool} {k : Nat}
    (h : s.core ≤ k) : (s.toGrave side ms b).core ≤ k := by
  rw [State.toGrave_core]
  exact h

theorem State.core_removeMonsters {s : State} {side : Side} {pred : Monster → Bool} {b : Bool}
    {k : Nat} (h : s.core ≤ k) : (s.removeMonsters side pred b).core ≤ k :=
  Nat.le_trans (State.removeMonsters_core _ _ _ _) h

theorem State.core_removeSpellTraps {s : State} {side : Side} {pred : SetCard → Bool} {b : Bool}
    {k : Nat} (h : s.core ≤ k) : (s.removeSpellTraps side pred b).core ≤ k :=
  Nat.le_trans (State.removeSpellTraps_core _ _ _ _) h

theorem State.core_detach {s : State} {pred : SetCard → Bool} {k : Nat} (h : s.core ≤ k) :
    (s.detach pred).core ≤ k :=
  Nat.le_trans (State.detach_core _ _) h

theorem State.core_updateMonster {s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    {k : Nat} (hf : ∀ m, (f m).pot = m.pot) (h : s.core ≤ k) :
    (s.updateMonster side id f).core ≤ k := by
  rw [State.updateMonster_core _ _ _ _ hf]
  exact h

theorem State.core_hurt {s : State} {side : Side} {b : Attack} {n k : Nat} (h : s.core ≤ k) :
    (s.hurt side b n).core ≤ k := by
  rw [State.hurt_core]
  exact h

theorem State.core_battleDestroy {s : State} {side : Side} {id k : Nat} (h : s.core ≤ k) :
    (s.battleDestroy side id).core ≤ k :=
  Nat.le_trans (State.battleDestroy_core _ _ _) h

/-- 把 `(f (g s)).core ≤ s.core + k` 这样的目标一层层拆开 -/
syntax "core_le" : tactic
macro_rules
  | `(tactic| core_le) => `(tactic| (
    repeat (first
      | with_reducible exact Nat.le_refl _
      | with_reducible exact Nat.le_add_right _ _
      | with_reducible refine State.core_modifyPlayer (fun p => by
          with_unfolding_all first
            | exact Player.draw_weight p _ | exact Player.put_weight p _ _ | rfl) ?_
      | with_reducible refine State.core_toGrave ?_
      | with_reducible refine State.core_removeMonsters ?_
      | with_reducible refine State.core_removeSpellTraps ?_
      | with_reducible refine State.core_detach ?_
      | with_reducible refine State.core_updateMonster (fun m => by
          with_unfolding_all first | rfl | (split <;> rfl) | (dsimp only; split <;> rfl)) ?_
      | with_reducible refine State.core_hurt ?_
      | with_reducible refine State.core_battleDestroy ?_)))

/-- 特殊召唤一只这回合上场的怪兽：预算最多增加 10 -/
theorem State.addMonster_core (s : State) (side : Side) (m : Monster) (h : m.summoned = true) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m] }).core ≤ s.core + 10 := by
  have := m.pot_summoned h
  cases side <;>
    simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential] <;>
      simp <;> omega

theorem State.core_endAttack {s : State} {ph : Phase} {k : Nat} (hph : ph.rank ≤ s.phase.rank)
    (h : s.core ≤ k) : ({ s with battle := none, phase := ph } : State).core ≤ k := by
  have : ({ s with battle := none, phase := ph } : State).core ≤ s.core := by
    simp only [State.core, State.battleBudget]
    omega
  omega

theorem State.core_nextId {s : State} {n k : Nat} (h : s.core ≤ k) :
    ({ s with nextId := n } : State).core ≤ k := h

theorem State.core_addMonster {s : State} {side : Side} {m : Monster} {k : Nat}
    (hm : m.summoned = true) (h : s.core ≤ k) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m] }).core ≤ k + 10 := by
  have := State.addMonster_core s side m hm
  omega

set_option maxHeartbeats 1000000 in
theorem State.resolve_core (s : State) (who : Side) (e : Effect) (r : Option Ref) :
    (s.resolve who e r).core ≤ s.core + 10 := by
  cases e with
  | destroyMonsters a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> core_le
  | destroySpellTraps a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> core_le
  | reborn own =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try core_le
    split
    · split
      · refine State.core_nextId ?_
        refine State.core_addMonster rfl ?_
        core_le
      · core_le
    · core_le
  | negateAttack endBattle reward =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try core_le
    split
    · split
      · have hph : (if endBattle = true then Phase.main2 else s.phase).rank ≤ s.phase.rank := by
          split
          · exact Nat.zero_le _
          · exact Nat.le_refl _
        cases reward <;> simp only <;> core_le <;> exact State.core_endAttack hph (Nat.le_add_right _ _)
      · core_le
    · core_le
  | noBattleDamage =>
    simp only [State.resolve]
    split
    · rename_i b hb
      simp only [State.core, State.battleBudget, hb]
      omega
    · core_le
  | removeAttacker banish burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      try core_le
    split <;> core_le
  | _ =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ <;> simp only [State.resolve] <;>
      core_le

/-! ## 连锁的结算 -/

theorem State.core_finishLink {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.finishLink l).core ≤ k := by
  unfold State.finishLink
  split
  · exact State.core_modifyPlayer (fun _ => rfl) h
  · exact h

/-- 表侧表示的卡放到魔法与陷阱区：预算不变 -/
theorem State.core_place {t : State} {who : Side} {c : Card} {src a : Option Nat} {k : Nat}
    (h : t.core ≤ k) : (t.place who c src a).core ≤ k := by
  unfold State.place
  dsimp only
  generalize ht : (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) else t) = t' 
  have h1 : t'.core ≤ k := by
    subst ht
    split
    · exact Nat.le_trans (State.dropSpellTraps_core _ _ _ _) h
    · exact h
  refine State.core_nextId (State.core_modifyPlayer (fun p => ?_) h1)
  simp only [Player.weight]
  rw [faceDowns_append_faceUp _ _ rfl]

theorem State.core_settle {t s : State} {l : Link} {k : Nat} (h : t.core ≤ k) :
    (t.settle s l).core ≤ k := by
  unfold State.settle
  split
  · split
    · split
      · exact State.core_place h
      · exact State.core_finishLink h
    · exact State.core_finishLink h
  · exact h

theorem State.resolveLink_core (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (s.resolveLink neg pos l).1.core ≤ s.core + 10 := by
  unfold State.resolveLink
  split
  · exact State.core_finishLink (Nat.le_add_right _ _)
  · split
    · refine State.core_finishLink ?_
      split
      · exact State.core_modifyPlayer (fun p => Player.draw_weight p _) (Nat.le_add_right _ _)
      · exact Nat.le_add_right _ _
    · exact State.core_settle (State.resolve_core _ _ _ _)

theorem State.resolveChain_core (ls : List Link) :
    ∀ (s : State) (neg : List Nat), (s.resolveChain neg ls).core ≤ s.core + 10 * ls.length := by
  induction ls with
  | nil => intro s neg; simp [State.resolveChain]
  | cons l ls ih =>
    intro s neg
    simp only [State.resolveChain, List.length_cons]
    have h1 := State.resolveLink_core s neg ls.length l
    have h2 := ih (s.resolveLink neg ls.length l).1 (s.resolveLink neg ls.length l).2
    omega

/-! ## 战斗 -/

theorem State.fight_core (s : State) (b : Attack) (a d : Monster) : (s.fight b a d).core ≤ s.core := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;> core_le

/-! 伤害计算不改变窗口和连锁 -/

/-- `t` 的窗口和连锁和 `s` 的一样 -/
def State.SameWC (t s : State) : Prop := t.window = s.window ∧ t.chain = s.chain

theorem State.SameWC.refl (s : State) : s.SameWC s := And.intro rfl rfl

theorem State.wc_modifyPlayer {t s : State} {side : Side} {f : Player → Player} (h : t.SameWC s) :
    (t.modifyPlayer side f).SameWC s := by
  cases side <;> exact h

theorem State.wc_toGrave {t s : State} {side : Side} {ms : List Monster} {b : Bool} (h : t.SameWC s) :
    (t.toGrave side ms b).SameWC s :=
  State.wc_modifyPlayer (State.wc_modifyPlayer h)

theorem State.wc_dropMonsters {t s : State} {side : Side} {pred : Monster → Bool} {b : Bool}
    (h : t.SameWC s) : (t.dropMonsters side pred b).SameWC s :=
  State.wc_toGrave (State.wc_modifyPlayer h)

theorem State.wc_dropSpellTraps {t s : State} {side : Side} {pred : SetCard → Bool} {b : Bool}
    (h : t.SameWC s) : (t.dropSpellTraps side pred b).SameWC s :=
  State.wc_modifyPlayer h

theorem State.wc_removeMonsters {t s : State} {side : Side} {pred : Monster → Bool} {b : Bool}
    (h : t.SameWC s) : (t.removeMonsters side pred b).SameWC s :=
  State.wc_dropSpellTraps (State.wc_dropSpellTraps (State.wc_dropMonsters h))

theorem State.wc_hurt {t s : State} {side : Side} {b : Attack} {n : Nat} (h : t.SameWC s) :
    (t.hurt side b n).SameWC s := by
  unfold State.hurt
  split
  · exact h
  · exact State.wc_modifyPlayer h

theorem State.wc_battleDestroy {t s : State} {side : Side} {id : Nat} (h : t.SameWC s) :
    (t.battleDestroy side id).SameWC s := by
  unfold State.battleDestroy
  split
  · exact h
  · exact State.wc_removeMonsters h

theorem State.wc_updateMonster {t s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (h : t.SameWC s) : (t.updateMonster side id f).SameWC s :=
  State.wc_modifyPlayer h

theorem State.fight_wc (s : State) (b : Attack) (a d : Monster) : (s.fight b a d).SameWC s := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;>
    repeat (first
      | exact State.SameWC.refl _
      | refine State.wc_hurt ?_
      | refine State.wc_battleDestroy ?_
      | refine State.wc_updateMonster ?_)

/-- 伤害计算不改变窗口和连锁 -/
theorem State.damageCalc_window_chain (s : State) (b : Attack) :
    (s.damageCalc b).window = s.window ∧ (s.damageCalc b).chain = s.chain := by
  unfold State.damageCalc
  split
  · split
    · exact State.wc_hurt (State.SameWC.refl _)
    · split
      · exact State.fight_wc _ _ _ _
      · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem State.damageCalc_core (s : State) (b : Attack) : (s.damageCalc b).core ≤ s.core := by
  unfold State.damageCalc
  split
  · split
    · core_le
    · split
      · exact State.fight_core _ _ _ _
      · exact Nat.le_refl _
  · exact Nat.le_refl _

/-! ## 每一步 -/

theorem State.budget_def (s : State) : s.budget = s.core + 11 * s.chain.length + s.windowBudget := rfl

theorem State.closeWindow_budget (s : State) :
    s.closeWindow.budget < s.core + 11 * s.chain.length + 1 := by
  have h0 := State.resolveChain_core s.chain s []
  unfold State.closeWindow
  dsimp only
  generalize hs1 : s.resolveChain [] s.chain = s1 at h0
  split
  · simp only [State.budget, State.windowBudget, List.length_nil]
    simp only [State.core, State.battleBudget] at h0 ⊢
    omega
  · rename_i b hb
    split
    · simp only [State.budget, State.windowBudget, List.length_nil]
      simp only [State.core, State.battleBudget] at h0 ⊢
      omega
    · split
      · rename_i hstep
        split
        · simp only [State.budget, State.windowBudget, List.length_nil]
          simp only [State.core, State.battleBudget, hb, hstep] at h0 ⊢
          have hne : (AttackStep.damageCalc == AttackStep.declared) = false := rfl
          simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true] at h0 ⊢
          omega
        · simp only [State.budget, State.windowBudget, List.length_nil]
          simp only [State.core, State.battleBudget] at h0 ⊢
          omega
      · rename_i hstep
        generalize ht : ({ s1 with chain := [], window := none, priority := .mine, passes := 0 } : State) = t
        have hc := State.damageCalc_core t b
        have hf := State.damageCalc_window_chain t b
        have htc : t.core = s1.core := by subst ht; rfl
        have htw : t.window = none := by subst ht; rfl
        have htch : t.chain = [] := by subst ht; rfl
        rw [htw, htch] at hf
        simp only [State.budget, State.windowBudget, hf.1, hf.2, List.length_nil]
        simp only [State.core, State.battleBudget] at hc htc h0 ⊢
        omega

/-! ## 放弃和发动 -/

theorem State.pass_budget {s x : State} (h : s.pass = some x) : x.budget < s.budget := by
  unfold State.pass at h
  split at h
  · contradiction
  · rename_i ev hw
    split at h
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      simp only [State.budget, State.windowBudget, hw, hp, ↓reduceIte, State.core, State.battleBudget]
      simp
    · rename_i hp
      simp only [Option.some.injEq] at h
      subst h
      have := State.closeWindow_budget s
      have h2 : s.budget = s.core + 11 * s.chain.length + 1 := by
        simp only [State.budget, State.windowBudget, hw, hp, Bool.false_eq_true, ↓reduceIte]
      omega

theorem Cost.pay_weight (c : Cost) (p : Player) : (c.pay p).weight = p.weight := by
  cases c <;> rfl

theorem Cost.pay_hand (c : Cost) (p : Player) : (c.pay p).hand = p.hand := by
  cases c <;> rfl

theorem Cost.pay_spellTraps (c : Cost) (p : Player) : (c.pay p).spellTraps = p.spellTraps := by
  cases c <;> rfl

theorem length_eraseIdx_of_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    (l.eraseIdx i).length + 1 = l.length := by
  rw [List.length_eraseIdx_of_lt h]
  omega

theorem Player.payFor_weight (p : Player) (fromHand : Bool) (i : Nat) (c : Card)
    (hi : if fromHand then i < p.hand.length
      else ∃ x, p.spellTraps[i]? = some x ∧ x.faceUp = false) :
    (p.payFor fromHand i c).weight + 14 = p.weight := by
  have hw := Cost.pay_weight c.kind.cost p
  have hh := Cost.pay_hand c.kind.cost p
  have hst := Cost.pay_spellTraps c.kind.cost p
  unfold Player.payFor
  cases fromHand with
  | true =>
    simp only [↓reduceIte] at hi ⊢
    have := length_eraseIdx_of_lt hi
    split <;> simp only [Player.weight, hh, hst] at hw ⊢ <;> omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
    obtain ⟨x, hx, hf⟩ := hi
    have := faceDowns_eraseIdx hx hf
    simp only [Player.weight, hh, hst] at hw ⊢
    omega

theorem State.pushLink_budget (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect)
    (r : Option Ref) (src : Option Nat)
    (hi : if fromHand then i < (s.player s.priority).hand.length
      else ∃ x, (s.player s.priority).spellTraps[i]? = some x ∧ x.faceUp = false) :
    (s.pushLink fromHand i c e r src).budget < s.budget := by
  have hp := Player.payFor_weight (s.player s.priority) fromHand i c hi
  have hw : s.windowBudget ≤ 2 := by
    unfold State.windowBudget
    split
    · split <;> omega
    · omega
  unfold State.pushLink
  cases hs : s.priority with
  | mine =>
    rw [hs] at hp
    simp only [State.budget, State.windowBudget, State.core, State.modifyPlayer, State.battleBudget,
      State.player, List.length_cons] at hp hw ⊢
    simp
    omega
  | opp =>
    rw [hs] at hp
    simp only [State.budget, State.windowBudget, State.core, State.modifyPlayer, State.battleBudget,
      State.player, List.length_cons] at hp hw ⊢
    simp
    omega

/-- 从魔法与陷阱区发动的卡是盖放着的 -/
theorem State.activateFrom_src {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    (h : s.activateFrom fromHand i t = some x) :
    if fromHand then i < (s.player s.priority).hand.length
    else ∃ c, (s.player s.priority).spellTraps[i]? = some c ∧ c.faceUp = false := by
  have hi := (State.activateFrom_shape h).1
  cases fromHand with
  | true => exact hi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold State.activateFrom State.source at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hc : (s.player s.priority).spellTraps[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨c, rfl, ?_⟩
      cases hf : c.faceUp
      · rfl
      · simp [Option.filter, hc, hf] at h

theorem State.activateFrom_budget {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    (h : s.activateFrom fromHand i t = some x) : x.budget < s.budget := by
  have hi := State.activateFrom_src h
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
            exact State.pushLink_budget _ _ _ _ _ _ _ hi
      · contradiction

theorem State.openWindow_budget (s : State) (ev : Event) :
    (s.openWindow ev).budget = s.core + 11 * s.chain.length + 2 := rfl

theorem State.open_budget {s : State} (h : s.window = none) :
    s.budget = s.core + 11 * s.chain.length := by
  simp [State.budget, State.windowBudget, h]

theorem State.normalSummon_budget {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (hw : s.window = none) (h : s.normalSummon i ts pos = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.normalSummon at h
  split at h
  · cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | trap _ _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hl := length_eraseIdx_of_lt (lt_length_of_getElem? hc)
          have hp := potential_dropIdxs_le ts s.me.monsters 0
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true }
          have h1 : s1.core + 14 ≤ s.core := by
            simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget]
            omega
          let s2 := (s1.toGrave .mine (pickIdxs ts s.me.monsters) false).detach
            (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))
          have h2 : s2.core ≤ s1.core :=
            State.core_detach (Nat.le_of_eq (State.toGrave_core s1 .mine (pickIdxs ts s.me.monsters) false))
          have h3 := State.addMonster_core s2 .mine
            { id := s.nextId, name := c.name, spec, pos, summoned := true } rfl
          let s3 : State := { s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++
            [{ id := s.nextId, name := c.name, spec, pos, summoned := true }] } with nextId := s.nextId + 1 }
          have h4 : s3.core ≤ s2.core + 10 := h3
          have hch : s3.chain = s.chain := rfl
          have hw3 : s3.window = none := hw
          show (if pos == .attack then s3.openWindow (.summoned s.nextId false) else s3).budget <
            s.core + 11 * s.chain.length
          split
          · rw [State.openWindow_budget, hch]
            omega
          · rw [State.open_budget hw3, hch]
            omega
        · contradiction
  · contradiction

theorem State.changePosition_budget {s x : State} {i : Nat} (hw : s.window = none)
    (h : s.changePosition i = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      subst h
      have := potential_updateAt (fun m => { m with pos := m.pos.flip, posChanged := true }) hm
      obtain ⟨⟨⟨⟨_, hsum⟩, hpc⟩, _⟩, _⟩ := hok
      simp only [Monster.pot, hsum, hpc, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.or_true] at this
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt (fun m => { m with pos := m.pos.flip, posChanged := true })
                   p.monsters i }
      have h1 : s1.core + 3 = s.core := by
        simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget]
        omega
      have hch : s1.chain = s.chain := rfl
      have hw1 : s1.window = none := hw
      show (if m.pos == .faceDown then s1.openWindow (.summoned m.id true) else s1).budget <
        s.core + 11 * s.chain.length
      split
      · rw [State.openWindow_budget, hch]
        omega
      · rw [State.open_budget hw1, hch]
        omega
    · contradiction

theorem State.attack_budget {s x : State} {i : Nat} {t : Option Nat} (hw : s.window = none)
    (h : s.attack i t = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.attack at h
  split at h
  · cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        let s1 := s.modifyPlayer .mine fun p =>
          { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }
        have h1 : s1.core + 5 ≤ s.core := by
          have := potential_updateAt (fun m => { m with attacks := m.attacks + 1 }) hm
          simp only [Monster.pot] at this
          simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget]
          omega
        split at h
        · rename_i tgt _
          simp only [Option.some.injEq] at h
          subst h
          rw [State.openWindow_budget]
          have : ({ s1 with battle := some { attacker := a.id, target := tgt } } : State).core ≤
              s1.core + 2 := by
            simp only [State.core, State.battleBudget]
            split <;> simp <;> omega
          calc _ = ({ s1 with battle := some { attacker := a.id, target := tgt } } : State).core +
                11 * s.chain.length + 2 := rfl
            _ < s.core + 11 * s.chain.length := by omega
        · contradiction
      · contradiction
  · contradiction

theorem State.turnAction_budget {s x : State} {a : Action} (hw : s.window = none)
    (h : s.turnAction a = some x) : x.budget < s.budget := by
  cases a with
  | summon i ts => exact State.normalSummon_budget hw h
  | set i ts => exact State.normalSummon_budget hw h
  | changePosition i => exact State.changePosition_budget hw h
  | attack i t => exact State.attack_budget hw h
  | toBattle =>
    simp only [State.turnAction] at h
    split at h
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      simp only [Option.some.injEq] at h
      subst h
      rw [State.openWindow_budget, State.open_budget hw]
      simp only [State.core, State.battleBudget, hp.1, Phase.rank]
      omega
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at h
    split at h
    · rename_i hp
      simp only [beq_iff_eq] at hp
      simp only [Option.some.injEq] at h
      subst h
      simp only [State.budget, State.windowBudget, hw, State.core, State.battleBudget, hp, Phase.rank]
      omega
    · contradiction
  | activate i t => simp [State.turnAction] at h
  | activateSet i t => simp [State.turnAction] at h
  | pass => simp [State.turnAction] at h

/-- **每个合法动作（任何一方的）都让预算严格减少** -/
theorem State.step_budget {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.budget < s.budget := by
  have hc := State.step_core h
  cases a with
  | pass => exact State.pass_budget hc
  | activate i t => exact State.activateFrom_budget hc
  | activateSet i t => exact State.activateFrom_budget hc
  | _ =>
    simp only [State.stepCore] at hc
    split at hc
    · rename_i hopen
      simp only [Bool.and_eq_true, State.isOpen, Option.isNone_iff_eq_none] at hopen
      exact State.turnAction_budget hopen.1 hc
    · contradiction

/-- 任何合法的动作序列，长度都不超过预算 -/
theorem State.run_length_le (as : List Action) :
    ∀ {s t : State}, s.run as = some t → as.length ≤ s.budget := by
  induction as with
  | nil => intro s t _; simp
  | cons a as ih =>
    intro s t h
    simp only [State.run] at h
    cases hs : s.step a with
    | none => simp [hs] at h
    | some s' =>
      rw [hs] at h
      have h1 := ih h
      have h2 := State.step_budget hs
      simp only [List.length_cons]
      omega

/-! ## 完备性 -/

/-- 对手有优先权、决斗还没结束时，对手总是可以放弃 -/
theorem State.pass_ok {s : State} (hw : s.window.isSome = true) (hg : s.gameOver = false) :
    ∃ s', s.step .pass = some s' := by
  unfold State.step
  simp only [hg, Bool.false_eq_true, ↓reduceIte, State.stepCore, State.pass]
  cases h : s.window with
  | none => simp [h] at hw
  | some ev =>
    simp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **完备性**：能赢的话，深度取成预算的搜索一定能发现 -/
theorem State.solve_complete {s : State} (h : s.Wins) : s.solve s.budget = true := by
  induction h with
  | @win s hw =>
    cases hb : s.budget with
    | zero => simpa [State.solve] using hw
    | succ n => simp [State.solve, hw]
  | @mine s s' a hp hs _ ih =>
    have hlt := State.step_budget hs
    have hg := State.step_gameOver hs
    obtain ⟨n, hn⟩ : ∃ n, s.budget = n + 1 := ⟨s.budget - 1, by omega⟩
    rw [hn]
    simp only [State.solve, hg, hp, Bool.not_false, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨a, State.mem_candidates hs, ?_⟩
    simp only [State.after, hs]
    exact State.solve_mono (by omega) ih
  | @opp s hp hw hg _ ih =>
    obtain ⟨s0, h0⟩ := State.pass_ok hw hg
    have hlt := State.step_budget h0
    obtain ⟨n, hn⟩ : ∃ n, s.budget = n + 1 := ⟨s.budget - 1, by omega⟩
    rw [hn]
    simp only [State.solve, hg, hp, hw, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      List.all_eq_true]
    right
    intro a _
    unfold State.after
    split
    · rfl
    · rename_i s' hs
      have := State.step_budget hs
      exact State.solve_mono (by omega) (ih a s' hs)

/-! ## 判定 -/

/-- 回合玩家能不能赢（搜索深度取成预算） -/
def State.hasWin (s : State) : Bool := s.solve s.budget

/-- `hasWin` 正好判定「回合玩家能赢」 -/
theorem State.hasWin_iff (s : State) : s.hasWin = true ↔ s.Wins :=
  ⟨State.solve_sound _ _, State.solve_complete⟩

/-- 「回合玩家能赢」是可判定的 -/
instance (s : State) : Decidable s.Wins := decidable_of_iff _ (State.hasWin_iff s)

/-- `hasWin` 算出 `false`，就证明了：无论回合玩家怎么打，对手都有办法不输 -/
theorem State.no_win {s : State} (h : s.hasWin = false) : ¬ s.Wins := by
  intro hw
  rw [(State.hasWin_iff s).mpr hw] at h
  contradiction

/-- 先按 `pre` 打（双方的动作写在一起），之后回合玩家还能不能赢 -/
def State.hasWinAfter (s : State) (pre : List Action) : Bool :=
  match s.run pre with
  | some t => t.hasWin
  | none => false

/-- `hasWinAfter` 算出 `false`，就证明了：按 `pre` 打下去之后，对手总有办法不输 -/
theorem State.no_win_after {s : State} {pre : List Action} (h : s.hasWinAfter pre = false) :
    ∀ t, s.run pre = some t → ¬ t.Wins := by
  intro t ht
  unfold State.hasWinAfter at h
  rw [ht] at h
  exact State.no_win h

end YuGiOh

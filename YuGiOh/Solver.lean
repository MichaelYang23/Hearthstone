import YuGiOh.Rules

/-!
# 游戏王：双人博弈的求解器，以及它的正确性证明

对手可以响应之后，「这回合能不能斩杀」不再是「存在一串动作」的问题，而是一个**双人博弈**：

* 轮到回合玩家行动时，**存在**一个动作，之后能赢；
* 轮到对手行动时，对手的**每一个**合法动作（包括放弃）之后都能赢。

轮到谁行动由 `State.actor` 决定：连锁结算停下来等着选卡时，是选的一方（`Link.chooser`，一般是那一环的控制者）；
有诱发了的效果要处理时，是排在最前面的那个效果的控制者；否则是有优先权的一方。

`State.Wins s` 就是这个定义（归纳定义，所以赢法一定在有限步内实现）。
`State.solve n s` 是一个深度不超过 `n` 的博弈树搜索（与或树）。证明了

* **可靠性**（`State.solve_sound`）：搜索说能赢，就真的能赢；
* **单调性**（`State.solve_mono`）：深度加大，结论不会从「能赢」变成「不能赢」。

完备性需要一回合内动作数的上界，见 `TurnBound.lean`。和第一阶段一样，完备性的关键是
`State.mem_candidates`：任何一方的任何合法动作都在候选列表里。
-/

namespace YuGiOh

/-! ## 一串动作 -/

/-- 按这串动作（双方的动作交替写在一起）打下去，回合玩家赢了 -/
def State.isLethal (s : State) (as : List Action) : Bool :=
  match s.run as with
  | some t => t.wins
  | none => false

theorem State.run_append (s : State) (pre as : List Action) :
    s.run (pre ++ as) = (s.run pre).bind (fun s' => s'.run as) := by
  induction pre generalizing s with
  | nil => simp [State.run]
  | cons a pre ih =>
    simp only [List.cons_append, State.run]
    cases s.step a <;> simp [ih]

theorem State.step_gameOver {s s' : State} {a : Action} (h : s.step a = some s') :
    s.gameOver = false := by
  unfold State.step at h
  split at h
  · contradiction
  · rename_i hg
    simpa using hg

theorem State.step_core {s s' : State} {a : Action} (h : s.step a = some s') :
    ∃ t, s.stepCore a = some t ∧ s' = ((t.toll s a).notice (t.news s.window a)).adjust s.battle.isSome := by
  unfold State.step at h
  split at h
  · contradiction
  · cases ht : s.stepCore a with
    | none => simp [ht] at h
    | some t => simp only [ht, Option.map_some, Option.some.injEq] at h; exact ⟨t, rfl, h.symm⟩

/-- 场上没有靠别的卡控制的怪兽（`Monster.grips`）的话，动作之后没有要恢复的控制权 -/
theorem State.regrip_id {s : State} (h : (s.me.monsters ++ s.opp.monsters).all (·.grips.isEmpty) = true)
    (wait : Bool) : s.regrip wait = s := by
  simp only [State.regrip, h, ↓reduceIte]

/-! ## 候选动作 -/

/-- 取对象的效果 -/
def TrigEffect.targeted : TrigEffect → Bool
  | .destroyMonster .. | .destroySpellTrap | .destroyCards .. | .pump _ | .destroyCard .. | .banishGrave _
  | .graves _ | .control .. | .repos .. | .recover .. | .reborn .. | .swap .. | .swapSelf
  | .bounceCards ..
  | .sendMonster _ | .jam .. | .halfHurt .. | .ward (.one ..) _ => true
  | .setStat z => z.targeted
  | .bounce f _ => !f.me
  | .toFaceDown h => h.who == .one
  | .fromExtra _ m => m.aimed
  | .more m => m.aims
  | _ => false

def IgnEffect.targeted : IgnEffect → Bool
  | .trig e => e.targeted
  | .halfTributeAtk => false
  | .sendBelow _ | .vs _ => true

def Effect.targeted : Effect → Bool
  | .pump _ | .toAttack | .reborn .. | .removeSpellTrap _ | .attach .. | .destroyMonster ..
  | .destroyCard .. | .destroyCards .. | .recover .. | .banishGrave _ | .graves _ | .bounceCards ..
  | .control _ _
  | .repos .. | .ward (.one ..) _ | .swap .. | .swapSelf | .sendMonster _ | .jam .. | .halfHurt .. => true
  | .setStat z => z.targeted
  | .bounce f _ => !f.me
  | .toFaceDown h => h.who == .one
  | .fromExtra _ m => m.aimed
  | .more m => m.aims
  | _ => false

/-- 回合玩家所有「形式良好」的起动效果的发动：有起动效果的每只怪兽，代价的每种解放（或者取除的超量素材、丢弃的手卡），
取对象的话支付代价之后的每个对象 -/
def State.ignitions (s : State) : List Action :=
  (List.range s.me.monsters.length).flatMap fun i =>
    match s.me.monsters[i]? with
    | some m =>
      match m.spec.ignition with
      | some g =>
        (s.me.payWays i m g.cost).flatMap fun ts =>
          (if g.effect.targeted then
              (s.payIgn i g ts).targetChoices ++ (s.payIgn i g ts).multiChoices (s.ignEval m g ts).toEffect
            else [none]).map (Action.ignite i ts)
      | none => []
    | none => []

/-- 同调、超量、连接召唤的所有选法：额外卡组的每一张卡，自己怪兽区的每一组怪兽（编号从小到大）作为素材，
攻击表示或守备表示，每一个位置 -/
def State.extraSummons (s : State) : List Action :=
  (List.range s.me.extra.length).flatMap fun i =>
    (subsets s.me.monsters.length).flatMap fun ts =>
      allZones.flatMap fun z => [Action.extraSummon i ts false z, Action.extraSummon i ts true z]

/-- 手卡 `ts`（编号从小到大）各自选攻击表示或守备表示的所有选法 -/
def posChoices : List Nat → List (List (Nat × Bool))
  | [] => [[]]
  | i :: is => (posChoices is).flatMap fun l => [(i, false) :: l, (i, true) :: l]

/-- 灵摆召唤的所有选法（灵摆区有两张卡、这回合还没有灵摆召唤过时）：手卡的每一组（编号从小到大，各自攻击表示或
守备表示），额外卡组里表侧表示的每一张（攻击表示或守备表示，每一个位置），或者不选 -/
def State.pendulums (s : State) : List Action :=
  if s.me.pendRange.isSome && !s.me.pendSummoned then
    (subsets s.me.hand.length).flatMap fun ts => (posChoices ts).flatMap fun hs =>
      (none :: (List.range s.me.extraUp.length).flatMap fun j =>
        allZones.flatMap fun z => [some (j, false, z), some (j, true, z)]).map (Action.pendulum hs)
  else []

/-- 发动的代价的所有选法（`p` 是发动的卡先拿开的玩家，`Player.without`） -/
def Cost.ways (c : Cost) (p : Player) : List (List Nat) :=
  match c with
  | .discard k _ | .banish k _ | .bottom k _ _ => combos k (List.range p.hand.length)
  | .banishGY k .. => combos k (List.range p.grave.length)
  | .tribute k .. => combos k (List.range p.monsters.length)
  | .sendST .. => subsets p.spellTraps.length
  | .pick k => k.choices p
  | .detach k => combos k p.matIdxs
  | _ => [[]]

/-- 召唤规则的特殊召唤的代价的所有选法（`p` 是这张卡离开手卡之后的自己，`t` 是对方魔法与陷阱区的卡的张数）：
丢弃的话每一张手卡，解放的话每一只怪兽，把对方的卡送去墓地的话那里的每一张，从墓地除外的话墓地里条件个数那么多张卡的
每一种组合，和发动的代价一样支付的话 `Cost.ways`，没有代价的话不选 -/
def ProcCost.choices (c : ProcCost) (p : Player) (t : Nat) : List (List Nat) :=
  match c with
  | .none => [[]]
  | .discard => (List.range p.hand.length).map fun j => [j]
  | .tribute _ => (List.range p.monsters.length).map fun j => [j]
  | .send _ => (List.range t).map fun j => [j]
  | .banish fs => combos fs.length (List.range p.grave.length)
  | .pay c _ => c.ways p

/-- 第 `j` 张手卡从 `o` 的召唤规则的特殊召唤（`MonsterSpec.procAt`）的所有选法：代价的每一种选法，攻击表示或守备表示；
动作里写的编号是 `i`（不从手卡的话是它原来的位置） -/
def State.procWays (s : State) (o : Birth) (j i : Nat) : List Action :=
  match s.me.hand[j]? with
  | some c =>
    match c.kind with
    | .monster spec =>
      match spec.procAt o with
      | some p => (p.cost.choices (s.me.without false j) s.opp.spellTraps.length).flatMap fun cs =>
          [Action.proc i false cs o, Action.proc i true cs o]
      | none => []
    | _ => []
  | none => []

/-- 卡有不从手卡的召唤规则的特殊召唤（`MonsterSpec.far`）吗 -/
def Card.hasFar (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.far.isSome
  | _ => false

/-- 从 `o`（那里的卡是 `l`）的召唤规则的特殊召唤的所有选法（`State.procFrom`） -/
def State.farWays (s : State) (o : Birth) (l : List Card) : List Action :=
  (List.range l.length).flatMap fun i =>
    if (l[i]?).any Card.hasFar then
      match s.me.fetch o i with
      | some p => ({ s with me := p } : State).procWays o s.me.hand.length i
      | none => []
    else []

/-- 召唤规则的特殊召唤的所有选法：从手卡的（`MonsterSpec.proc`），从卡组、墓地、额外卡组的（`MonsterSpec.far`） -/
def State.procs (s : State) : List Action :=
  ((List.range s.me.hand.length).flatMap fun i => s.procWays .hand i i) ++
    (s.farWays .deck s.me.deck ++ (s.farWays .grave s.me.grave ++ s.farWays .extra s.me.extra))

/-- 回合玩家所有「形式良好」的把自己特殊召唤的效果的发动（`g` 为真时从墓地） -/
def State.riseActs (s : State) (g : Bool) : List Action :=
  (List.range (if g then s.me.grave else s.me.hand).length).flatMap fun i =>
    match s.me.riserCard g i with
    | some c =>
      match c.kind with
      | .monster spec =>
        match spec.rise with
        | some r =>
          (r.cost.ways (s.me.without g i)).flatMap fun d =>
            let s1 := s.risePaid g i c r d
            (s1.targetChoices ++ s1.multiChoices r.effect).map fun t => Action.rise g i t d
        | none => []
      | _ => []
    | none => []

/-- 每只怪兽攻击每个对象、直接攻击（宣言攻击、重新选择攻击对象） -/
def State.attacks (s : State) : List Action :=
  (List.range s.me.monsters.length).flatMap
    fun i => (none :: (List.range s.opp.monsters.length).map some).map (Action.attack i)

/-- 回合玩家在开放状态下的动作（最后是召唤规则的特殊召唤、二重怪兽的再度召唤） -/
def State.turnCandidates (s : State) : List Action :=
  s.attacks
    ++ (List.range s.me.hand.length).flatMap
      (fun i => (tributeChoices s.me.monsters.length).flatMap fun ts => [Action.summon i ts, Action.set i ts])
    ++ (List.range s.me.monsters.length).map Action.changePosition
    ++ [Action.toBattle, Action.toMain2] ++ s.ignitions ++ s.extraSummons ++ s.pendulums
    ++ (List.range s.me.hand.length).map Action.scale ++ s.procs
    ++ (List.range s.me.monsters.length).map Action.again
    ++ (s.riseActs false ++ s.riseActs true)

/-- 有优先权的一方第 `i` 只怪兽所有「形式良好」的诱发即时效果的发动：代价的每种选法（`Player.payWays`），
取对象的话支付代价之后的每个对象 -/
def State.quicksOf (s : State) (i : Nat) : List Action :=
  match (s.player s.priority).monsters[i]? with
  | some m =>
    match m.spec.quick with
    | some q =>
      ((s.player s.priority).payWays i m q.cost).flatMap fun ds =>
        (if q.effect.targeted then
            (s.payQuick s.priority i q ds).targetChoices ++
              (s.payQuick s.priority i q ds).multiChoices (s.quickEval s.priority q ds)
          else [none]).map fun t => Action.quick i t ds
    | none => []
  | none => []

/-- 有优先权的一方所有「形式良好」的诱发即时效果的发动（主要阶段结束时发动的话，局面是 `State.quickNow`） -/
def State.quicks (s : State) : List Action :=
  (List.range (s.player s.priority).monsters.length).flatMap fun i => (s.quickNow i).quicksOf i

/-- 发动卡 `c` 时作为代价丢弃（或者除外）的手卡、解放（送去墓地）的怪兽、除外的墓地的卡、送去墓地的魔法·陷阱卡的
所有选法（`n` 是手卡的张数，`m` 是自己场上的怪兽的数量，`g` 是自己墓地的卡的张数，`t` 是自己魔法与陷阱区的卡的张数）：代价是丢弃（除外）`k` 张手卡的话每一组 `k` 张
（编号从小到大），解放 `k` 只怪兽的话每一组 `k` 只，除外 `k` 张墓地的卡的话每一组 `k` 张，否则不选；从手卡、场上、卡组里选的（`Cost.pick`）、
取除超量素材的（`Cost.detach`）见 `Cost.picks` -/
def Card.discards (c : Card) (n m g t : Nat) : List (List Nat) :=
  match c.kind.cost with
  | .discard k _ | .banish k _ | .bottom k _ _ => combos k (List.range n)
  | .tribute k .. => combos k (List.range m)
  | .sendST k _ _ more =>
    if more then (List.range (t + 1)).flatMap fun j => combos j (List.range t) else combos k (List.range t)
  | .banishGY k .. => combos k (List.range g)
  | .pick _ | .detach _ => []
  | _ => [[]]

/-- 「从以下效果选择 1 个发动」的卡发动第 `k + 2` 个效果时，那个效果没有对象（`none`）或者以 `t` 为对象（`some t`）
的动作里的对象 -/
def Target.inAlt (k : Nat) : Option Target → Option Target
  | none => some (.alt k)
  | some t => some (.altAt k t)

/-- 「从以下效果选择 1 个发动」的卡 `c` 发动第 2 个起的效果的所有对象选择（`Target.inAlt`）：
每个效果的每个对象（以复数的卡为对象的效果另外加上 `State.multiChoices`；`g` 是按代价填数值，`State.cardEval`）。别的卡没有 -/
def State.altChoices (s : State) (c : Card) (g : Effect → Effect) : List (Option Target) :=
  (List.range c.alt.length).flatMap fun k =>
    (s.targetChoices ++ ((c.altEffect k).map fun e => s.multiChoices (g e)).getD []).map (Target.inAlt k)

/-- 发动卡 `c` 时从手卡、场上、卡组里选的代价（`Cost.pick`）、取除超量素材的代价（`Cost.detach`）的所有选法 -/
def Cost.picks (c : Cost) (p : Player) : List (List Nat) :=
  match c with
  | .pick k => k.choices p
  | .detach k => combos k p.matIdxs
  | _ => []

/-- 有优先权的一方发动第 `i` 张手卡（`fromHand`）或者魔法与陷阱区里的第 `i` 张卡 `c` 的所有选法：
每一种丢弃的选法（和 `Cost.picks`），和选对象时的局面（`State.targetState`）里的每个对象（以复数的卡为对象的效果另外加上
`State.multiChoices`；「从以下效果选择 1 个发动」的卡另外加上 `State.altChoices`） -/
def State.activationsOf (s : State) (fromHand : Bool) (i : Nat) (c : Card) : List (List Nat × Option Target) :=
  (c.discards (s.player s.priority).hand.length (s.player s.priority).monsters.length
      ((s.player s.priority).leave fromHand i c).grave.length
      ((s.player s.priority).leave fromHand i c).spellTraps.length ++
    c.kind.cost.picks ((s.player s.priority).leave fromHand i c)).flatMap fun d =>
    let ts := s.targetState fromHand i c d
    let g := s.cardEval fromHand i c d
    (ts.targetChoices ++ (c.kind.effect?.map fun e => ts.multiChoices (g e)).getD [] ++ ts.altChoices c g).map
      fun t => (d, t)

/-- 墓地的效果另外的代价的所有选法（`n` 是手卡的张数，`g` 是墓地别的卡的张数）：丢弃（除外）`k` 张手卡、
除外 `k` 张墓地的卡的话每一组 `k` 张（编号从小到大），否则不选（从手卡、场上选的见 `Cost.picks`） -/
def Cost.graveChoices (c : Cost) (n g : Nat) : List (List Nat) :=
  match c with
  | .discard k _ | .banish k _ | .bottom k _ _ => combos k (List.range n)
  | .banishGY k .. => combos k (List.range g)
  | .pick _ => []
  | _ => [[]]

/-- 有优先权的一方所有「形式良好」的墓地的效果的发动：墓地里有墓地的效果的每一张卡，代价的每一种选法，
这张卡除外、支付代价之后的局面（`State.gravePaid`）里的每个对象（以复数的卡为对象的效果另外加上 `State.multiChoices`） -/
def State.graveActs (s : State) : List Action :=
  let p := s.player s.priority
  (List.range p.grave.length).flatMap fun i =>
    match p.grave[i]? with
    | some c =>
      match c.graveAbility with
      | some g =>
        (g.cost.graveChoices p.hand.length p.grave.length ++ g.cost.picks (p.fromGrave i c g)).flatMap fun d =>
          ((s.gravePaid i c g d).targetChoices ++ (s.gravePaid i c g d).multiChoices g.effect).map fun t =>
            Action.activateGrave i t d
      | none => []
    | none => []

/-- 场上的魔法陷阱卡的效果的代价的所有选法（`n` 是手卡的张数，`m` 是自己场上的怪兽的数量，`g` 是自己墓地的卡的张数） -/
def Cost.fieldChoices (c : Cost) (n m g : Nat) : List (List Nat) :=
  match c with
  | .discard k _ | .banish k _ | .bottom k _ _ => combos k (List.range n)
  | .tribute k .. => combos k (List.range m)
  | .banishGY k .. => combos k (List.range g)
  | .pick _ => []
  | _ => [[]]

/-- 有优先权的一方所有「形式良好」的场上的魔法陷阱卡自己的效果的发动：每一张这样的卡的每一个效果，代价的每一种选法，
支付代价之后的局面（`State.fieldPaid`）里的每个对象 -/
def State.fieldActs (s : State) : List Action :=
  let p := s.player s.priority
  (List.range p.spellTraps.length).flatMap fun i =>
    match p.spellTraps[i]? with
    | some c =>
      (List.range c.card.fieldAll.length).flatMap fun k =>
        match c.card.fieldAll[k]? with
        | some f =>
          (f.cost.fieldChoices p.hand.length p.monsters.length p.grave.length ++ f.cost.picks p).flatMap fun d =>
            ((s.fieldPaid i k f d).targetChoices ++ (s.fieldPaid i k f d).multiChoices f.effect).map fun t =>
              Action.activateField i k t d
        | none => []
    | none => []

/-- 有优先权的一方所有「形式良好」的发动（代价是丢弃手卡的卡，每一种丢弃的选法）：手卡、魔法与陷阱区的卡，
怪兽的诱发即时效果，墓地的效果，场上的魔法陷阱卡自己的效果 -/
def State.activations (s : State) : List Action :=
  let p := s.player s.priority
  ((List.range p.hand.length).flatMap fun i =>
      ((p.hand[i]?.map fun c => (s.handNow i).activationsOf true i c).getD []).map fun dt =>
        Action.activate i dt.2 dt.1) ++
    ((List.range p.spellTraps.length).flatMap fun i =>
      ((p.spellTraps[i]?.map fun c => s.activationsOf false i c.card).getD []).map fun dt =>
        Action.activateSet i dt.2 dt.1) ++
    s.quicks ++ s.graveActs ++ s.fieldActs

/-- 连锁上最后一环的效果（连锁结算停下来时，就是等着选卡的那一环；没有连锁时随便取一个） -/
def State.headEffect (s : State) : Effect :=
  match s.chain with
  | l :: _ => l.effect
  | [] => .nothing

/-- 连锁最上面一环的控制者（连锁结算停下来时，`State.headEffect` 是他的效果） -/
def State.headWho (s : State) : Side :=
  match s.chain with
  | l :: _ => l.who
  | [] => .mine

/-- 诱发的效果 `q` 另外的对象选择：以复数的卡为对象（`State.multiChoices`），守备表示特殊召唤自己（`Pend.lies`） -/
def State.pendChoices (s : State) (q : Pend) : List (Option Target) :=
  s.multiChoices q.effect.toEffect ++ if q.canLie then [some (.alt 0)] else []

/-- 现在行动的一方所有「形式良好」的动作：连锁结算停下来时，是选卡组、手卡里的哪一张（或者不选）；
有诱发了的效果时，是发动其中的某一个（各种对象），或者不发动排在最前面的那一个；
重新选择攻击对象时（`Event.replay`），是选攻击对象或者放弃（卡都不能发动） -/
def State.candidates (s : State) : List Action :=
  match s.resolving with
  | some _ => (none :: (s.choiceTargets s.headWho s.headEffect).map some).map Action.choose
  | none =>
    match s.pending with
    | p :: ps => .pass :: (List.range (p :: ps).length).flatMap fun k =>
        (((p :: ps)[k]?).map fun q => (s.feeWays q).flatMap fun cs =>
          ((s.payFee q cs).targetChoices ++ (s.payFee q cs).pendChoices q).map fun t => Action.trigger k t cs).getD []
    | [] => .pass :: (s.activations ++
        (if s.window == some .replay then s.attacks
         else if s.isOpen && s.priority == .mine then s.turnCandidates else []))

theorem lt_length_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  by_cases hi : i < l.length
  · exact hi
  · rw [List.getElem?_eq_none (by omega)] at h
    contradiction

theorem mem_tributeChoices {ts : List Nat} {n : Nat} (hinc : strictlyIncreasing ts = true)
    (hall : ts.all (· < n) = true) (hlen : ts.length ≤ 2) : ts ∈ tributeChoices n := by
  match ts, hinc, hall, hlen with
  | [], _, _, _ => simp [tributeChoices]
  | [a], _, hall, _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hall
    simp [tributeChoices, hall]
  | [a, b], hinc, hall, _ =>
    simp only [strictlyIncreasing, Bool.and_true, decide_eq_true_eq] at hinc
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hall
    simp only [tributeChoices, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    right
    exact ⟨a, hall.1, b, ⟨hall.2, hinc⟩, rfl⟩
  | _ :: _ :: _ :: _, _, _, hlen => simp at hlen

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

/-- 编号严格递增、都在 `[a, a + c)` 里的话，是 `combos` 选出来的一种 -/
theorem mem_combos_range' : ∀ (c a : Nat) (ts : List Nat), strictlyIncreasing ts = true →
    (∀ x ∈ ts, a ≤ x ∧ x < a + c) → ts ∈ combos ts.length (List.range' a c) ∧ ts.length ≤ c
  | 0, _, [], _, _ => ⟨by simp [combos], Nat.le_refl _⟩
  | 0, _, x :: _, _, h => by have := h x List.mem_cons_self; omega
  | _ + 1, _, [], _, _ => ⟨by simp [combos], Nat.zero_le _⟩
  | c + 1, a, x :: xs, hinc, h => by
    obtain ⟨hinc', hlt⟩ := strictlyIncreasing_cons hinc
    have hx := h x List.mem_cons_self
    rw [List.range'_succ]
    by_cases hxa : x = a
    · subst hxa
      obtain ⟨h1, h2⟩ := mem_combos_range' c (x + 1) xs hinc' fun y hy => by
        have := hlt y hy
        have := h y (List.mem_cons_of_mem _ hy)
        omega
      refine ⟨?_, by simp only [List.length_cons]; omega⟩
      simp only [List.length_cons, combos]
      exact List.mem_append_left _ (List.mem_map.2 ⟨xs, h1, rfl⟩)
    · obtain ⟨h1, h2⟩ := mem_combos_range' c (a + 1) (x :: xs) hinc fun y hy => by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have := hlt y hy
          have := h y (List.mem_cons_of_mem _ hy)
          omega
      refine ⟨?_, by omega⟩
      simp only [List.length_cons, combos] at h1 ⊢
      exact List.mem_append_right _ h1

theorem mem_combos_range {ts : List Nat} {n : Nat} (hinc : strictlyIncreasing ts = true)
    (hall : ts.all (· < n) = true) : ts ∈ combos ts.length (List.range n) ∧ ts.length ≤ n := by
  rw [List.range_eq_range']
  exact mem_combos_range' n 0 ts hinc fun x hx => ⟨Nat.zero_le _, by simpa using List.all_eq_true.1 hall x hx⟩

theorem mem_subsets {ts : List Nat} {n : Nat} (hinc : strictlyIncreasing ts = true)
    (hall : ts.all (· < n) = true) : ts ∈ subsets n := by
  obtain ⟨h1, h2⟩ := mem_combos_range hinc hall
  exact List.mem_flatMap.2 ⟨ts.length, List.mem_range.2 (by omega), h1⟩

/-- 放得下的位置都在 `allZones` 里 -/
theorem placeOk_mem_allZones {side : Side} {ms os : List Monster} {link extra : Bool} {z : Zone}
    (h : placeOk side ms os link extra z = true) : z ∈ allZones := by
  cases z with
  | main => simp [allZones]
  | col c =>
    simp only [placeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [allZones, h.1.1.1.2]
  | emz r => cases r <;> simp [allZones]

theorem State.extraSummon_shape {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) :
    i < s.me.extra.length ∧ strictlyIncreasing ts = true ∧ ts.all (· < s.me.monsters.length) = true ∧
      z ∈ allZones := by
  unfold State.extraSummon at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · split at h
        · dsimp only at h
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            exact ⟨lt_length_of_getElem? hc, hok.1.1.1.1.1, hok.1.1.1.1.2, placeOk_mem_allZones hok.1.2⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem mem_posChoices : ∀ hs : List (Nat × Bool), hs ∈ posChoices (hs.map Prod.fst)
  | [] => by simp [posChoices]
  | (i, d) :: hs => by
    simp only [List.map_cons, posChoices, List.mem_flatMap]
    exact ⟨hs, mem_posChoices hs, by cases d <;> simp⟩

theorem State.pendulum_shape {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.pendulum hs up = some x) :
    s.me.pendRange.isSome = true ∧ s.me.pendSummoned = false ∧ strictlyIncreasing (hs.map Prod.fst) = true ∧
      (hs.map Prod.fst).all (· < s.me.hand.length) = true ∧
      (up = none ∨ ∃ j d z, up = some (j, d, z) ∧ j < s.me.extraUp.length ∧ z ∈ allZones) := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · rename_i ex hex
      dsimp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        refine ⟨by simp [hr], hok.1.1.1.1.1.2, hok.1.1.1.1.2, hok.1.1.1.2, ?_⟩
        cases up with
        | none => exact Or.inl rfl
        | some u =>
          obtain ⟨j, d, z⟩ := u
          simp only [State.pendExtra] at hex
          cases hc : s.me.extraUp[j]? with
          | none => simp [hc] at hex
          | some c =>
            simp only [hc] at hex
            split at hex
            · rename_i hok'
              simp only [Bool.and_eq_true] at hok'
              exact Or.inr ⟨j, d, z, rfl, lt_length_of_getElem? hc, placeOk_mem_allZones hok'.2⟩
            · contradiction
      · contradiction

theorem tributesFor_le (lv : Nat) : tributesFor lv ≤ 2 := by
  unfold tributesFor
  split
  · omega
  · split <;> omega

/-- 解放 1 只就上级召唤（`State.oneTributeOk`）合法：正好解放 1 只在场上、可以为上级召唤而解放的怪兽，要召唤的怪兽
是 7 星以上，有一种方法（`State.oneWays`）条件成立、这只怪兽满足它的条件 -/
theorem State.oneTributeOk_iff {s : State} {spec : MonsterSpec} {pos : Position} {ts : List Nat} :
    s.oneTributeOk spec pos ts = true ↔ ∃ t m, ts = [t] ∧ s.me.monsters[t]? = some m ∧ 7 ≤ spec.level ∧
      m.noTribute = false ∧ mainCount (dropIdxs [t] s.me.monsters) < maxMonsters ∧
      ∃ w ∈ s.oneWays spec, (pos == .attack || w.set) = true ∧ s.procCond w.cond = true ∧
        w.f.matches m.seen = true := by
  constructor
  · intro h
    unfold State.oneTributeOk at h
    split at h
    · split at h
      · rename_i m hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, w, hw, ⟨h4, h5⟩, h6⟩ := h
        exact ⟨_, m, rfl, hm, h1, h2, h3, w, hw, h4, h5, h6⟩
      · contradiction
    · contradiction
  · rintro ⟨t, m, rfl, hm, h1, h2, h3, w, hw, h4, h5, h6⟩
    simp only [State.oneTributeOk, hm, h1, h2, h3, decide_true, Bool.not_false, Bool.true_and, List.any_eq_true]
    exact ⟨w, hw, by rw [h4, h5, h6]; rfl⟩

/-- 不解放的话不是「解放 1 只就上级召唤」 -/
@[simp] theorem State.oneTributeOk_nil (s : State) (spec : MonsterSpec) (pos : Position) :
    s.oneTributeOk spec pos [] = false := rfl

/-- 能解放 1 只上级盖放的话，也能解放它上级召唤 -/
theorem State.oneTributeOk_attack {s : State} {spec : MonsterSpec} {pos : Position} {ts : List Nat}
    (h : s.oneTributeOk spec pos ts = true) : s.oneTributeOk spec .attack ts = true := by
  obtain ⟨t, m, h1, h2, h3, h4, h5, w, hw, -, h6⟩ := State.oneTributeOk_iff.1 h
  exact State.oneTributeOk_iff.2 ⟨t, m, h1, h2, h3, h4, h5, w, hw, rfl, h6⟩

/-- 通常召唤、盖放的解放合法（`State.summonOk`：上级召唤的解放，解放 1 只就行的上级召唤，或者不用解放）时，
编号从小到大、都在怪兽区里，只数不超过 `tributesFor` -/
theorem State.summonOk_basic {s : State} {c : Card} {spec : MonsterSpec} {pos : Position} {ts : List Nat}
    (h : s.summonOk c spec pos ts = true) :
    strictlyIncreasing ts = true ∧ ts.all (· < s.me.monsters.length) = true ∧ ts.length ≤ tributesFor spec.level := by
  simp only [State.summonOk, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · simp only [State.tributeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact ⟨rfl, rfl, Nat.zero_le _⟩
  · obtain ⟨t, m, rfl, hm, hl, -⟩ := State.oneTributeOk_iff.1 h
    refine ⟨rfl, by simpa using lt_length_of_getElem? hm, ?_⟩
    unfold tributesFor
    simp only [show ¬ spec.level ≤ 4 by omega, show ¬ spec.level ≤ 6 by omega, ↓reduceIte]
    simp

theorem State.normalSummon_shape {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    i < s.me.hand.length ∧ ts ∈ tributeChoices s.me.monsters.length := by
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
        · rename_i hok
          obtain ⟨h1, h2, h3⟩ := State.summonOk_basic (Bool.and_eq_true_iff.1 hok).2
          exact ⟨lt_length_of_getElem? hc, mem_tributeChoices h1 h2 (Nat.le_trans h3 (tributesFor_le _))⟩
        · contradiction
  · contradiction

theorem State.changePosition_shape {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    i < s.me.monsters.length := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m => exact lt_length_of_getElem? hm

theorem State.again_shape {s x : State} {i : Nat} (h : s.again i = some x) : i < s.me.monsters.length := by
  unfold State.again at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m => exact lt_length_of_getElem? hm

theorem State.aimAt_shape {s : State} {a : Monster} {t : Option Nat} {x : Option Nat} (h : s.aimAt a t = some x) :
    t ∈ none :: (List.range s.opp.monsters.length).map some := by
  cases t with
  | none => simp
  | some j =>
    cases hd : s.opp.monsters[j]? with
    | none => simp [State.aimAt, hd] at h
    | some d => simp [lt_length_of_getElem? hd]

theorem State.aimAt_of_filter {s : State} {a : Monster} {t x : Option Nat} {f : Option Nat → Bool}
    (h : (s.aimAt a t).filter f = some x) : s.aimAt a t = some x := (Option.filter_eq_some_iff.1 h).1

/-- 能宣言的攻击（`State.strikeAt`），攻击对象合法（`State.aimAt`） -/
theorem State.strikeAt_aimAt {s : State} {a : Monster} {t x : Option Nat} (h : s.strikeAt a t = some x) :
    s.aimAt a t = some x := State.aimAt_of_filter h

/-- 重新选择的攻击对象（`State.reaim`）合法（`State.aimAt`） -/
theorem State.reaim_aimAt {s : State} {a : Monster} {t x : Option Nat} (h : s.reaim a t = some x) :
    s.aimAt a t = some x := State.aimAt_of_filter h

theorem State.attack_shape {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    i < s.me.monsters.length ∧ t ∈ none :: (List.range s.opp.monsters.length).map some := by
  unfold State.attack at h
  split at h
  · cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · refine ⟨lt_length_of_getElem? hm, ?_⟩
        cases hd : s.strikeAt a t with
        | none => simp [hd] at h
        | some d => exact State.aimAt_shape (State.strikeAt_aimAt hd)
      · contradiction
  · contradiction

theorem State.reattack_shape {s x : State} {i : Nat} {t : Option Nat} (h : s.reattack i t = some x) :
    i < s.me.monsters.length ∧ t ∈ none :: (List.range s.opp.monsters.length).map some := by
  unfold State.reattack at h
  split at h
  · rename_i b a hb hm
    split at h
    · refine ⟨lt_length_of_getElem? hm, ?_⟩
      split at h
      · rename_i d hd
        exact State.aimAt_shape (State.reaim_aimAt hd)
      · contradiction
    · contradiction
  · contradiction

theorem State.mem_attacks {s : State} {i : Nat} {t : Option Nat}
    (h : i < s.me.monsters.length ∧ t ∈ none :: (List.range s.opp.monsters.length).map some) :
    Action.attack i t ∈ s.attacks :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 h.1, List.mem_map.2 ⟨t, h.2, rfl⟩⟩

theorem State.mem_targetChoices {s : State} {t : Option Target} (h : s.targetInRange t = true) :
    t ∈ s.targetChoices := by
  cases t with
  | none => simp [State.targetChoices]
  | some x =>
    cases x with
    | monster side i => cases side <;> simp_all [State.targetChoices, State.targetsOf, State.targetInRange]
    | grave side i z =>
      cases hc : (s.player side).grave[i]? with
      | none => simp [State.targetInRange, hc] at h
      | some c =>
        have hi := lt_length_of_getElem? hc
        cases side <;> simp_all [State.targetChoices, State.targetsOf, State.targetInRange]
    | spellTrap side i =>
      cases side <;> simp_all [State.targetChoices, State.targetsOf, State.targetInRange]
    | take side i z =>
      cases hm : (s.player side).monsters[i]? with
      | none => simp [State.targetInRange, hm] at h
      | some m =>
        have hi := lt_length_of_getElem? hm
        cases side <;> simp_all [State.targetChoices, State.targetsOf, State.targetInRange]
    | deck i d => simp [State.targetInRange] at h
    | hand i d => simp [State.targetInRange] at h
    | gy i d => simp [State.targetInRange] at h
    | fusion i hs fs d z xs => simp [State.targetInRange] at h
    | ritual i hs fs d => simp [State.targetInRange] at h
    | refill gs us => simp [State.targetInRange] at h
    | discard hs => simp [State.targetInRange] at h
    | cards xs => simp [State.targetInRange] at h
    | alt k => simp [State.targetInRange] at h
    | altAt k u => simp [State.targetInRange] at h
    | many ps => simp [State.targetInRange] at h
    | graves is js => simp [State.targetInRange] at h
    | swap i z j w => simp [State.targetInRange] at h
    | mats a b to => simp [State.targetInRange] at h
    | duo a b => simp [State.targetInRange] at h
    | banished side i z =>
      cases hc : (s.player side).banished[i]? with
      | none => simp [State.targetInRange, hc] at h
      | some c =>
        have hi := lt_length_of_getElem? hc
        cases side <;> simp_all [State.targetChoices, State.targetsOf, State.targetInRange]

/-- 融合召唤合法的话（`State.fusionOk`）满足的各个条件 -/
theorem State.fusionOk_parts {s : State} {who : Side} {f : CardFilter} {m : Melt} {i : Nat} {hs fs xs : List Nat}
    {z : Zone} (hok : s.fusionOk who f m i hs fs xs z = true) :
    ∃ c spec slots, (s.player who).extra[i]? = some c ∧ c.kind = .monster spec ∧ spec.extra = some (.fusion slots) ∧
      f.matches c = true ∧ (strictlyIncreasing hs = true ∧ hs.all (· < (s.player who).hand.length) = true) ∧
      (strictlyIncreasing fs = true ∧ fs.all (· < (s.player who).monsters.length) = true) ∧
      hs.length + fs.length + xs.length = slots.length ∧
      matchMats slots ((s.matList who hs fs xs).map Prod.snd) = true ∧
      placeOk who (dropIdxs fs (s.player who).monsters) (dropIdxs (srcIdxs 0 xs) (s.player who.other).monsters)
        false true z = true ∧ s.maySpecial who c .fusion = true ∧
      s.canMelt who (pickIdxs fs (s.player who).monsters) who m.kind = true ∧ s.moreOk who m i xs = true ∧
      s.meltOk who m c fs (s.matList who hs fs xs) = true ∧ (m.sinks = true → slots.length ≤ maxSunk) := by
  unfold State.fusionOk at hok
  dsimp only at hok
  split at hok
  · rename_i c hc
    split at hok
    · rename_i spec hk
      split at hok
      · rename_i slots hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, ⟨h11, h12⟩, h13⟩ := hok
        exact ⟨c, spec, slots, hc, hk, hx, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, h7, h8, h9, h10, h11, h12,
          fun h => by simpa [h] using h13⟩
      · contradiction
    · contradiction
  · contradiction

theorem State.mem_fusionTargets {s : State} {who : Side} {f : CardFilter} {m : Melt} {i : Nat}
    {hs fs : List Nat} {z : Zone} (d : Bool) (hok : s.fusionOk who f m i hs fs [] z = true) :
    Target.fusion i hs fs d z ∈ s.fusionTargets who := by
  obtain ⟨c, spec, slots, hc, hk, hx, -, ⟨hhi, hha⟩, ⟨hfi, hfa⟩, hlen, -, hz, -⟩ := State.fusionOk_parts hok
  simp only [List.length_nil, Nat.add_zero] at hlen
  have hslots : Card.fusionSlots c = slots.length := by simp [Card.fusionSlots, hk, hx]
  obtain ⟨hh1, -⟩ := mem_combos_range hhi hha
  obtain ⟨hf1, -⟩ := mem_combos_range hfi hfa
  have hk' : slots.length - hs.length = fs.length := by omega
  unfold State.fusionTargets
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨i, lt_length_of_getElem? hc, hs.length, ?_, hs, hh1, fs, ?_, ?_⟩
  · simp only [hc, Option.map_some, Option.getD_some, hslots]
    omega
  · simp only [hc, Option.map_some, Option.getD_some, hslots, hk']
    exact hf1
  · exact ⟨z, placeOk_mem_allZones hz, by cases d <;> simp⟩

/-- 别的地方的素材的编号在范围里（`State.matMax`） -/
theorem State.matCard_lt {s : State} {who : Side} {x : Nat} (h : (s.matCard who x).isSome = true) :
    x < s.matMax := by
  have key : ∀ {α : Type} (l : List α), l[x / 6]?.isSome = true → x / 6 < l.length := fun l hl => by
    cases hq : l[x / 6]? with
    | none => simp [hq] at hl
    | some _ => exact lt_length_of_getElem? hq
  have h2 : ∀ {α β : Type} (o : Option α) (g : α → β), (o.map g).isSome = true → o.isSome = true := fun o g ho => by
    cases o <;> simp_all
  have h3 : ∀ (o : Option Monster), (o.filter Monster.faceUp).isSome = true → o.isSome = true := fun o ho => by
    cases o <;> simp_all
  unfold State.matCard at h
  unfold State.matMax
  split at h
  · have := key _ (h3 _ (h2 _ _ h)); cases who <;> simp only [State.player, Side.other] at this <;> omega
  · have := key _ (h2 _ _ h); cases who <;> simp only [State.player] at this <;> omega
  · have := key _ (h2 _ _ h); cases who <;> simp only [State.player, Side.other] at this <;> omega
  · have := key _ h; cases who <;> simp only [State.player] at this <;> omega
  · have := key _ h; cases who <;> simp only [State.player] at this <;> omega
  · have := key _ h; cases who <;> simp only [State.player] at this <;> omega

/-- 合法的融合召唤用的别的地方的素材都能用（`State.matCand`） -/
theorem State.meltOk_cand {s : State} {who : Side} {m : Melt} {c : Card} {hs fs xs : List Nat}
    (h1 : ∀ x ∈ xs, (s.matCard who x).isSome = true) (h2 : s.meltOk who m c fs (s.matList who hs fs xs) = true) :
    ∀ x ∈ xs, x < s.matMax ∧ s.matCand who m x = true ∧ ((m.stock (matSrc x)).isSome = true) := by
  intro x hx
  have hs1 := h1 x hx
  simp only [State.meltOk, Bool.and_eq_true, List.all_eq_true] at h2
  cases hcd : s.matCard who x with
  | none => simp [hcd] at hs1
  | some d =>
    have hm : (matSrc x, d) ∈ s.matList who hs fs xs := by
      unfold State.matList
      exact List.mem_append_right _ (List.mem_filterMap.2 ⟨x, hx, by simp [hcd]⟩)
    have h3 := h2.1.1.1.1.1 _ hm
    refine ⟨State.matCard_lt hs1, ?_, ?_⟩
    · cases hst : m.stock (matSrc x) with
      | none => simp [hst] at h3
      | some k =>
        simp only [hst, Option.any_some, Bool.and_eq_true] at h3
        simp [State.matCand, hcd, hst, h3.1]
    · cases hst : m.stock (matSrc x) with
      | none => simp [hst] at h3
      | some k => rfl

/-- 只用手卡·自己场上的素材的融合召唤（`Melt.near`）没有别的地方的素材 -/
theorem Melt.near_stock {m : Melt} (hn : m.near = true) (x : Nat) : (m.stock (matSrc x)).isSome = false := by
  have hx : matSrc x ≠ .hand ∧ matSrc x ≠ .field := by unfold matSrc; split <;> simp
  cases hst : m.stock (matSrc x) with
  | none => rfl
  | some k =>
    have h1 := List.find?_some hst
    have h2 := List.mem_of_find?_eq_some hst
    simp only [Melt.near, List.all_eq_true] at hn
    have h3 := hn k h2 (matSrc x) (by simpa using h1)
    simp [hx.1, hx.2] at h3

/-- 仪式召唤合法的话（`State.ritualOk`）满足的各个条件 -/
theorem State.ritualOk_parts {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {hs fs xs : List Nat}
    {m : Rite} {x : MatSrc} (hok : s.ritualOk who f e i hs fs m x xs = true) :
    ∃ c spec, s.riteCard who x i = some c ∧ c.kind = .monster spec ∧ spec.ritual = true ∧ f.matches c = true ∧
      (x == .hand && hs.contains i) = false ∧
      (strictlyIncreasing hs = true ∧ hs.all (· < (s.player who).hand.length) = true) ∧
      (strictlyIncreasing fs = true ∧ fs.all (· < (s.player who).monsters.length) = true) ∧
      placeOk who (dropIdxs fs (s.player who).monsters) (dropIdxs (srcIdxs 0 xs) (s.player who.other).monsters)
        false false .main = true ∧ s.maySpecial who c .ritual = true ∧
      (match m.toll with
        | some n => (s.matList who hs fs xs).isEmpty && decide (n * spec.level < (s.player who).lp)
        | none => !(s.matList who hs fs xs).isEmpty &&
            ((s.matList who hs fs xs).map Prod.snd).all (·.ritualLevel.isSome) &&
            ritualSum e spec.level (((s.matList who hs fs xs).map Prod.snd).filterMap Card.ritualLevel)) = true ∧
      (m.melt.sinks = true → hs.length + fs.length + xs.length ≤ maxRite) ∧
      s.riteOk who m c spec x i fs xs (s.matList who hs fs xs) = true := by
  unfold State.ritualOk at hok
  dsimp only at hok
  split at hok
  · rename_i c hc
    split at hok
    · rename_i spec hk
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h7⟩, h2⟩, h3⟩, -⟩, -⟩, h8⟩, h6⟩ := hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      obtain ⟨⟨⟨⟨⟨⟨hr, hf⟩, hni⟩, hhi⟩, hha⟩, hfi⟩, hfa⟩ := h1
      exact ⟨c, spec, hc, hk, hr, hf, hni, ⟨hhi, hha⟩, ⟨hfi, hfa⟩, h2, h3, h7, fun h => by simpa [h] using h8, h6⟩
    · contradiction
  · contradiction

/-- 仪式召唤的素材满足的条件（`State.riteOk`） -/
theorem State.riteOk_parts {s : State} {who : Side} {m : Rite} {c : Card} {spec : MonsterSpec} {x : MatSrc} {i : Nat}
    {fs xs : List Nat} {l : List (MatSrc × Card)} (h : s.riteOk who m c spec x i fs xs l = true) :
    m.srcs.contains x = true ∧ strictlyIncreasing xs = true ∧ (∀ y ∈ xs, (s.matCard who y).isSome = true) ∧
      s.meltOk who m.melt c fs l = true ∧ (∀ f ∈ m.each, ∃ y ∈ l, f.matches y.2 = true) ∧
      ∀ f, spec.riteNot = some f → ∀ y ∈ l, f.matches y.2 = false := by
  unfold State.riteOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, fun y hy => ?_, h5, fun f hf => ?_, fun f hf y hy => ?_⟩
  · have := List.all_eq_true.1 h3 y hy
    rw [Bool.and_eq_true] at this
    exact this.1
  · exact List.any_eq_true.1 (List.all_eq_true.1 h7 f hf)
  · rw [hf] at h8
    simpa using List.all_eq_true.1 h8 y hy

/-- 只用手卡·自己场上的怪兽、仪式召唤手卡的仪式怪兽的（`Rite.near`）：仪式怪兽在手卡，没有别的地方的素材 -/
theorem State.riteOk_near {s : State} {who : Side} {m : Rite} {c : Card} {spec : MonsterSpec} {x : MatSrc} {i : Nat}
    {hs fs xs : List Nat} (hn : m.near = true) (h : s.riteOk who m c spec x i fs xs (s.matList who hs fs xs) = true) :
    x = .hand ∧ xs = [] := by
  obtain ⟨h1, -, h3, h4, -⟩ := State.riteOk_parts h
  rw [Rite.near, Bool.and_eq_true, beq_iff_eq] at hn
  refine ⟨by simpa [hn.1] using h1, ?_⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    have := (State.meltOk_cand h3 h4 y List.mem_cons_self).2.2
    simp [Melt.near_stock (m := m.melt) hn.2] at this

theorem State.mem_ritualTargets {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {m : Rite} {x : MatSrc}
    {hs fs xs : List Nat} (d : Bool) (hn : m.near = true) (hok : s.ritualOk who f e i hs fs m x xs = true) :
    Target.ritual i hs fs d x xs ∈ s.ritualTargets who := by
  obtain ⟨c, spec, hc, hk, hr, -, hni, ⟨hhi, hha⟩, ⟨hfi, hfa⟩, -, -, -, -, h8⟩ := State.ritualOk_parts hok
  obtain ⟨rfl, rfl⟩ := State.riteOk_near hn h8
  have hc : (s.player who).hand[i]? = some c := hc
  have hrit : (Option.map Card.isRitual (s.player who).hand[i]?).getD false = true := by
    simp [hc, Card.isRitual, hk, hr]
  have hni' : hs.contains i = false := by simpa using hni
  unfold State.ritualTargets
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨i, lt_length_of_getElem? hc, ?_⟩
  simp only [hrit, ↓reduceIte, List.mem_flatMap]
  refine ⟨hs, mem_subsets hhi hha, ?_⟩
  simp only [hni', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  exact ⟨fs, mem_subsets hfi hfa, by cases d <;> simp⟩

theorem State.mem_refillTargets {s : State} {who : Side} {gs us : List Nat}
    (hok : (s.player who).refillOk gs us = true) : Target.refill gs us ∈ s.refillTargets who := by
  simp only [Player.refillOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hgi, hga⟩, hui⟩, hua⟩, hlen⟩, -⟩, -⟩ := hok
  obtain ⟨hg1, -⟩ := mem_combos_range hgi hga
  obtain ⟨hu1, -⟩ := mem_combos_range hui hua
  unfold State.refillTargets
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨gs.length, by omega, gs, hg1, us, ?_, rfl⟩
  rw [show 3 - gs.length = us.length by omega]
  exact hu1

theorem State.mem_effectTargets {s : State} {who : Side} {n m : Nat} {hs : List Nat}
    (hok : (s.player who).discardOk n m hs = true) : Target.discard hs ∈ s.effectTargets who (.drawDiscard n m) := by
  simp only [Player.discardOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨hd, hinc⟩, hall⟩, hlen⟩ := hok
  obtain ⟨h1, -⟩ := mem_combos_range hinc hall
  simp only [State.effectTargets, hd, ↓reduceIte, List.mem_map]
  exact ⟨hs, hlen ▸ h1, rfl⟩

/-- 暗之诱惑除外的合法选法都列出来了 -/
theorem State.mem_drawBanish {s : State} {who : Side} {n : Nat} {f : CardFilter} {hs : List Nat}
    (hok : (s.player who).drawBanishOk n f hs = true) : Target.discard hs ∈ s.effectTargets who (.drawBanish n f) := by
  unfold Player.drawBanishOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, h⟩ := hok
  split at h
  · rename_i i
    cases hc : ((s.player who).draw n).hand[i]? with
    | none => rw [hc] at h; contradiction
    | some c => exact List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩
  · contradiction

/-- 结算时再选卡的效果（`Effect.more`）的合法选法都列出来了 -/
theorem Player.mem_moreTargets {p : Player} {m : More} {t : Target} {r : Ref} (h : p.moreRef m t = some r) :
    t ∈ p.moreTargets m := by
  unfold Player.moreRef at h
  split at h
  · split at h
    · rename_i hok
      unfold Player.tossOk at hok
      split at hok
      · rename_i i
        cases hc : p.hand[i]? with
        | none => rw [hc] at hok; contradiction
        | some c => exact List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩
      · contradiction
    · contradiction
  · exact List.mem_singleton.2 rfl
  · rename_i i
    split at h
    · cases hc : p.deck[i]? with
      | none => simp [hc] at h
      | some c => exact List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩
    · contradiction
  · contradiction

/-- 双方各自从手卡选卡（`Deal`）的合法选法都列出来了 -/
theorem Player.mem_dealTargets {p : Player} {d : Deal} {hs : List Nat} (hok : p.dealOk d hs = true) :
    Target.discard hs ∈ p.dealTargets d := by
  unfold Player.dealOk at hok
  unfold Player.dealTargets
  split at hok
  · rename_i hd
    simp only [Player.discardOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨-, hinc⟩, hall⟩, hlen⟩ := hok
    obtain ⟨h1, -⟩ := mem_combos_range hinc hall
    simp only [hd, ↓reduceIte, List.mem_map]
    exact ⟨hs, hlen ▸ h1, rfl⟩
  · rename_i hd
    simp only [List.isEmpty_iff] at hok
    simp [hd, hok]

/-- `combos k xs` 里的都是 `xs` 的子列 -/
theorem combos_sublist {k : Nat} {xs t : List Nat} (h : t ∈ combos k xs) : t.Sublist xs := by
  induction xs generalizing k t with
  | nil =>
    cases k with
    | zero =>
      simp only [combos, List.mem_singleton] at h
      subst h
      exact List.Sublist.slnil
    | succ k => simp [combos] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [combos, List.mem_singleton] at h
      subst h
      exact List.nil_sublist _
    | succ k =>
      simp only [combos, List.mem_append, List.mem_map] at h
      rcases h with ⟨u, hu, rfl⟩ | h
      · exact (ih hu).cons_cons x
      · exact (ih h).cons x

/-- `xs` 的子列 `t` 在 `combos t.length xs` 里 -/
theorem mem_combos_of_sublist {t xs : List Nat} (h : t.Sublist xs) : t ∈ combos t.length xs := by
  induction h with
  | slnil => simp [combos]
  | cons x _ ih =>
    rename_i l₁ l₂ _
    cases l₁ with
    | nil => simp [combos]
    | cons y ys =>
      simp only [combos, List.length_cons, List.mem_append] at ih ⊢
      exact Or.inr ih
  | cons_cons x _ ih =>
    simp only [combos, List.length_cons, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, ih, rfl⟩

theorem mem_bools : ∀ (ds : List Bool), ds ∈ bools ds.length
  | [] => by simp [bools]
  | d :: ds => by
    simp only [bools, List.length_cons, List.mem_flatMap]
    exact ⟨ds, mem_bools ds, by cases d <;> simp⟩

/-- 任意数量特殊召唤合法的选法都在 `State.effectTargets` 里 -/
theorem State.mem_swarmTargets {s : State} {who : Side} {w : Swarm} {ps : List (Nat × Bool)}
    (hok : s.swarmOk who w ps = true) : Target.many ps ∈ s.effectTargets who (.swarm w) := by
  simp only [State.swarmOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hinc, hall⟩, -⟩ := hok
  have hP : ∀ i ∈ ps.map Prod.fst, w.cand (w.src (s.player who)) i = true ∧ i < (w.src (s.player who)).length := by
    intro i hi
    obtain ⟨⟨j, d⟩, hx, rfl⟩ := List.mem_map.1 hi
    have hp := hall (j, d) hx
    unfold State.swarmPick at hp
    unfold Swarm.cand
    cases hc : (w.src (s.player who))[j]? with
    | none => simp [hc] at hp
    | some c =>
      simp only [hc, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, lt_length_of_getElem? hc⟩
  obtain ⟨h1, -⟩ := mem_combos_range hinc (List.all_eq_true.2 fun i hi => by simpa using (hP i hi).2)
  have hsub : (ps.map Prod.fst).Sublist
      ((List.range (w.src (s.player who)).length).filter (w.cand (w.src (s.player who)))) := by
    have := (combos_sublist h1).filter (w.cand (w.src (s.player who)))
    rwa [List.filter_eq_self.2 fun i hi => (hP i hi).1] at this
  simp only [State.effectTargets, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨(ps.map Prod.fst).length, by have := hsub.length_le; omega, ps.map Prod.fst, mem_combos_of_sublist hsub,
    ps.map Prod.snd, by simpa using mem_bools (ps.map Prod.snd), ?_⟩
  rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- 用别的地方的素材的融合召唤的合法选法都列出来了（`State.meltTargets`） -/
theorem State.mem_meltTargets {s : State} {who : Side} {f : CardFilter} {m : Melt} {i : Nat}
    {hs fs xs : List Nat} {z : Zone} (d : Bool) (hne : xs ≠ []) (hok : s.fusionOk who f m i hs fs xs z = true) :
    Target.fusion i hs fs d z xs ∈ s.effectTargets who (.fusion f m) := by
  obtain ⟨c, spec, slots, hc, hk, hx, hf, ⟨hhi, hha⟩, ⟨hfi, hfa⟩, hlen, hmat, hz, -, -, h1, h2, -⟩ :=
    State.fusionOk_parts hok
  have hcard : ∀ x ∈ xs, (s.matCard who x).isSome = true := fun x hx => by
    simp only [State.moreOk, Bool.and_eq_true, List.all_eq_true] at h1
    exact (h1.1.2 x hx).1
  have hcand := State.meltOk_cand hcard h2
  obtain ⟨y, hy⟩ : ∃ y, y ∈ xs := List.exists_mem_of_ne_nil _ hne
  have hnear : m.near = false := by
    cases hn : m.near with
    | false => rfl
    | true => have := (hcand y hy).2.2; simp [Melt.near_stock hn] at this
  have hslots : Card.fusionSlots c = slots.length := by simp [Card.fusionSlots, hk, hx]
  have hpos : 0 < xs.length := List.length_pos_iff.2 hne
  obtain ⟨hh1, -⟩ := mem_combos_range hhi hha
  obtain ⟨hf1, -⟩ := mem_combos_range hfi hfa
  have hinc : strictlyIncreasing xs = true := by
    simp only [State.moreOk, Bool.and_eq_true] at h1
    exact h1.1.1
  obtain ⟨hx1, -⟩ := mem_combos_range (n := s.matMax) hinc (List.all_eq_true.2 fun x h => by
    simpa using (hcand x h).1)
  have hsub : xs.Sublist ((List.range s.matMax).filter (s.matCand who m)) := by
    have := (combos_sublist hx1).filter (s.matCand who m)
    rwa [List.filter_eq_self.2 fun x h => (hcand x h).2.1] at this
  have hfuse : c.fuses ((s.matList who hs fs xs).map Prod.snd) = true := by simp [Card.fuses, hk, hx, hmat]
  have e1 : xs.length - 1 + 1 = xs.length := by omega
  simp only [State.effectTargets, hnear, Bool.false_eq_true, ↓reduceIte, State.meltTargets, List.mem_flatMap,
    List.mem_range]
  refine ⟨i, lt_length_of_getElem? hc, ?_⟩
  simp only [hc, Option.any_some, hf, ↓reduceIte, Option.map_some, Option.getD_some, hslots, List.mem_flatMap,
    List.mem_range]
  refine ⟨xs.length - 1, by omega, xs, by rw [e1]; exact mem_combos_of_sublist hsub, hs.length, by omega, hs, hh1,
    fs, ?_, ?_⟩
  · rw [show slots.length - (xs.length - 1 + 1) - hs.length = fs.length by omega]
    exact hf1
  · simp only [hfuse, ↓reduceIte, List.mem_flatMap]
    exact ⟨z, placeOk_mem_allZones hz, by cases d <;> simp⟩

/-- 仪式怪兽的编号在范围里 -/
theorem State.riteCard_lt {s : State} {who : Side} {x : MatSrc} {i : Nat} {c : Card}
    (h : s.riteCard who x i = some c) :
    i < (s.player who).hand.length + (s.player who).grave.length + (s.player who).deck.length +
      (s.player who).banished.length := by
  cases x <;> simp only [State.riteCard, reduceCtorEq] at h <;> have := lt_length_of_getElem? h <;> omega

/-- 仪式怪兽、素材在别的地方的仪式召唤的合法选法都列出来了（`State.riteTargets`） -/
theorem State.mem_riteTargets {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {m : Rite} {x : MatSrc}
    {hs fs xs : List Nat} (d : Bool) (hn : m.near = false) (hok : s.ritualOk who f e i hs fs m x xs = true) :
    Target.ritual i hs fs d x xs ∈ s.effectTargets who (.ritual f e m) := by
  obtain ⟨c, spec, hc, hk, hr, hf, -, ⟨hhi, hha⟩, ⟨hfi, hfa⟩, -, -, -, -, h8⟩ := State.ritualOk_parts hok
  obtain ⟨h1, h2, h3, h4, -⟩ := State.riteOk_parts h8
  have hcand := State.meltOk_cand h3 h4
  obtain ⟨hx1, -⟩ := mem_combos_range (n := s.matMax) h2 (List.all_eq_true.2 fun y h => by
    simpa using (hcand y h).1)
  have hsub : xs.Sublist ((List.range s.matMax).filter (s.matCand who m.melt)) := by
    have := (combos_sublist hx1).filter (s.matCand who m.melt)
    rwa [List.filter_eq_self.2 fun y h => (hcand y h).2.1] at this
  have hrit : ((s.riteCard who x i).any fun c => c.isRitual && f.matches c) = true := by
    simp [hc, Card.isRitual, hk, hr, hf]
  simp only [State.effectTargets, hn, Bool.false_eq_true, ↓reduceIte, State.riteTargets, List.mem_flatMap,
    List.mem_range]
  refine ⟨x, by simpa using h1, i, State.riteCard_lt hc, ?_⟩
  simp only [hrit, ↓reduceIte, List.mem_flatMap, List.mem_range]
  exact ⟨xs.length, Nat.lt_succ_of_le hsub.length_le, xs, mem_combos_of_sublist hsub, hs, mem_subsets hhi hha,
    fs, mem_subsets hfi hfa, by cases d <;> simp⟩

/-- 从额外卡组特殊召唤的合法选法都列出来了 -/
theorem State.mem_callTargets {s : State} {who : Side} {f : CardFilter} {m : Call} {i : Nat} {z : Zone} (d : Bool)
    (hok : s.callOk who f m i z = true) : Target.fusion i [] [] d z ∈ s.callTargets who := by
  unfold State.callOk at hok
  split at hok
  · rename_i c hc
    split at hok
    · rw [Bool.and_eq_true] at hok
      have hz : z ∈ allZones := by
        have h2 := hok.2
        split at h2
        · simp only [Bool.and_eq_true] at h2
          exact placeOk_mem_allZones h2.2
        · obtain ⟨x, -, hx⟩ := (Option.any_eq_true _ _).1 h2
          simp only [Bool.and_eq_true] at hx
          exact placeOk_mem_allZones hx.2
      simp only [State.callTargets, List.mem_flatMap, List.mem_range]
      exact ⟨i, lt_length_of_getElem? hc, z, hz, by cases d <;> simp⟩
    · contradiction
  · contradiction

/-- 编号严格递增、都在严格递增的列表 `l` 里的话，是从 `l` 里选出来的一种 -/
theorem mem_combos_of_sorted : ∀ {l ts : List Nat}, l.Pairwise (· < ·) → strictlyIncreasing ts = true →
    (∀ x ∈ ts, x ∈ l) → ts ∈ combos ts.length l
  | _, [], _, _, _ => by simp [combos]
  | [], x :: _, _, _, h => by simpa using h x List.mem_cons_self
  | y :: l, x :: xs, hl, hinc, h => by
    obtain ⟨hinc', hlt⟩ := strictlyIncreasing_cons hinc
    obtain ⟨hy, hl'⟩ := List.pairwise_cons.1 hl
    simp only [List.length_cons, combos]
    by_cases hxy : x = y
    · subst hxy
      refine List.mem_append_left _ (List.mem_map.2 ⟨xs, mem_combos_of_sorted hl' hinc' fun z hz => ?_, rfl⟩)
      have h1 := hlt z hz
      have h2 := h z (List.mem_cons_of_mem _ hz)
      simp only [List.mem_cons] at h2
      rcases h2 with rfl | h2
      · omega
      · exact h2
    · refine List.mem_append_right _ (mem_combos_of_sorted (ts := x :: xs) hl' hinc fun z hz => ?_)
      have hx : x ∈ l := by simpa [hxy] using h x List.mem_cons_self
      have h2 := h z hz
      simp only [List.mem_cons] at hz h2
      rcases h2 with rfl | h2
      · have := hy x hx
        rcases hz with rfl | hz
        · omega
        · have := hlt _ hz
          omega
      · exact h2

theorem le_sum_of_mem {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | x :: l, h => by
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := le_sum_of_mem h
      omega

/-- 一方的怪兽的超量素材的编号都在 `Player.matIdxs` 里 -/
theorem Player.mem_matIdxs {p : Player} {j : Nat} (h : p.hasMat j = true) : j ∈ p.matIdxs := by
  refine List.mem_filter.2 ⟨List.mem_range.2 ?_, h⟩
  obtain ⟨m, hm, hj⟩ := (Option.any_eq_true _ _).1 h
  have hle : m.xyzMats.length ≤ (p.monsters.map (·.xyzMats.length)).sum :=
    le_sum_of_mem (List.mem_map.2 ⟨m, List.mem_of_getElem? hm, rfl⟩)
  simp only [decide_eq_true_eq] at hj
  omega

theorem Player.matIdxs_sorted (p : Player) : p.matIdxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- 把卡变成超量素材的效果的合法选法都列出来了（卡组的卡在 `State.baseTargets` 里） -/
theorem State.mem_stackTargets {s : State} {who : Side} {k : Stack} {t : Target} {r : Ref}
    (h : s.stackRef who k t = some r) : t ∈ s.baseTargets who ∨ t ∈ s.stackTargets who k := by
  unfold State.stackRef at h
  split at h
  · rename_i f n hand deck hs hk
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨-, hlen, hinc⟩, hall⟩, -⟩ := hok
      refine Or.inr ?_
      simp only [State.stackTargets, hk, List.mem_map]
      exact ⟨hs, hlen ▸ (mem_combos_range hinc hall).1, rfl⟩
    · contradiction
  · rename_i i hk
    cases hc : (s.player who).deck[i]? with
    | none => simp [hc] at h
    | some c =>
      refine Or.inl ?_
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i side i hk
    cases hc : (s.player side).grave[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      refine Or.inr ?_
      simp only [State.stackTargets, hk, List.mem_map]
      exact ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩
  · rename_i a b to hk
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
      obtain ⟨⟨hown, hlen⟩, hall⟩ := hok
      refine Or.inr ?_
      simp only [State.stackTargets, hk, List.mem_flatMap, List.mem_map]
      have hto : to ∈ none :: (List.range (s.player who).monsters.length).map some := by
        cases to with
        | none => exact List.mem_cons_self
        | some i =>
          cases hm : (s.player who).monsters[i]? with
          | none => split at h <;> simp_all
          | some m =>
            exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hm), rfl⟩)
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 hlen
      rw [hj] at hall
      refine ⟨j, Player.mem_matIdxs (by simpa using hall), to, hto, ?_⟩
      cases who <;> simp_all [Side.part, Side.other]
    · contradiction
  · contradiction

/-- 取除超量素材的效果的合法选法都列出来了 -/
theorem State.mem_stripTargets {s : State} {who : Side} {k : Strip} {t : Target} {r : Ref}
    (h : s.stripRef who k t = some r) : t ∈ s.stripTargets who k := by
  unfold State.stripRef at h
  split at h
  · rename_i a b
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨hlen, ha, hb⟩, hma⟩, hmb⟩ := hok
      have key : ∀ (side : Side) (d : List Nat), strictlyIncreasing d = true → d.all (s.stripAt who k side) = true →
          d ∈ combos d.length ((s.player side).matIdxs.filter (s.stripAt who k side)) := fun side d hd hall =>
        mem_combos_of_sorted ((s.player side).matIdxs_sorted.filter _) hd fun j hj => by
          have h1 := List.all_eq_true.1 hall j hj
          refine List.mem_filter.2 ⟨Player.mem_matIdxs ?_, h1⟩
          unfold State.stripAt at h1
          simp only [Bool.and_eq_true] at h1
          exact h1.1
      have hb' : k.n - a.length = b.length := by omega
      simp only [State.stripTargets, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a.length, by omega, a, key .mine a ha hma, b, hb' ▸ key .opp b hb hmb, rfl⟩
    · contradiction
  · contradiction

/-- `orders` 列出了每一个排列 -/
theorem mem_orders {l xs : List Nat} (h : l.Perm xs) : l ∈ orders xs.length xs := by
  induction l generalizing xs with
  | nil => simp [List.nil_perm.1 h, orders]
  | cons x l ih =>
    have hx : x ∈ xs := h.subset List.mem_cons_self
    have hl : xs.length = (xs.erase x).length + 1 := by
      rw [List.length_erase_of_mem hx]
      have := List.length_pos_of_mem hx
      omega
    rw [hl, orders]
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨l, ih (List.cons_perm_iff_perm_erase.1 h).2, rfl⟩⟩

/-- 结算时再选卡的效果（`Effect.more`）的合法选法都列出来了 -/
theorem State.mem_moreTargets {s : State} {who : Side} {m : More} {t : Target} {r : Ref}
    (h : s.moreRef who m t = some r) : t ∈ s.baseTargets who ∨ t ∈ s.moreTargets who m := by
  cases m with
  | stack k => exact State.mem_stackTargets h
  | strip k => exact Or.inr (State.mem_stripTargets h)
  | sort n foe need =>
    simp only [State.moreRef] at h
    split at h
    · rename_i is
      simp only [Option.ite_none_right_eq_some, Player.sortOk, Bool.and_eq_true, List.isPerm_iff] at h
      have h1 := mem_orders h.1.2
      rw [List.length_range] at h1
      exact Or.inr (List.mem_map.2 ⟨is, h1, rfl⟩)
    · contradiction
  | _ =>
    simp only [State.moreRef] at h
    exact Or.inr (Player.mem_moreTargets h)

theorem State.mem_effectTargets_more {s : State} {who : Side} {m : More} {t : Target}
    (h : t ∈ s.moreTargets who m) : t ∈ s.effectTargets who (.more m) := by
  cases m <;> first
    | exact absurd h List.not_mem_nil
    | exact h

theorem State.mem_choiceOf {s : State} {who : Side} {e : Effect} {t : Option Target} {r : Ref}
    (h : s.choiceOf who e t = some r) : ∃ x, t = some x ∧ x ∈ s.choiceTargets who e := by
  unfold State.choiceOf at h
  split at h
  · rename_i src f pos i d
    split at h
    · unfold State.pickMonster at h
      simp only [↓reduceIte] at h
      cases hc : (s.player who).deck[i]? with
      | none => simp [hc] at h
      | some c =>
        refine ⟨_, rfl, List.mem_append_left _ ?_⟩
        simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by cases d <;> simp⟩))))
    · contradiction
  · rename_i src f pos i d
    split at h
    · unfold State.pickMonster at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hc : (s.player who).hand[i]? with
      | none => simp [hc] at h
      | some c =>
        refine ⟨_, rfl, List.mem_append_left _ ?_⟩
        simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by cases d <;> simp⟩))))
    · contradiction
  · rename_i src f pos i d
    split at h
    · unfold State.pickGrave at h
      cases hc : (s.player who).grave[i]? with
      | none => simp [hc] at h
      | some c =>
        refine ⟨_, rfl, List.mem_append_left _ ?_⟩
        simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by cases d <;> simp⟩)))
    · contradiction
  · rename_i f _ _ i
    cases hc : (s.player who).deck[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i f i
    cases hc : (s.player who).deck[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  -- 结算时选场上（手卡）的 1 张卡破坏（`More.wreck`）
  · rename_i side i
    cases hc : (s.player side).monsters[i]? with
    | none => simp [hc] at h
    | some m =>
      refine ⟨_, rfl, List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨side, by cases side <;> simp, ?_⟩))⟩
      exact List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩)
  · rename_i i
    cases hc : (s.player who).hand[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_right _ (List.mem_append_right _ ?_)⟩
      simp only [↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨i, lt_length_of_getElem? hc, rfl⟩
  · rename_i side i
    cases hc : (s.player side).spellTraps[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨side, by cases side <;> simp, ?_⟩))⟩
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩)
  -- 自己墓地的 1 张卡（`More.salvage`）
  · rename_i f i
    cases hc : (s.player who).grave[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩)))
  -- 盖放卡组、手卡、墓地的 1 张卡（`More.lay`）
  · rename_i z i
    cases hc : (s.player who).deck[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i z i
    cases hc : (s.player who).hand[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i z i
    cases hc : (s.player who).grave[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩)))
  -- 放到卡组最上面的 1 张卡（`More.load`）
  · rename_i z i
    cases hc : (s.player who).deck[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i z i
    cases hc : (s.player who).hand[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩))))
  · rename_i z i
    cases hc : (s.player who).grave[i]? with
    | none => simp [hc] at h
    | some c =>
      refine ⟨_, rfl, List.mem_append_left _ ?_⟩
      simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩)))
  -- 结算时再选卡（`more`）
  · rename_i hw1 hw2
    refine ⟨_, rfl, ?_⟩
    rcases State.mem_moreTargets h with h1 | h1
    · exact List.mem_append_left _ h1
    · refine List.mem_append_right _ ?_
      exact State.mem_effectTargets_more h1
  · rename_i f _ g i
    split at h
    · cases hc : (s.player who).grave[i]? with
      | none => simp [hc] at h
      | some c =>
        refine ⟨_, rfl, List.mem_append_left _ ?_⟩
        simp only [State.baseTargets, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, lt_length_of_getElem? hc, by simp⟩)))
    · contradiction
  · rename_i f m i hs fs d z xs
    split at h
    · rename_i hok
      by_cases hne : xs = []
      · subst hne
        exact ⟨_, rfl, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (State.mem_fusionTargets d hok))))⟩
      · exact ⟨_, rfl, List.mem_append_right _ (State.mem_meltTargets d hne hok)⟩
    · contradiction
  · rename_i f how _ i d z
    split at h
    · rename_i hok
      exact ⟨_, rfl, List.mem_append_right _ (State.mem_callTargets d hok)⟩
    · contradiction
  · rename_i f e m i hs fs d x xs
    split at h
    · rename_i hok
      cases hn : m.near with
      | true =>
        exact ⟨_, rfl, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (State.mem_ritualTargets d hn hok)))⟩
      | false => exact ⟨_, rfl, List.mem_append_right _ (State.mem_riteTargets d hn hok)⟩
    · contradiction
  · rename_i gs us
    split at h
    · rename_i hok
      refine ⟨_, rfl, List.mem_append_left _ (List.mem_append_right _ (State.mem_refillTargets hok))⟩
    · contradiction
  · rename_i n m hs
    split at h
    · rename_i hok
      exact ⟨_, rfl, List.mem_append_right _ (State.mem_effectTargets hok)⟩
    · contradiction
  · rename_i n f hs
    split at h
    · rename_i hok
      exact ⟨_, rfl, List.mem_append_right _ (State.mem_drawBanish hok)⟩
    · contradiction
  -- 对方选自己的卡：卡组的卡（`foeDump`）、手卡（`foeDiscard`）
  · rename_i f need i
    split at h
    · rename_i c hc
      exact ⟨_, rfl, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩)⟩
    · contradiction
  · rename_i i
    cases hc : (s.player who.other).hand[i]? with
    | none => simp [hc] at h
    | some c =>
      exact ⟨_, rfl, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), rfl⟩)⟩
  -- 双方各自从手卡选卡（`deal`、`dealt`）
  iterate 2
    · split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨_, rfl, List.mem_append_right _ (Player.mem_dealTargets hok.2)⟩
      · contradiction
  · rename_i w ps
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      exact ⟨_, rfl, List.mem_append_right _ (State.mem_swarmTargets hok.1)⟩
    · contradiction
  -- 选场上的怪兽：最高的 1 只（`destroyTop`）
  · rename_i side i
    split at h
    · rename_i m hm
      have hi := lt_length_of_getElem? hm
      refine ⟨_, rfl, List.mem_append_right _ ?_⟩
      cases side <;> simp [State.effectTargets, hi]
    · contradiction
  -- 改变攻击对象（`redirect`）：直接攻击，或者对方的怪兽
  · split at h
    · split at h
      · split at h
        · contradiction
        · split at h
          · exact ⟨_, rfl, List.mem_append_right _ (List.mem_cons_self ..)⟩
          · rename_i i
            split at h
            · rename_i d hd
              exact ⟨_, rfl, List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_map.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hd), rfl⟩))⟩
            · contradiction
          · contradiction
      · contradiction
    · contradiction
  -- 双方各选 1 只交换（`trade`、`cede`）、对方留下的 1 只（`foeKeep`）
  iterate 3
    · rename_i side i
      split at h
      · rename_i m hm
        have hi := lt_length_of_getElem? hm
        refine ⟨_, rfl, List.mem_append_right _ ?_⟩
        cases side <;> simp [State.effectTargets, hi]
      · contradiction
  · contradiction

/-- 「选一种处理」的一种是从卡组、手卡、墓地选 1 张卡：能选的都在 `State.baseTargets` 里 -/
theorem State.effectTargets_way (s : State) (who : Side) (w : Way) : s.effectTargets who w.effect = [] := by
  obtain ⟨x, f, ifs, piles⟩ := w
  cases x <;> rfl

/-- 结算时合法的选法都列出来了（`State.choiceTargets`） -/
theorem State.mem_choiceTargets {s : State} {who : Side} {e : Effect} {t : Option Target} {r : Ref}
    (h : s.choiceRef who e t = some r) : ∃ x, t = some x ∧ x ∈ s.choiceTargets who e := by
  unfold State.choiceRef at h
  split at h
  · rename_i ws k t
    split at h
    · rename_i w hw
      split at h
      · obtain ⟨x, hx, hm⟩ := State.mem_choiceOf h
        rw [Option.some.injEq] at hx
        subst hx
        rw [State.choiceTargets, State.effectTargets_way, List.append_nil] at hm
        refine ⟨_, rfl, List.mem_append_right _ ?_⟩
        exact List.mem_flatMap.2 ⟨k, List.mem_range.2 (lt_length_of_getElem? hw), List.mem_map.2 ⟨t, hm, rfl⟩⟩
      · contradiction
    · contradiction
  · exact State.mem_choiceOf h

/-- 「这张卡的效果」的例外只动誓约，可以选的卡不变 -/
theorem State.lift_choiceTargets (s : State) (l : Link) (w : Side) (e : Effect) :
    (s.lift l).choiceTargets w e = s.choiceTargets w e := by
  unfold State.lift
  split
  · cases e with
    | deal d =>
      simp only [State.choiceTargets, State.effectTargets]
      generalize d.lead w = v
      cases l.who <;> cases w <;> cases v <;> rfl
    | dealt d hs =>
      simp only [State.choiceTargets, State.effectTargets]
      generalize d.lead w = v
      cases l.who <;> cases w <;> cases v <;> rfl
    | redirect r => cases r <;> cases l.who <;> cases w <;> rfl
    | more m =>
      cases m with
      | sort n foe need => cases foe <;> cases l.who <;> cases w <;> rfl
      | _ => cases l.who <;> cases w <;> rfl
    | _ => cases l.who <;> cases w <;> rfl
  · rfl

theorem State.chooseStep_mem {s x : State} {neg : List Nat} {t : Option Target}
    (h : s.chooseStep neg t = some x) :
    Action.choose t ∈ (none :: (s.choiceTargets s.headWho s.headEffect).map some).map Action.choose := by
  unfold State.chooseStep at h
  split at h
  · rename_i l ls hch
    have ha : s.headWho = l.who := by simp [State.headWho, hch]
    split at h
    · rename_i hm
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
      rw [hm.2]
      exact List.mem_map.2 ⟨none, List.mem_cons_self, rfl⟩
    split at h
    · rename_i l' hl
      unfold State.chooseFor at hl
      split at hl
      · rename_i r hcr
        obtain ⟨y, rfl, hy⟩ := State.mem_choiceTargets hcr
        rw [State.lift_choiceTargets] at hy
        have he : s.headEffect = l.effect := by simp [State.headEffect, hch]
        rw [ha, he]
        exact List.mem_map.2 ⟨some y, List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩), rfl⟩
      · split at hl
        · rename_i hn
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
          rw [hn.1]
          exact List.mem_map.2 ⟨none, List.mem_cons_self, rfl⟩
        · contradiction
    · contradiction
  · contradiction

theorem mem_seqs_of {α : Type} {l : List α} : ∀ {xs : List α}, (∀ x ∈ xs, x ∈ l) → xs ∈ seqs l xs.length
  | [], _ => by simp [seqs]
  | x :: xs, h => by
    simp only [seqs, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨x, h x List.mem_cons_self, xs, mem_seqs_of fun y hy => h y (List.mem_cons_of_mem _ hy), rfl⟩

theorem State.spotId_mem {s : State} {who : Side} {f : FieldFilter} {x : Spot} {i : Nat}
    (h : s.spotId who f x = some i) : x ∈ s.spots := by
  obtain ⟨side, mon, idx⟩ := x
  unfold State.spotId at h
  cases mon with
  | true =>
    simp only [↓reduceIte] at h
    cases hm : (s.player side).monsters[idx]? with
    | none => simp [hm] at h
    | some m =>
      have hi := lt_length_of_getElem? hm
      cases side <;> simp_all [State.spots]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hc : (s.player side).spellTraps[idx]? with
    | none => simp [hc] at h
    | some c =>
      have hi := lt_length_of_getElem? hc
      cases side <;> simp_all [State.spots]

theorem State.spotIds_spec {s : State} {who : Side} :
    ∀ {fs : List FieldFilter} {xs : List Spot} {ids : List Nat}, s.spotIds who fs xs = some ids →
      xs.length ≤ fs.length ∧ ids.length = xs.length ∧ ∀ x ∈ xs, x ∈ s.spots
  | _, [], ids, h => by simp [State.spotIds] at h; simp [← h]
  | [], _ :: _, _, h => by simp [State.spotIds] at h
  | f :: fs, x :: xs, ids, h => by
    simp only [State.spotIds] at h
    split at h
    · rename_i i is hi his
      simp only [Option.some.injEq] at h
      obtain ⟨h1, h2, h3⟩ := State.spotIds_spec his
      subst h
      refine ⟨by simp; omega, by simp [h2], ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact State.spotId_mem hi
      · exact h3 y hy
    · contradiction

/-- 变成里侧守备表示的效果以怪兽为对象的话，是 `HideWho.one`；以别的为对象不合法 -/
theorem State.hideRef_target {s : State} {who : Side} {h : Hide} {t : Target} {r : Option Ref}
    (hr : s.hideRef who h (some t) = some r) : h.who = .one ∧ ∃ side i, t = .monster side i := by
  unfold State.hideRef at hr
  dsimp only at hr
  split at hr <;> first | contradiction | (rename_i heq; cases heq; exact ⟨‹_›, _, _, rfl⟩)

/-- 从额外卡组特殊召唤的效果以怪兽为对象的话，是有对象的升阶（`Call.aimed`）；以别的为对象不合法 -/
theorem State.callRef_target {s : State} {who : Side} {f : CardFilter} {k : Call} {t : Target} {r : Option Ref}
    (hr : s.callRef who f k (some t) = some r) : k.aimed = true ∧ ∃ side i, t = .monster side i := by
  unfold State.callRef at hr
  split at hr <;> first | contradiction | skip
  rename_i g side i hg heq
  cases heq
  refine ⟨?_, _, _, rfl⟩
  cases hk : k.rank with
  | none => simp [hk] at hg
  | some x =>
    simp only [hk, Option.map_some, Option.some.injEq] at hg
    simp [Call.aimed, hk, hg]

/-- 叠放、取除素材的效果（`Effect.more`）有对象的话，是以卡为对象的那些（`More.aims`），对象是 1 只怪兽，
或者 2 张卡（`Stack.pairs`），或者两个处理方法不同的对象（`Duo`） -/
theorem State.moreAim_target {s : State} {who : Side} {m : More} {t : Target} {r : Option Ref}
    (hr : s.moreAim who m (some t) = some r) : m.aims = true ∧ ((∃ side i, t = .monster side i) ∨
      (∃ k x y, m = .stack k ∧ k.pairs = true ∧ t = .cards [x, y] ∧ x ∈ s.spots ∧ y ∈ s.spots) ∨
      ∃ d a b x, m = .duo d ∧ t = .duo a b ∧ s.duoAim who d a b = some x) := by
  have hspot : ∀ (z : Spot) {m : Monster}, (s.player z.side).monsters[z.idx]? = some m → z.monster = true →
      z ∈ s.spots := fun z m hm hz => by
    have hi := lt_length_of_getElem? hm
    obtain ⟨side, b, i⟩ := z
    cases side <;> simp_all [State.spots]
  cases m with
  | stack k =>
    simp only [State.moreAim] at hr
    unfold State.stackAim at hr
    dsimp only at hr
    split at hr
    · rename_i g x y hon hwhat heq
      cases heq
      split at hr
      · rename_i m d hm hd
        simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at hr
        obtain ⟨⟨⟨⟨hx, hy⟩, -⟩, -⟩, -⟩ := hr.1
        exact ⟨by simp [More.aims, hon], Or.inr (Or.inl ⟨k, x, y, rfl, by simp [Stack.pairs, hon, hwhat], rfl,
          hspot x hm hx, hspot y hd hy⟩)⟩
      · contradiction
    · contradiction
    · rename_i heq _
      cases heq
      exact ⟨by simp_all [More.aims], Or.inl ⟨_, _, rfl⟩⟩
    · rename_i heq
      cases heq
      exact ⟨by simp_all [More.aims], Or.inl ⟨_, _, rfl⟩⟩
    · contradiction
    · contradiction
  | strip k =>
    simp only [State.moreAim] at hr
    unfold State.stripAim at hr
    split at hr
    · rename_i heq
      cases heq
      exact ⟨by simp_all [More.aims], Or.inl ⟨_, _, rfl⟩⟩
    all_goals contradiction
  | aim f cap =>
    simp only [State.moreAim] at hr
    split at hr
    · rename_i heq
      cases heq
      exact ⟨rfl, Or.inl ⟨_, _, rfl⟩⟩
    · contradiction
  | duo d =>
    simp only [State.moreAim] at hr
    split at hr
    · rename_i heq
      cases heq
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hr
      exact ⟨rfl, Or.inr (Or.inr ⟨d, _, _, x, rfl, rfl, hx⟩)⟩
    · contradiction
  | _ => simp [State.moreAim] at hr

/-- 以复数的卡为对象（`Target.cards`）合法的话，在 `State.multiChoices` 里 -/
theorem State.refFor_cards_mem {s : State} {who : Side} {e : Effect} {xs : List Spot} {r : Option Ref}
    (h : s.refFor who e (some (.cards xs)) = some r) : some (Target.cards xs) ∈ s.multiChoices e := by
  cases e <;> simp only [State.refFor, reduceCtorEq] at h
  case toFaceDown g => obtain ⟨-, -, -, ⟨⟩⟩ := State.hideRef_target h
  case fromExtra f k => obtain ⟨-, -, -, ⟨⟩⟩ := State.callRef_target h
  case more m =>
    obtain ⟨-, ⟨-, -, ⟨⟩⟩ | ⟨k, x, y, rfl, hk, heq, hx, hy⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩⟩ := State.moreAim_target h
    cases heq
    simp only [State.multiChoices, hk, ↓reduceIte, List.mem_map]
    exact ⟨[x, y], mem_seqs_of (by simp [hx, hy]), rfl⟩
  case destroyCards fs up =>
    split at h
    · rename_i ids hids
      obtain ⟨hlen, -, hmem⟩ := State.spotIds_spec hids
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [State.multiChoices, List.mem_flatMap, List.mem_range, List.mem_map, Option.some.injEq,
          Target.cards.injEq]
        refine ⟨xs.length - 1, by omega, xs, ?_, rfl⟩
        have : xs.length - 1 + 1 = xs.length := by omega
        rw [this]
        exact mem_seqs_of hmem
      · contradiction
    · contradiction
  case bounceCards fs up =>
    split at h
    · rename_i ids hids
      obtain ⟨hlen, -, hmem⟩ := State.spotIds_spec hids
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [State.multiChoices, List.mem_flatMap, List.mem_range, List.mem_map, Option.some.injEq,
          Target.cards.injEq]
        refine ⟨xs.length - 1, by omega, xs, ?_, rfl⟩
        have : xs.length - 1 + 1 = xs.length := by omega
        rw [this]
        exact mem_seqs_of hmem
      · contradiction
    · contradiction
  case jam fs hold =>
    split at h
    · rename_i ids hids
      obtain ⟨-, -, hmem⟩ := State.spotIds_spec hids
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [State.multiChoices, List.mem_map, Option.some.injEq, Target.cards.injEq]
        refine ⟨xs, ?_, rfl⟩
        rw [← hc.1.1]
        exact mem_seqs_of hmem
      · contradiction
    · contradiction

/-- `Player.gravesOk` 的编号是墓地里满足条件的卡的一种选法 -/
theorem Player.mem_graveHits {p : Player} {f : Graves} {is : List Nat} (h : p.gravesOk f is = true) :
    is ∈ combos is.length (graveHits f p.grave) := by
  simp only [Player.gravesOk, Bool.and_eq_true] at h
  refine mem_combos_of_sorted (List.pairwise_lt_range.filter _) h.1 fun i hi => ?_
  have hi' := List.all_eq_true.1 h.2 i hi
  cases hc : p.grave[i]? with
  | none => simp [hc] at hi'
  | some c => exact List.mem_filter.2 ⟨List.mem_range.2 (lt_length_of_getElem? hc), hi'⟩

/-- 墓地的卡的选法合法（`Player.gravesOk`、`Graves.sizeOk`、`Graves.sideOk`）的话，在 `State.graveChoices` 里 -/
theorem State.mem_graveChoices {s : State} {who : Side} {g : Graves} {is js : List Nat}
    (h1 : s.me.gravesOk g is = true) (h2 : s.opp.gravesOk g js = true)
    (hsize : g.sizeOk (is.length + js.length) = true) (hside : g.sideOk who is js = true) :
    (is, js) ∈ s.graveChoices g := by
  have hle : is.length + js.length ≤ g.most := by
    have hs := hsize
    simp only [Graves.sizeOk, Bool.and_eq_true] at hs
    have hs := hs.2
    split at hs
    · simpa using hs
    · simp only [beq_iff_eq] at hs
      omega
  have hz : (g.side.isNone || is.length == 0 || js.length == 0) = true := by
    cases hg : g.side with
    | none => rfl
    | some w =>
      simp only [Graves.sideOk, hg, Option.all_some, List.isEmpty_iff] at hside
      split at hside <;> simp [hside]
  simp only [State.graveChoices, List.mem_flatMap, List.mem_range]
  refine ⟨is.length, by omega, js.length, by omega, ?_⟩
  simp only [hsize, hz, Bool.and_self, ↓reduceIte, List.mem_flatMap, List.mem_map]
  exact ⟨is, Player.mem_graveHits h1, js, Player.mem_graveHits h2, rfl⟩

/-- 以墓地的复数的卡为对象（`Target.graves`）合法的话，在 `State.multiChoices` 里 -/
theorem State.refFor_graves_mem {s : State} {who : Side} {e : Effect} {is js : List Nat} {r : Option Ref}
    (h : s.refFor who e (some (.graves is js)) = some r) : some (Target.graves is js) ∈ s.multiChoices e := by
  cases e <;> simp only [State.refFor, reduceCtorEq] at h
  case toFaceDown g => obtain ⟨-, -, -, ⟨⟩⟩ := State.hideRef_target h
  case more m =>
    obtain ⟨-, ⟨-, -, ⟨⟩⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩⟩ := State.moreAim_target h
  case fromExtra f k => obtain ⟨-, -, -, ⟨⟩⟩ := State.callRef_target h
  rename_i g
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, hsize⟩, hside⟩, -⟩ := hc
    exact List.mem_map.2 ⟨(is, js), State.mem_graveChoices h1 h2 hsize hside, rfl⟩
  · contradiction

/-- 一半的对象合法（`State.halfRef`）的话，在 `State.halfChoices` 里（放的位置在 `zs` 里的话） -/
theorem State.halfRef_mem {s : State} {who : Side} {h : Half} {a : Aims} {x : Marks} {zs : List Zone}
    (hx : s.halfRef who h a = some x) (hz : a.zone ∈ zs) : a ∈ s.halfChoices h zs ∧ x.zone = a.zone := by
  unfold State.halfRef at hx
  split at hx
  · rename_i ids hids
    obtain ⟨-, -, hmem⟩ := State.spotIds_spec hids
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx
    · obtain ⟨hc, rfl⟩ := hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨List.mem_flatMap.2 ⟨a.on, ?_, List.mem_flatMap.2 ⟨(a.mine, a.opp), ?_, List.mem_map.2 ⟨a.zone, hz, rfl⟩⟩⟩,
        rfl⟩
      · rw [← hc.1.1.1]
        exact mem_seqs_of hmem
      · have hg := hc.2
        unfold State.halfGraves
        split at hg
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hg
          simp [hg.1, hg.2]
        · simp only [Bool.and_eq_true] at hg
          exact State.mem_graveChoices hg.1.1.1.1 hg.1.1.1.2 hg.1.1.2 hg.1.2
  · contradiction

/-- 放得下的主要怪兽区的位置在 `mainZones` 里 -/
theorem placeOk_mainZones {side : Side} {ms os : List Monster} {link : Bool} {z : Zone}
    (h : placeOk side ms os link false z = true) : z ∈ mainZones := by
  cases z with
  | main => exact List.mem_cons_self
  | col c =>
    simp only [placeOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, List.mem_range.2 h.1.1.1.2, rfl⟩)
  | emz r => simp [placeOk] at h

/-- 两个处理方法不同的对象（`Target.duo`）合法的话，在 `State.multiChoices` 里 -/
theorem State.refFor_duo_mem {s : State} {who : Side} {e : Effect} {a b : Aims} {r : Option Ref}
    (h : s.refFor who e (some (.duo a b)) = some r) : some (Target.duo a b) ∈ s.multiChoices e := by
  cases e <;> simp only [State.refFor, reduceCtorEq] at h
  case toFaceDown g => obtain ⟨-, -, -, ⟨⟩⟩ := State.hideRef_target h
  case fromExtra f k => obtain ⟨-, -, -, ⟨⟩⟩ := State.callRef_target h
  case more m =>
    obtain ⟨-, ⟨-, -, ⟨⟩⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩ | ⟨d, a', b', x, rfl, heq, h⟩⟩ := State.moreAim_target h
    cases heq
    unfold State.duoAim at h
    split at h
    · rename_i x y hx hy
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, hz⟩, -, hs⟩, -⟩ := h
      have h2 : y.zone = b.zone := by
        unfold State.halfRef at hy
        split at hy
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hy
          rw [← hy.2]
        · contradiction
      have h1 : x.zone = a.zone := by
        unfold State.halfRef at hx
        split at hx
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx
          rw [← hx.2]
        · contradiction
      have hb : b.zone ∈ (if d.seat == .free then [.main] else mainZones) := by
        rw [← h2]
        unfold State.seatOk at hs
        cases hd : d.seat <;> simp only [hd] at hs
        · simpa using hs
        · split at hs
          · simp only [Bool.and_eq_true] at hs
            exact placeOk_mainZones hs.2
          · contradiction
        · split at hs
          · obtain ⟨m, -, hm⟩ := (Option.any_eq_true _ _).1 hs
            simp only [Bool.and_eq_true] at hm
            exact placeOk_mainZones hm.2
          · contradiction
      exact List.mem_flatMap.2 ⟨a, (State.halfRef_mem hx (by simp [← h1, hz])).1,
        List.mem_map.2 ⟨b, (State.halfRef_mem hy hb).1, rfl⟩⟩
    · contradiction

/-- 场上第 `i` 只怪兽可以放的位置 `z`，在 `State.takeSpots` 里 -/
theorem State.mem_takeSpots {s : State} {side : Side} {i : Nat} {m : Monster} {z : Zone}
    (hm : (s.player side).monsters[i]? = some m) (hz : m.takeZones.contains z = true) :
    (i, z) ∈ s.takeSpots side := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hm), List.mem_map.2 ⟨z, ?_, rfl⟩⟩
  simpa [hm] using hz

/-- 交换控制权（`Target.swap`）的对象合法的话，在 `State.multiChoices` 里 -/
theorem State.refFor_swap_mem {s : State} {who : Side} {e : Effect} {i j : Nat} {z w : Zone} {r : Option Ref}
    (h : s.refFor who e (some (.swap i z j w)) = some r) : some (Target.swap i z j w) ∈ s.multiChoices e := by
  cases e <;> simp only [State.refFor, reduceCtorEq] at h
  case toFaceDown g => obtain ⟨-, -, -, ⟨⟩⟩ := State.hideRef_target h
  case more m =>
    obtain ⟨-, ⟨-, -, ⟨⟩⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩ | ⟨-, -, -, -, -, ⟨⟩, -⟩⟩ := State.moreAim_target h
  case fromExtra f k => obtain ⟨-, -, -, ⟨⟩⟩ := State.callRef_target h
  rename_i f g up stuck
  obtain ⟨x, h, -⟩ := Option.map_eq_some_iff.1 h
  unfold State.swapRef at h
  split at h
  · rename_i m n hm hn
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    simp only [State.multiChoices, List.mem_flatMap, List.mem_map]
    exact ⟨(i, z), State.mem_takeSpots (side := .mine) hm h.1.1.1.1.1.1.2, (j, w),
      State.mem_takeSpots (side := .opp) hn h.1.1.1.1.1.2, rfl⟩
  · contradiction

/-- 合法的对象（以复数的卡为对象的话在 `State.refFor` 里看范围）在 `State.targetChoices` 或者 `State.multiChoices` 里 -/
theorem State.target_mem_choices {ts : State} {who : Side} {e : Effect} {t : Option Target} {r : Option Ref}
    (hr : ts.rangeFor t = true) (hrf : ts.refFor who e t = some r) : t ∈ ts.targetChoices ++ ts.multiChoices e := by
  cases t with
  | some y =>
    cases y with
    | cards xs => exact List.mem_append_right _ (State.refFor_cards_mem hrf)
    | graves is js => exact List.mem_append_right _ (State.refFor_graves_mem hrf)
    | swap i z j w => exact List.mem_append_right _ (State.refFor_swap_mem hrf)
    | duo a b => exact List.mem_append_right _ (State.refFor_duo_mem hrf)
    | _ => exact List.mem_append_left _ (State.mem_targetChoices (by simpa [State.rangeFor] using hr))
  | none => exact List.mem_append_left _ (State.mem_targetChoices (by simpa [State.rangeFor] using hr))

theorem Card.altEffect_lt {c : Card} {k : Nat} {e : Effect} (h : c.altEffect k = some e) : k < c.alt.length := by
  unfold Card.altEffect at h
  cases hk : c.alt[k]? with
  | none => split at h <;> simp [hk] at h
  | some _ => exact (List.getElem?_eq_some_iff.1 hk).1

/-- 发动的效果是第 1 个（`CardKind.effect?`，对象不变），或者是第 `k + 2` 个（对象是 `Target.inAlt k`） -/
theorem Card.pick_cases {c : Card} {t t' : Option Target} {e : Effect} (h : c.pick t = some (e, t')) :
    (c.kind.effect? = some e ∧ t' = t) ∨ ∃ k, c.altEffect k = some e ∧ t = Target.inAlt k t' := by
  match t, h with
  | some (.alt k), h =>
    simp only [Card.pick, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he', rfl, rfl⟩ := h
    exact Or.inr ⟨k, he', rfl⟩
  | some (.altAt k u), h =>
    simp only [Card.pick, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he', rfl, rfl⟩ := h
    exact Or.inr ⟨k, he', rfl⟩
  | none, h =>
    simp only [Card.pick, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he', rfl, rfl⟩ := h
    exact Or.inl ⟨he', rfl⟩
  | some (.monster ..), h | some (.grave ..), h | some (.spellTrap ..), h | some (.deck ..), h
  | some (.hand ..), h | some (.gy ..), h | some (.fusion ..), h | some (.ritual ..), h | some (.refill ..), h
  | some (.discard ..), h | some (.take ..), h | some (.cards ..), h | some (.many ..), h | some (.banished ..), h
  | some (.graves ..), h | some (.swap ..), h | some (.mats ..), h | some (.duo ..), h =>
    simp only [Card.pick, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he', rfl, rfl⟩ := h
    exact Or.inl ⟨he', rfl⟩

theorem State.mem_altChoices {ts : State} {c : Card} {k : Nat} {e : Effect} {t : Option Target}
    {g : Effect → Effect} (hk : c.altEffect k = some e) (hm : t ∈ ts.targetChoices ++ ts.multiChoices (g e)) :
    Target.inAlt k t ∈ ts.altChoices c g := by
  unfold State.altChoices
  refine List.mem_flatMap.2 ⟨k, List.mem_range.2 (Card.altEffect_lt hk), List.mem_map.2 ⟨t, ?_, rfl⟩⟩
  rw [hk]
  exact hm

theorem State.activateCard_target {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {srcId : Option Nat} (h : s.activateCard fromHand i t d c srcId = some x) :
    t ∈ (s.targetState fromHand i c d).targetChoices ++
      (c.kind.effect?.map fun e => (s.targetState fromHand i c d).multiChoices (s.cardEval fromHand i c d e)).getD [] ++
      (s.targetState fromHand i c d).altChoices c (s.cardEval fromHand i c d) := by
  unfold State.activateCard at h
  split at h
  · contradiction
  · rename_i e t' hp
    split at h
    · rename_i hok
      simp only [State.canActivate, Bool.and_eq_true] at hok
      have hr := hok.1.1.1.1.1.2
      cases hrf : (s.targetState fromHand i c d).refFor s.priority e t' with
      | none => simp [hrf] at h
      | some r =>
        have hm := State.target_mem_choices hr hrf
        obtain ⟨e0, hp0, rfl⟩ := State.pickEval_some hp
        rcases Card.pick_cases hp0 with ⟨he, rfl⟩ | ⟨k, hk, rfl⟩
        · rw [he]
          exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (State.mem_altChoices hk hm)
    · contradiction

/-- 发动的时候能支付代价（发动的卡离开原来的位置之后） -/
theorem State.activateCard_cost {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {srcId : Option Nat} (h : s.activateCard fromHand i t d c srcId = some x) :
    c.kind.cost.ok ((s.player s.priority).leave fromHand i c) d = true := by
  unfold State.activateCard at h
  split at h
  · contradiction
  · split at h
    · rename_i hok
      simp only [State.canActivate, Bool.and_eq_true] at hok
      exact hok.1.1.2
    · contradiction

theorem Player.leave_hand_le (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).hand.length ≤ p.hand.length := by
  unfold Player.leave
  cases fromHand
  · exact Nat.le_refl _
  · simp only [↓reduceIte]
    split <;> exact List.length_eraseIdx_le _ _

/-- 从小到大的编号都在从小到大的列表 `l` 里的话，个数不超过 `l` 的长度 -/
theorem length_le_of_sorted {l ts : List Nat} (hl : l.Pairwise (· < ·)) (hinc : strictlyIncreasing ts = true)
    (h : ∀ x ∈ ts, x ∈ l) : ts.length ≤ l.length := (combos_sublist (mem_combos_of_sorted hl hinc h)).length_le

/-- 从手卡、场上、卡组里选代价（`Cost.pick`）合法的选法都在 `PickCost.choices` 里 -/
theorem PickCost.mem_choices {k : PickCost} {p : Player} {d : List Nat} (h : (Cost.pick k).ok p d = true) :
    d ∈ k.choices p := by
  simp only [Cost.ok, Bool.and_eq_true] at h
  obtain ⟨⟨hinc, hlen⟩, hall⟩ := h
  have hl : ∀ l : List Nat, l.Pairwise (· < ·) → (∀ x ∈ d, x ∈ l) →
      d ∈ (if k.more then (List.range (l.length + 1)).flatMap fun j => combos j l else combos k.n l).filter
        (k.lenOk p) := by
    intro l hp hm
    have h1 := mem_combos_of_sorted hp hinc hm
    refine List.mem_filter.2 ⟨?_, hlen⟩
    split
    · exact List.mem_flatMap.2 ⟨d.length, List.mem_range.2 (Nat.lt_succ_of_le (length_le_of_sorted hp hinc hm)), h1⟩
    · rename_i hmore
      simp only [PickCost.lenOk, hmore, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hlen
      rw [← hlen.1.1]
      exact h1
  unfold PickCost.choices
  refine hl _ (List.pairwise_lt_range.filter _) fun j hj => ?_
  have hok := List.all_eq_true.1 hall j hj
  refine List.mem_filter.2 ⟨List.mem_range.2 ?_, hok⟩
  have key : ∀ {α : Type} (l : List α) (q : α → Bool), (l[j / 4]?).any q = true → j / 4 < l.length := by
    intro α l q hq
    cases hl : l[j / 4]? with
    | none => simp [hl] at hq
    | some x => exact lt_length_of_getElem? hl
  unfold PickCost.okAt at hok
  split at hok
  case h_4 =>
    split at hok
    · have := key _ _ hok
      omega
    · simp only [Bool.and_eq_true] at hok
      have := key _ _ hok.2
      omega
  all_goals
    simp only [Bool.and_eq_true] at hok
    have := key _ _ hok.2
    omega

/-- 取除超量素材的代价的合法选法都列出来了 -/
theorem Cost.mem_detach {k : Nat} {p : Player} {d : List Nat} (h : (Cost.detach k).ok p d = true) :
    d ∈ combos k p.matIdxs := by
  simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hinc, rfl⟩, hall⟩ := h
  exact mem_combos_of_sorted p.matIdxs_sorted hinc fun j hj => Player.mem_matIdxs (List.all_eq_true.1 hall j hj)

theorem Card.mem_discards {c : Card} {p : Player} {d : List Nat} {n m g t : Nat}
    (h : c.kind.cost.ok p d = true) (hn : p.hand.length ≤ n) (hm : p.monsters.length ≤ m)
    (hg : p.grave.length ≤ g) (ht : p.spellTraps.length = t) :
    d ∈ c.discards n m g t ∨ d ∈ c.kind.cost.picks p := by
  by_cases hp : (∃ k, c.kind.cost = .pick k) ∨ ∃ k, c.kind.cost = .detach k
  · rcases hp with ⟨k, hp⟩ | ⟨k, hp⟩ <;> rw [hp] at h ⊢
    · exact Or.inr (PickCost.mem_choices h)
    · exact Or.inr (Cost.mem_detach h)
  refine Or.inl ?_
  unfold Card.discards
  revert h hp
  cases c.kind.cost with
  | pick k => exact fun _ hp => absurd (Or.inl ⟨k, rfl⟩) hp
  | detach k => exact fun _ hp => absurd (Or.inr ⟨k, rfl⟩) hp
  | none => simp [Cost.ok]
  | payLP k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff]
    rintro ⟨rfl, -⟩ -
    simp
  | halfLP => simp [Cost.ok]
  | discard k f | banish k f | bottom k f _ =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩ -
    refine (mem_combos_range hinc (List.all_eq_true.2 fun x hx => ?_)).1
    have := List.all_eq_true.1 hall x hx
    simp only [decide_eq_true_eq] at this ⊢
    omega
  | tribute k f a b =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩ -
    refine (mem_combos_range hinc (List.all_eq_true.2 fun x hx => ?_)).1
    have := List.all_eq_true.1 hall x hx
    simp only [decide_eq_true_eq] at this ⊢
    omega
  | sendST k f u more =>
    simp only [Cost.ok, Bool.and_eq_true]
    rintro ⟨⟨⟨hinc, hlen⟩, hall⟩, -⟩ -
    rw [ht] at hall
    obtain ⟨h1, h2⟩ := mem_combos_range hinc hall
    cases more with
    | true =>
      simp only [↓reduceIte]
      exact List.mem_flatMap.2 ⟨d.length, List.mem_range.2 (by omega), h1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hlen ⊢
      rw [← hlen]
      exact h1
  | banishTop k need | mill k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff]
    rintro ⟨rfl, -⟩ -
    simp
  | banishGY k f need =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩, -⟩ -
    refine (mem_combos_range hinc (List.all_eq_true.2 fun x hx => ?_)).1
    have := List.all_eq_true.1 hall x hx
    simp only [decide_eq_true_eq] at this ⊢
    omega

theorem Player.leave_monsters (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).monsters.length = p.monsters.length := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

theorem State.activateFrom_shape {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} (h : s.activateFrom fromHand i t d = some x) :
    if fromHand then i < (s.player s.priority).hand.length ∧
        (d, t) ∈ (((s.player s.priority).hand[i]?.map fun c => s.activationsOf true i c).getD [])
      else i < (s.player s.priority).spellTraps.length ∧
        (d, t) ∈ (((s.player s.priority).spellTraps[i]?.map fun c => s.activationsOf false i c.card).getD []) := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · rename_i c srcId hsrc
    have hd := Card.mem_discards (State.activateCard_cost h) (Player.leave_hand_le _ _ _ _)
      (Nat.le_of_eq (Player.leave_monsters _ _ _ _)) (Nat.le_refl _) rfl
    have hdt : (d, t) ∈ s.activationsOf fromHand i c :=
      List.mem_flatMap.2 ⟨d, List.mem_append.2 hd, List.mem_map.2 ⟨t, State.activateCard_target h, rfl⟩⟩
    unfold State.source at hsrc
    cases fromHand with
    | true =>
      simp only [↓reduceIte] at hsrc ⊢
      cases hc : (s.player s.priority).hand[i]? with
      | none => simp [hc] at hsrc
      | some c' =>
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
        obtain ⟨rfl, -⟩ := hsrc
        exact ⟨lt_length_of_getElem? hc, by simpa using hdt⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
      cases hc : (s.player s.priority).spellTraps[i]? with
      | none => simp [hc] at hsrc
      | some c' =>
        cases hf : c'.faceUp <;> simp [hc, Option.filter, hf] at hsrc
        obtain ⟨rfl, -⟩ := hsrc
        exact ⟨lt_length_of_getElem? hc, by simpa using hdt⟩

theorem TrigEffect.refFor_untargeted {s : State} {who : Side} {e : TrigEffect} {t : Option Target}
    {r : Option Ref} (he : e.targeted = false) (h : s.refFor who e.toEffect t = some r) : t = none := by
  cases t with
  | none => rfl
  | some x =>
    cases e with
    | setStat z =>
      cases hw : z.who with
      | one f => simp [TrigEffect.targeted, SetStat.targeted, hw] at he
      | _ => cases x <;> simp [TrigEffect.toEffect, State.refFor, hw] at h
    | ward to ws => cases to <;> simp_all [TrigEffect.targeted, TrigEffect.toEffect, State.refFor]
    | bounce f =>
      cases x <;> simp_all [TrigEffect.targeted, TrigEffect.toEffect, State.refFor, FieldFilter.ok] <;>
        split at h <;> contradiction
    | toFaceDown g =>
      have hw := (State.hideRef_target (by simpa only [TrigEffect.toEffect, State.refFor] using h)).1
      simp [TrigEffect.targeted, hw] at he
    | fromExtra f k =>
      have hw := (State.callRef_target (by simpa only [TrigEffect.toEffect, State.refFor] using h)).1
      simp [TrigEffect.targeted, hw] at he
    | more m =>
      have hw := (State.moreAim_target (by simpa only [TrigEffect.toEffect, State.refFor] using h)).1
      simp [TrigEffect.targeted, hw] at he
    | _ => simp_all [TrigEffect.targeted, TrigEffect.toEffect, State.refFor]

theorem IgnEffect.eval_targeted {e : IgnEffect} (he : e.targeted = false) (a o : Nat) :
    (e.eval a o).targeted = false := by
  cases e <;> simp_all [IgnEffect.targeted, IgnEffect.eval, TrigEffect.targeted]

/-- 数值按代价填进去、关系按代价定下来（`Meter`）之后，取不取对象不变 -/
theorem TrigEffect.fill_targeted (e : TrigEffect) (n : Nat) : (e.fill n).targeted = e.targeted := by
  unfold TrigEffect.fill
  split <;> rfl

theorem TrigEffect.fit_targeted (e : TrigEffect) (g : CardFilter → CardFilter) :
    (e.fit g).targeted = e.targeted := by
  unfold TrigEffect.fit
  split <;> rfl

theorem Meter.trig_targeted (z : Meter) (cs : List Paid) (e : TrigEffect) :
    (z.trig cs e).targeted = e.targeted := by
  unfold Meter.trig
  split
  · rfl
  · exact TrigEffect.fit_targeted ..
  · exact TrigEffect.fill_targeted ..

theorem Effect.fill_targeted (e : Effect) (n : Nat) : (e.fill n).targeted = e.targeted := by
  unfold Effect.fill
  split <;> rfl

theorem Effect.fit_targeted (e : Effect) (g : CardFilter → CardFilter) : (e.fit g).targeted = e.targeted := by
  unfold Effect.fit
  split <;> rfl

theorem Meter.apply_targeted (z : Meter) (cs : List Paid) (e : Effect) :
    (z.apply cs e).targeted = e.targeted := by
  unfold Meter.apply
  split
  · rfl
  · exact Effect.fit_targeted ..
  · exact Effect.fill_targeted ..

theorem State.ignEval_targeted (s : State) (m : Monster) {g : IgnAbility} (he : g.effect.targeted = false)
    (ts : List Nat) : (s.ignEval m g ts).targeted = false := by
  unfold State.ignEval IgnAbility.eval
  split
  · exact IgnEffect.eval_targeted he _ _
  · rw [Meter.trig_targeted]
    exact IgnEffect.eval_targeted he _ _

theorem State.quickEval_targeted (s : State) (who : Side) (q : QuickAbility) (ts : List Nat) :
    (s.quickEval who q ts).targeted = q.effect.targeted := by
  unfold State.quickEval
  split
  · rfl
  · exact Meter.apply_targeted ..

theorem Monster.mem_detachChoices {m : Monster} {n : Nat} {ds : List Nat} (h : m.detachOk n ds = true) :
    ds ∈ combos n (List.range m.xyzMats.length) := by
  simp only [Monster.detachOk, Bool.and_eq_true, beq_iff_eq] at h
  have := (mem_combos_range h.1.1 h.1.2).1
  rwa [h.2] at this

theorem State.mem_ignWays {s : State} {i : Nat} {c : IgnCost} {ts : List Nat} {who : Side}
    (h : s.ignTributesOk i c ts who = true) :
    ts ∈ c.choices i (s.player who).monsters.length
      (((s.player who).monsters[i]?.map (·.xyzMats.length)).getD 0) (s.player who).hand.length
      (s.player who).grave.length (·.choices (s.player who)) := by
  cases c with
  | none =>
    simp only [State.ignTributesOk, List.isEmpty_iff] at h
    simp [IgnCost.choices, h]
  | self b b' =>
    simp only [State.ignTributesOk, Bool.and_eq_true, beq_iff_eq] at h
    simp [IgnCost.choices, h.1]
  | pair f =>
    simp only [State.ignTributesOk, Bool.and_eq_true, beq_iff_eq] at h
    simp only [IgnCost.choices, List.mem_filter, beq_iff_eq]
    exact ⟨mem_tributeChoices h.1.1.1.1.1 h.1.1.1.1.2 (by omega), h.1.1.1.2⟩
  | tribute k f b =>
    simp only [State.ignTributesOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [IgnCost.choices, List.mem_filter, beq_iff_eq]
    exact ⟨mem_tributeChoices h.1.1.1.1.1 h.1.1.1.1.2 (by omega), h.1.1.1.2⟩
  | detach k =>
    simp only [State.ignTributesOk] at h
    split at h
    · rename_i m hm
      simp only [hm, Option.map_some, Option.getD_some]
      exact Monster.mem_detachChoices h
    · contradiction
  | discard k f | bottom k f =>
    simp only [State.ignTributesOk, Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hinc, hlen⟩, hall⟩, -⟩ := h
    have := (mem_combos_range hinc hall).1
    simpa only [IgnCost.choices, hlen] using this
  | banish k f =>
    simp only [State.ignTributesOk, Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hinc, hlen⟩, hall⟩, -⟩, -⟩ := h
    have := (mem_combos_range hinc hall).1
    simpa only [IgnCost.choices, hlen] using this
  | payLP k =>
    simp only [State.ignTributesOk, Cost.ok, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [IgnCost.choices, h.1]
  | pick k =>
    simp only [State.ignTributesOk, Bool.and_eq_true] at h
    exact PickCost.mem_choices h.1

/-- 怪兽的效果的代价合法的选法都在 `Player.payWays` 里（`State.mem_ignWays`） -/
theorem State.mem_ignChoices {s : State} {i : Nat} {c : IgnCost} {ts : List Nat} {m : Monster} {who : Side}
    (hm : (s.player who).monsters[i]? = some m) (h : s.ignTributesOk i c ts who = true) :
    ts ∈ (s.player who).payWays i m c := by
  have h1 := State.mem_ignWays h
  simpa only [Player.payWays, hm, Option.map_some, Option.getD_some] using h1

/-- 诱发的效果的代价合法的选法都在 `State.feeWays` 里 -/
theorem State.mem_feeWays {s : State} {q : Pend} {cs : List Nat} (h : s.feeOk q cs = true) :
    cs ∈ s.feeWays q := by
  simp only [State.feeOk, Bool.and_eq_true] at h
  unfold State.feeWays
  dsimp only
  split
  · rename_i hf
    cases hc : q.cost <;> simp only [hc, IgnCost.free, Bool.false_eq_true] at hf h
    simpa [State.ignTributesOk] using h.1
  · exact State.mem_ignWays h.1

theorem State.pendStep_mem {s x : State} {p : Pend} {ps : List Pend} {a : Action}
    (h : s.pendStep p ps a = some x) :
    a ∈ Action.pass :: (List.range (p :: ps).length).flatMap fun k =>
      (((p :: ps)[k]?).map fun q => (s.feeWays q).flatMap fun cs =>
        ((s.payFee q cs).targetChoices ++ (s.payFee q cs).pendChoices q).map fun t =>
          Action.trigger k t cs).getD [] := by
  cases a with
  | pass => exact List.mem_cons_self
  | trigger k t cs =>
    simp only [State.pendStep] at h
    split at h
    · rename_i q hq
      split at h
      · split at h
        · rename_i r hr
          unfold State.trigRef at hr
          split at hr
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (lt_length_of_getElem? hq), ?_⟩)
            rw [hq]
            simp only [Option.map_some, Option.getD_some]
            refine List.mem_flatMap.2 ⟨cs, State.mem_feeWays hok.1.2.1.1, List.mem_map.2 ⟨t, ?_, rfl⟩⟩
            simp only [State.pendChoices]
            by_cases hl : q.lies t = true
            · simp only [Pend.lies, Bool.and_eq_true, beq_iff_eq] at hl
              rw [hl.1, hl.2]
              simp
            · rw [show q.aim t = t by simp [Pend.aim, hl]] at hok hr
              rw [← List.append_assoc]
              exact List.mem_append_left _
                (State.target_mem_choices hok.1.2.2 (Option.filter_eq_some_iff.1 hr).1)
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | _ => simp [State.pendStep] at h

theorem State.ignite_mem {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) : Action.ignite i ts t ∈ s.ignitions := by
  unfold State.ignite at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hg : m.spec.ignition with
    | none => simp [hg] at h
    | some g =>
      rw [hg] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        split at h
        · rename_i hrange
          replace hrange := ((Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hrange).1 : _ ∧ _)).1
          split at h
          · rename_i r hr
            have hi := lt_length_of_getElem? hm
            unfold State.ignitions
            refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
            rw [hm]
            simp only [hg]
            refine List.mem_flatMap.2 ⟨ts, State.mem_ignChoices (who := .mine) hm hok.1.2, ?_⟩
            cases hte : g.effect.targeted with
            | true =>
              simp only [↓reduceIte]
              exact List.mem_map.2 ⟨t, State.target_mem_choices hrange hr, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [TrigEffect.refFor_untargeted (State.ignEval_targeted _ _ hte _) hr]
              exact List.mem_singleton_self _
          · contradiction
        · contradiction
      · contradiction

theorem Effect.refFor_untargeted {s : State} {who : Side} {e : Effect} {t : Option Target}
    {r : Option Ref} (he : e.targeted = false) (h : s.refFor who e t = some r) : t = none := by
  cases t with
  | none => rfl
  | some x =>
    cases e with
    | setStat z =>
      cases hw : z.who with
      | one f => simp [Effect.targeted, SetStat.targeted, hw] at he
      | _ => cases x <;> simp [State.refFor, hw] at h
    | ward w z => cases w <;> simp_all [Effect.targeted, State.refFor]
    | bounce f => cases x <;> simp_all [Effect.targeted, State.refFor, FieldFilter.ok] <;> split at h <;> contradiction
    | toFaceDown g =>
      have hw := (State.hideRef_target (by simpa only [State.refFor] using h)).1
      simp [Effect.targeted, hw] at he
    | fromExtra f k =>
      have hw := (State.callRef_target (by simpa only [State.refFor] using h)).1
      simp [Effect.targeted, hw] at he
    | more m =>
      have hw := (State.moreAim_target (by simpa only [State.refFor] using h)).1
      simp [Effect.targeted, hw] at he
    | _ => simp_all [Effect.targeted, State.refFor]

theorem State.quickEffect_mem {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    i < (s.player s.priority).monsters.length ∧ Action.quick i t ds ∈ s.quicksOf i := by
  unfold State.quickEffect at h
  dsimp only at h
  cases hm : (s.player s.priority).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hq : m.spec.quick with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        split at h
        · rename_i hrange
          replace hrange := ((Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hrange).1 : _ ∧ _)).1
          split at h
          · rename_i r hr
            unfold State.quicksOf
            refine ⟨lt_length_of_getElem? hm, ?_⟩
            rw [hm]
            simp only [hq]
            refine List.mem_flatMap.2 ⟨ds, State.mem_ignChoices hm hok.2.1, ?_⟩
            cases hte : q.effect.targeted with
            | true =>
              simp only [↓reduceIte]
              exact List.mem_map.2 ⟨t, State.target_mem_choices hrange hr, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Effect.refFor_untargeted ((State.quickEval_targeted ..).trans hte) hr]
              exact List.mem_singleton_self _
          · contradiction
        · contradiction
      · contradiction

/-- 合法的代价（`Cost.ok`）都在 `Cost.ways` 里 -/
theorem Cost.mem_ways {c : Cost} {p : Player} {d : List Nat} (h : c.ok p d = true) : d ∈ c.ways p := by
  unfold Cost.ways
  cases c with
  | discard k f | banish k f | bottom k f _ | tribute k f a b =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩ := h
    exact (mem_combos_range hinc hall).1
  | banishGY k f need =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩, -⟩ := h
    exact (mem_combos_range hinc hall).1
  | sendST k f u m =>
    simp only [Cost.ok, Bool.and_eq_true] at h
    exact mem_subsets h.1.1.1 h.1.2
  | pick k => exact PickCost.mem_choices h
  | detach k => exact Cost.mem_detach h
  | none | halfLP => simp_all [Cost.ok]
  | payLP k | banishTop k need | mill k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [h.1]

theorem State.mem_procChoices {s : State} {i : Nat} {c : ProcCost} {cs : List Nat}
    (h : s.procCostOk (s.me.without false i) c cs = true) :
    cs ∈ c.choices (s.me.without false i) s.opp.spellTraps.length := by
  unfold State.procCostOk at h
  unfold ProcCost.choices
  split at h
  · simp
  · rename_i j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.mem_map.2 ⟨j, List.mem_range.2 h.1, rfl⟩
  · rename_i f j
    cases hm : s.me.monsters[j]? with
    | none => simp [hm] at h
    | some m => exact List.mem_map.2 ⟨j, List.mem_range.2 (lt_length_of_getElem? hm), rfl⟩
  · rename_i f j
    cases hm : s.opp.spellTraps[j]? with
    | none => simp [hm] at h
    | some m => exact List.mem_map.2 ⟨j, List.mem_range.2 (lt_length_of_getElem? hm), rfl⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hinc, hlen⟩, hall⟩, -⟩, -⟩ := h
    simp only
    rw [← hlen]
    exact (mem_combos_range hinc hall).1
  · simp only [Bool.and_eq_true] at h
    exact Cost.mem_ways h.1.1
  · contradiction

theorem State.procSummon_mem {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (h : s.procSummon i d cs o = some x) (j : Nat) :
    Action.proc j d cs o ∈ s.procWays o i j ∧ i < s.me.hand.length := by
  unfold State.procSummon at h
  unfold State.procWays
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i spec hk
      split at h
      · rename_i p hp
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          refine ⟨?_, lt_length_of_getElem? hc⟩
          simp only [hk, hp]
          exact List.mem_flatMap.2 ⟨cs, State.mem_procChoices hok.1.1.2, by cases d <;> simp⟩
        · contradiction
      · contradiction
    · contradiction

/-- 能从 `o` 这样特殊召唤的卡有 `MonsterSpec.far` -/
theorem State.procSummon_hasFar {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth} (ho : o ≠ .hand)
    (h : s.procSummon i d cs o = some x) : (s.me.hand[i]?).any Card.hasFar = true := by
  unfold State.procSummon at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i spec hk
      have hf : spec.procAt o ≠ none → spec.far.isSome = true := by
        cases o with
        | hand => exact absurd rfl ho
        | _ => cases hf : spec.far <;> simp [MonsterSpec.procAt, hf]
      cases hp : spec.procAt o with
      | none => simp [hp] at h
      | some p => simpa [Card.hasFar, hk] using hf (by simp [hp])
    · contradiction

theorem State.farWays_mem {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth} {l : List Card} {p : Player}
    (ho : o ≠ .hand) (hp : s.me.fetch o i = some p)
    (hl : (p.hand[s.me.hand.length]?).any Card.hasFar = true → (l[i]?).any Card.hasFar = true)
    (h : ({ s with me := p } : State).procSummon s.me.hand.length d cs o = some x) :
    Action.proc i d cs o ∈ s.farWays o l := by
  have hf := hl (State.procSummon_hasFar ho h)
  have hi : i < l.length := by
    cases hc : l[i]? with
    | none => simp [hc] at hf
    | some c => exact lt_length_of_getElem? hc
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
  simp only [hf, ↓reduceIte, hp]
  exact (State.procSummon_mem h i).1

theorem State.procFrom_mem {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (h : s.procFrom i d cs o = some x) : Action.proc i d cs o ∈ s.procs := by
  unfold State.procFrom at h
  unfold State.procs
  simp only [List.mem_append]
  split at h
  · have := State.procSummon_mem h i
    exact .inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 this.2, this.1⟩)
  · rename_i o ho
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    refine .inr ?_
    have hp' := hp
    unfold Player.fetch at hp'
    split at hp'
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hp'
      exact .inl (State.farWays_mem (by simp) hp (by simp [hc]) h)
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hp'
      exact .inr (.inr (State.farWays_mem (by simp) hp (by simp [hc]) h))
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hp'
      have hc := (Option.filter_eq_some_iff.1 hc).1
      exact .inr (.inl (State.farWays_mem (by simp) hp (by simp [hc, Card.reset, Card.hasFar]) h))
    · contradiction

theorem Cost.mem_graveChoices {c : Cost} {p : Player} {d : List Nat} {n g : Nat} (hg : c.graveOk = true)
    (h : c.ok p d = true) (hn : p.hand.length ≤ n) (hm : p.grave.length ≤ g) :
    d ∈ c.graveChoices n g ∨ d ∈ c.picks p := by
  unfold Cost.graveChoices Cost.picks
  cases c with
  | discard k f | banish k f | bottom k f _ =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩ := h
    refine Or.inl (mem_combos_range hinc (List.all_eq_true.2 fun x hx => ?_)).1
    have := List.all_eq_true.1 hall x hx
    simp only [decide_eq_true_eq] at this ⊢
    omega
  | tribute k f a b => simp [Cost.graveOk] at hg
  | sendST k f u m => simp [Cost.graveOk] at hg
  | pick k => exact Or.inr (PickCost.mem_choices h)
  | detach k => simp [Cost.graveOk] at hg
  | banishGY k f need =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩, -⟩ := h
    refine Or.inl (mem_combos_range hinc (List.all_eq_true.2 fun x hx => ?_)).1
    have := List.all_eq_true.1 hall x hx
    simp only [decide_eq_true_eq] at this ⊢
    omega
  | none => simp_all [Cost.ok]
  | payLP k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [h.1]
  | halfLP => simp_all [Cost.ok]
  | banishTop k need | mill k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [h.1]

/-- 墓地的效果的对象（`State.graveRef`）都在候选里；效果处理的是这张卡自己的话（`GraveFx.me`）不选 -/
theorem State.graveRef_mem_choices {ts : State} {who : Side} {c : Card} {g : GraveFx} {t : Option Target}
    {r : Option Ref} (hr : ts.rangeFor t = true) (hrf : ts.graveRef who c g t = some r) :
    t ∈ ts.targetChoices ++ ts.multiChoices g.effect := by
  unfold State.graveRef at hrf
  split at hrf
  · split at hrf
    · split at hrf
      · exact State.target_mem_choices hr hrf
      · contradiction
    · split at hrf
      · rename_i ht
        obtain rfl := Option.isNone_iff_eq_none.1 ht
        exact List.mem_append_left _ (State.mem_targetChoices (by simpa [State.rangeFor] using hr))
      · contradiction
  · exact State.target_mem_choices hr hrf

/-- 墓地的效果的发动都在 `State.graveActs` 里 -/
theorem State.activateGrave_mem {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) : Action.activateGrave i t d ∈ s.graveActs := by
  unfold State.activateGrave at h
  cases hc : (s.player s.priority).grave[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hg : c.graveAbility with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      split at h
      · rename_i hok
        simp only [State.graveOk, Bool.and_eq_true] at hok
        cases hr : (s.gravePaid i c g d).graveRef s.priority c g t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · rename_i hrange
            replace hrange := (Bool.and_eq_true _ _ ▸ hrange).1
            unfold State.graveActs
            refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), ?_⟩
            simp only [hc, hg]
            refine List.mem_flatMap.2 ⟨d, List.mem_append.2 (Cost.mem_graveChoices
              (p := (s.player s.priority).fromGrave i c g) hok.1.2 hok.2 (Nat.le_refl _) (List.length_eraseIdx_le _ _)),
              List.mem_map.2 ⟨t, State.graveRef_mem_choices hrange hr, rfl⟩⟩
          · contradiction
      · contradiction

theorem Cost.mem_fieldChoices {c : Cost} {p : Player} {d : List Nat} (hf : c.fieldOk = true)
    (h : c.ok p d = true) :
    d ∈ c.fieldChoices p.hand.length p.monsters.length p.grave.length ∨ d ∈ c.picks p := by
  unfold Cost.fieldChoices Cost.picks
  cases c with
  | discard k f | banish k f | bottom k f _ | tribute k f a b =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩ := h
    exact Or.inl (mem_combos_range hinc hall).1
  | banishGY k f need =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hinc, rfl⟩, hall⟩, -⟩, -⟩ := h
    exact Or.inl (mem_combos_range hinc hall).1
  | sendST k f u m => simp [Cost.fieldOk] at hf
  | pick k => exact Or.inr (PickCost.mem_choices h)
  | detach k => simp [Cost.fieldOk] at hf
  | none | halfLP => simp_all [Cost.ok]
  | payLP k | banishTop k need | mill k =>
    simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [h.1]

/-- 场上的魔法陷阱卡自己的效果的发动都在 `State.fieldActs` 里 -/
theorem State.activateField_mem {s x : State} {i k : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateField i k t d = some x) : Action.activateField i k t d ∈ s.fieldActs := by
  unfold State.activateField at h
  cases hc : (s.player s.priority).spellTraps[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hf : c.card.fieldAll[k]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h
      split at h
      · rename_i hok
        simp only [State.fieldOk, Bool.and_eq_true] at hok
        cases hr : (s.fieldPaid i k f d).refFor s.priority f.effect t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · rename_i hrange
            replace hrange := (Bool.and_eq_true _ _ ▸ hrange).1
            unfold State.fieldActs
            refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), ?_⟩
            simp only [hc]
            refine List.mem_flatMap.2 ⟨k, List.mem_range.2 (lt_length_of_getElem? hf), ?_⟩
            simp only [hf]
            exact List.mem_flatMap.2 ⟨d, List.mem_append.2 (Cost.mem_fieldChoices hok.1.2 hok.2),
              List.mem_map.2 ⟨t, State.target_mem_choices hrange hr, rfl⟩⟩
          · contradiction
      · contradiction

/-- 把自己特殊召唤的效果的发动都在 `State.riseActs` 里 -/
theorem State.rise_mem {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.rise g i t d = some x) : Action.rise g i t d ∈ s.riseActs g := by
  unfold State.rise at h
  cases hc : s.me.riserCard g i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    split at h
    · rename_i spec hk
      cases hr : spec.rise with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        split at h
        · rename_i hok
          simp only [State.riseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
          cases hx : (s.risePaid g i c r d).refFor .mine r.effect t with
          | none => simp [hx] at h
          | some y =>
            simp only [hx] at h
            split at h
            · rename_i hrange
              simp only [Bool.and_eq_true] at hrange
              unfold State.riseActs
              have hi : i < (if g then s.me.grave else s.me.hand).length := by
                cases g <;> exact lt_length_of_getElem? hc
              refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
              simp only [hc, hk, hr]
              exact List.mem_flatMap.2 ⟨d, Cost.mem_ways hok.2,
                List.mem_map.2 ⟨t, State.target_mem_choices hrange.1.1 hx, rfl⟩⟩
            · contradiction
        · contradiction
    · contradiction

theorem State.turnAction_mem {s x : State} {a : Action} (h : s.turnAction a = some x) :
    a ∈ s.turnCandidates := by
  unfold State.turnCandidates
  by_cases hri : ∃ g i t d, a = .rise g i t d
  · obtain ⟨g, i, t, d, rfl⟩ := hri
    have hm := State.rise_mem (show s.rise g i t d = some x from h)
    refine List.mem_append_right _ ?_
    cases g
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ hm
  refine List.mem_append_left _ ?_
  by_cases hag : ∃ i, a = .again i
  · obtain ⟨i, rfl⟩ := hag
    exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (State.again_shape h), rfl⟩)
  refine List.mem_append_left _ ?_
  by_cases hpr : ∃ i d cs o, a = .proc i d cs o
  · obtain ⟨i, d, cs, o, rfl⟩ := hpr
    exact List.mem_append_right _ (State.procFrom_mem h)
  refine List.mem_append_left _ ?_
  by_cases hsc : ∃ i, a = .scale i
  · obtain ⟨i, rfl⟩ := hsc
    refine List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 ?_, rfl⟩)
    simp only [State.turnAction, State.activateScale] at h
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c => exact lt_length_of_getElem? hc
  refine List.mem_append_left _ ?_
  by_cases hpe : ∃ hs up, a = .pendulum hs up
  · obtain ⟨hs, up, rfl⟩ := hpe
    obtain ⟨hr, hp, hinc, hall, hup⟩ := State.pendulum_shape h
    refine List.mem_append_right _ ?_
    unfold State.pendulums
    simp only [hr, hp, Bool.not_false, Bool.and_self, ↓reduceIte]
    refine List.mem_flatMap.2 ⟨_, mem_subsets hinc hall, List.mem_flatMap.2 ⟨hs, mem_posChoices hs, ?_⟩⟩
    refine List.mem_map.2 ⟨up, ?_, rfl⟩
    rcases hup with rfl | ⟨j, d, z, rfl, hj, hz⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
        List.mem_flatMap.2 ⟨z, hz, by cases d <;> simp⟩⟩)
  refine List.mem_append_left _ ?_
  by_cases hex : ∃ i ts d z, a = .extraSummon i ts d z
  · obtain ⟨i, ts, d, z, rfl⟩ := hex
    obtain ⟨hi, hinc, hall, hz⟩ := State.extraSummon_shape h
    refine List.mem_append_right _ ?_
    unfold State.extraSummons
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨ts, mem_subsets hinc hall,
      List.mem_flatMap.2 ⟨z, hz, by cases d <;> simp⟩⟩⟩
  refine List.mem_append_left _ ?_
  by_cases hig : ∃ i ts t, a = .ignite i ts t
  · obtain ⟨i, ts, t, rfl⟩ := hig
    exact List.mem_append_right _ (State.ignite_mem h)
  refine List.mem_append_left _ ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  cases a with
  | summon i ts =>
    obtain ⟨hi, hts⟩ := State.normalSummon_shape h
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, ts, hts, Or.inl rfl⟩))
  | set i ts =>
    obtain ⟨hi, hts⟩ := State.normalSummon_shape h
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, ts, hts, Or.inr rfl⟩))
  | changePosition i => exact Or.inl (Or.inr ⟨i, State.changePosition_shape h, rfl⟩)
  | again i => exact absurd ⟨i, rfl⟩ hag
  | toBattle => exact Or.inr (Or.inl rfl)
  | toMain2 => exact Or.inr (Or.inr rfl)
  | attack i t => exact Or.inl (Or.inl (Or.inl (State.mem_attacks (State.attack_shape h))))
  | activate i t d => simp [State.turnAction] at h
  | activateSet i t d => simp [State.turnAction] at h
  | pass => simp [State.turnAction] at h
  | trigger k t => simp [State.turnAction] at h
  | choose t => simp [State.turnAction] at h
  | quick i t ds => simp [State.turnAction] at h
  | activateGrave i t d => simp [State.turnAction] at h
  | activateField i k t d => simp [State.turnAction] at h
  | ignite i ts t => exact absurd ⟨i, ts, t, rfl⟩ hig
  | extraSummon i ts d z => exact absurd ⟨i, ts, d, z, rfl⟩ hex
  | pendulum hs up => exact absurd ⟨hs, up, rfl⟩ hpe
  | scale i => exact absurd ⟨i, rfl⟩ hsc
  | proc i d cs o => exact absurd ⟨i, d, cs, o, rfl⟩ hpr
  | rise g i t d => exact absurd ⟨g, i, t, d, rfl⟩ hri

theorem State.stepCore_nil {s : State} (hr : s.resolving = none) (h : s.pending = []) (a : Action) :
    s.stepCore a = s.stepPrio a := by
  simp [State.stepCore, hr, h]

/-- 必发的诱发即时效果只是让一些动作不合法：合法的动作照样是 `stepMain` 里的动作 -/
theorem State.stepPrio_main {s x : State} {a : Action} (h : s.stepPrio a = some x) : s.stepMain a = some x := by
  unfold State.stepPrio at h
  split at h
  · contradiction
  · exact h

theorem State.stepCore_main {s x : State} {a : Action} (hr : s.resolving = none) (hp : s.pending = [])
    (h : s.stepCore a = some x) : s.stepMain a = some x := by
  rw [State.stepCore_nil hr hp] at h
  exact State.stepPrio_main h

/-- 必须发动必发的诱发即时效果的时候，有一种发动它的方法是合法的 -/
theorem State.mustQuick_spec {s : State} (h : s.mustQuick = true) :
    ∃ i t ds x, s.forcedAt i = true ∧ s.quickEffect i t ds = some x := by
  unfold State.mustQuick at h
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hf, hi⟩ := hi
  split at hi
  · split at hi
    · obtain ⟨ds, -, hds⟩ := List.any_eq_true.mp hi
      obtain ⟨t, -, ht⟩ := List.any_eq_true.mp hds
      cases hq : s.quickEffect i t ds with
      | none => simp [hq] at ht
      | some x => exact ⟨i, t, ds, x, hf, hq⟩
    · contradiction
  · contradiction

theorem State.stepCore_cons {s : State} {p : Pend} {ps : List Pend} (hr : s.resolving = none)
    (h : s.pending = p :: ps) (a : Action) : s.stepCore a = s.pendStep p ps a := by
  simp [State.stepCore, hr, h]

/-- 主要阶段结束的时候发动效果（`State.mainEnd`）：局面不变，或者回到主要阶段 1、对方用掉 1 次 `Player.effectsLeft` -/
theorem State.mainEnd_cases (s : State) (b : Bool) : s.mainEnd b = s ∨
    (b = true ∧ s.window = some .battleStart ∧ s.priority = .opp ∧ s.passes = 0 ∧ s.chain = [] ∧
      0 < s.opp.effectsLeft ∧
      s.mainEnd b = { s with phase := .main1, window := some .activation, opp := s.opp.spend 1 }) := by
  unfold State.mainEnd
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact Or.inr ⟨h1, h2, h3, h4, h5, h6, rfl⟩
  · exact Or.inl rfl

/-- `State.mainEnd` 不改变谁有优先权、手卡和场上的怪兽 -/
theorem State.mainEnd_player (s : State) (b : Bool) (w : Side) : (s.mainEnd b).priority = s.priority ∧
    ((s.mainEnd b).player w).hand = (s.player w).hand ∧
    ((s.mainEnd b).player w).monsters = (s.player w).monsters := by
  rcases s.mainEnd_cases b with h | ⟨-, -, -, -, -, -, h⟩ <;> rw [h]
  · exact ⟨rfl, rfl, rfl⟩
  · cases w <;> exact ⟨rfl, rfl, rfl⟩

/-- 任何一方能合法执行的任何动作都在候选列表里（枚举没有遗漏） -/
theorem State.mem_candidates {s s' : State} {a : Action} (h : s.step a = some s') :
    a ∈ s.candidates := by
  obtain ⟨s', hc, -⟩ := State.step_core h
  unfold State.candidates
  cases hr : s.resolving with
  | some neg =>
    simp only [State.stepCore, hr] at hc
    cases a with
    | choose t => exact State.chooseStep_mem hc
    | _ => contradiction
  | none =>
  simp only
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at hc
    exact State.pendStep_mem hc
  | nil =>
  replace hc := State.stepCore_main hr hp hc
  cases a with
  | pass => exact List.mem_cons_self
  | activate i t d =>
    have hi := State.activateFrom_shape (show (s.handNow i).activateFrom true i t d = some s' from hc)
    obtain ⟨hp, hh, -⟩ := s.mainEnd_player ((s.player s.priority).hand[i]?.any (·.inMain)) s.priority
    simp only [↓reduceIte] at hi
    rw [show (s.handNow i).priority = s.priority from hp,
      show ((s.handNow i).player s.priority).hand = (s.player s.priority).hand from hh] at hi
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi.1, List.mem_map.2 ⟨(d, t), hi.2, rfl⟩⟩))))))
  | activateSet i t d =>
    have hi := State.activateFrom_shape (show s.activateFrom false i t d = some s' from hc)
    simp only [Bool.false_eq_true, ↓reduceIte] at hi
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi.1, List.mem_map.2 ⟨(d, t), hi.2, rfl⟩⟩))))))
  | quick i t ds =>
    have hi := State.quickEffect_mem (show (s.quickNow i).quickEffect i t ds = some s' from hc)
    obtain ⟨hp, -, hm⟩ := s.mainEnd_player
      ((s.player s.priority).monsters[i]?.any fun m => m.spec.quick.any (·.inMain)) s.priority
    rw [show (s.quickNow i).priority = s.priority from hp,
      show ((s.quickNow i).player s.priority).monsters = (s.player s.priority).monsters from hm] at hi
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi.1, hi.2⟩)))))
  | activateGrave i t d =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (State.activateGrave_mem (show s.activateGrave i t d = some s' from hc)))))
  | activateField i k t d =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (State.activateField_mem (show s.activateField i k t d = some s' from hc))))
  | trigger k t => simp [State.stepMain] at hc
  | choose t => simp [State.stepMain] at hc
  | attack i t =>
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    simp only [State.stepMain] at hc
    split at hc
    · rename_i hw
      simp only [hw, ↓reduceIte]
      exact State.mem_attacks (State.reattack_shape hc)
    · rename_i hw
      split at hc
      · rename_i hopen
        simp only [hw, hopen, ↓reduceIte, Bool.false_eq_true]
        exact State.turnAction_mem (a := .attack i t) hc
      · contradiction
  | _ =>
    simp only [State.stepMain] at hc
    split at hc
    · rename_i hopen
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      have hw : (s.window == some Event.replay) = false := by
        have := (Bool.and_eq_true _ _ ▸ hopen : _ ∧ _).1
        cases hx : s.window <;> simp_all [State.isOpen]
      simp only [hw, hopen, ↓reduceIte, Bool.false_eq_true]
      exact State.turnAction_mem hc
    · contradiction

/-! ## 博弈 -/

/-- **回合玩家能赢**（无论对手怎么应对）：

* 对手的基本分已经是 0（自己的不是）；
* 或者轮到回合玩家行动（`State.actor`：有优先权，或者要处理自己诱发的效果），并且有一个动作，之后能赢；
* 或者轮到对手行动（在响应窗口里），决斗还没结束，并且对手的每一个合法动作之后都能赢。 -/
inductive State.Wins : State → Prop
  | win {s : State} : s.wins = true → State.Wins s
  | mine {s s' : State} {a : Action} :
      s.actor = .mine → s.step a = some s' → State.Wins s' → State.Wins s
  | opp {s : State} :
      s.actor = .opp → s.window.isSome = true → s.gameOver = false →
      (∀ a s', s.step a = some s' → State.Wins s') → State.Wins s

/-- 执行动作 `a`，然后用 `f` 判断；`a` 不合法时返回 `dflt` -/
def State.after (s : State) (dflt : Bool) (f : State → Bool) (a : Action) : Bool :=
  match s.step a with
  | none => dflt
  | some s' => f s'

/-- 深度不超过 `n` 的博弈树搜索：回合玩家的结点取「存在」，对手的结点取「任意」 -/
def State.solve : Nat → State → Bool
  | 0, s => s.wins
  | n + 1, s =>
    s.wins || (!s.gameOver &&
      match s.actor with
      | .mine => s.candidates.any (s.after false (State.solve n))
      | .opp => s.window.isSome && s.candidates.all (s.after true (State.solve n)))

/-! ## 可靠性 -/

/-- **可靠性**：搜索说能赢，就真的能赢 -/
theorem State.solve_sound : ∀ (n : Nat) (s : State), s.solve n = true → s.Wins := by
  intro n
  induction n with
  | zero => intro s h; exact .win h
  | succ n ih =>
    intro s h
    simp only [State.solve, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with hw | ⟨hgo, h⟩
    · exact .win hw
    · cases hp : s.actor with
      | mine =>
        rw [hp] at h
        simp only [List.any_eq_true] at h
        obtain ⟨a, _, ha⟩ := h
        unfold State.after at ha
        split at ha
        · contradiction
        · rename_i s' hs
          exact .mine hp hs (ih s' ha)
      | opp =>
        rw [hp] at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        refine .opp hp h.1 hgo ?_
        intro a s' hs
        have ha := h.2 a (State.mem_candidates hs)
        simp only [State.after, hs] at ha
        exact ih s' ha

/-! ## 单调性 -/

theorem State.solve_succ : ∀ (n : Nat) (s : State), s.solve n = true → s.solve (n + 1) = true := by
  intro n
  induction n with
  | zero =>
    intro s h
    simp only [State.solve] at h ⊢
    simp [h]
  | succ n ih =>
    intro s h
    simp only [State.solve, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    rcases h with hw | ⟨hgo, h⟩
    · exact Or.inl hw
    · refine Or.inr ⟨hgo, ?_⟩
      cases hp : s.actor with
      | mine =>
        rw [hp] at h
        simp only [List.any_eq_true] at h ⊢
        obtain ⟨a, hmem, ha⟩ := h
        refine ⟨a, hmem, ?_⟩
        unfold State.after at ha ⊢
        split at ha
        · contradiction
        · rename_i s' hs
          simp only
          exact ih s' ha
      | opp =>
        rw [hp] at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
        refine ⟨h.1, fun a hmem => ?_⟩
        have ha := h.2 a hmem
        unfold State.after at ha ⊢
        split at ha
        · rename_i hs
          simp only
        · rename_i s' hs
          simp only
          exact ih s' ha

/-- **单调性**：深度加大，「能赢」的结论不变 -/
theorem State.solve_mono {n m : Nat} {s : State} (hnm : n ≤ m) (h : s.solve n = true) :
    s.solve m = true := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this
    exact h
  | succ m ih =>
    by_cases hn : n = m + 1
    · subst hn
      exact h
    · exact State.solve_succ m s (ih (by omega))

end YuGiOh

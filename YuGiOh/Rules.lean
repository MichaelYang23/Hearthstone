import YuGiOh.Basic

/-!
# 游戏王：规则（操作语义）

`State.step s a`：现在有优先权的一方在局面 `s` 下执行动作 `a`。动作不合法时返回 `none`。
决斗已经结束（有一方基本分为 0）时，任何动作都不合法。

一回合的流程：

* **开放状态**（`window = none`）：回合玩家可以通常召唤、盖放、改变表示形式、发动卡、进入下一阶段、宣言攻击；
* 通常召唤和反转召唤成功、宣言攻击、进入战斗阶段、伤害计算前，以及在开放状态下发动卡，都会打开一个
  **响应窗口**（`window`）。窗口里有优先权的一方可以发动卡（加入连锁），也可以放弃（`pass`）；
  有人发动之后优先权交给另一方；双方连续放弃两次，连锁从最后加入的开始结算，窗口关闭；
* 宣言攻击之后：攻击宣言的窗口关闭时，攻击还能继续的话打开伤害计算前的窗口，这个窗口关闭时进行伤害计算。
-/

namespace YuGiOh

/-! ## 离场 -/

/-- 送去墓地，或者除外 -/
def Player.put (p : Player) (banish : Bool) (cs : List Card) : Player :=
  if banish then { p with banished := p.banished ++ cs } else { p with grave := p.grave ++ cs }

/-- 把 `side` 一方控制的这些怪兽送去墓地（`banish` 为真时除外）：持有者是自己的进自己的墓地，
对手持有的（`foreign`）进对方的墓地。 -/
def State.toGrave (s : State) (side : Side) (ms : List Monster) (banish : Bool) : State :=
  let own := (ms.filter (fun m => !m.foreign)).map Monster.toCard
  let other := (ms.filter (fun m => m.foreign)).map Monster.toCard
  (s.modifyPlayer side fun p => p.put banish own).modifyPlayer side.other fun p => p.put banish other

/-- `side` 一方满足 `pred` 的怪兽全部离场（破坏，或者 `banish` 为真时除外） -/
def State.removeMonsters (s : State) (side : Side) (pred : Monster → Bool) (banish : Bool := false) :
    State :=
  let ms := (s.player side).monsters
  (s.modifyPlayer side fun p => { p with monsters := p.monsters.filter (fun m => !pred m) }).toGrave
    side (ms.filter pred) banish

/-- `side` 一方魔法与陷阱区里满足 `pred` 的卡全部离场 -/
def State.removeSpellTraps (s : State) (side : Side) (pred : SetCard → Bool) (banish : Bool := false) :
    State :=
  s.modifyPlayer side fun p =>
    { p with spellTraps := p.spellTraps.filter (fun c => !pred c) }.put banish
      ((p.spellTraps.filter pred).map SetCard.card)

/-- 改变 `side` 一方编号为 `id` 的怪兽 -/
def State.updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster) : State :=
  s.modifyPlayer side fun p => { p with monsters := p.monsters.map fun m => if m.id == id then f m else m }

/-- 受到 `n` 点伤害（基本分最低为 0） -/
def Player.damage (p : Player) (n : Nat) : Player := { p with lp := p.lp - n }

def Player.heal (p : Player) (n : Nat) : Player := { p with lp := p.lp + n }

/-- 从卡组抽 `n` 张（卡组不够就抽完为止） -/
def Player.draw (p : Player) (n : Nat) : Player :=
  { p with hand := p.hand ++ p.deck.take n, deck := p.deck.drop n }

/-! ## 效果处理 -/

/-- `who` 一方的效果结算。`r` 是发动时记住的对象；对象已经不在了的话，对它的处理不进行。
（「无效发动」在 `State.resolveLink` 里处理。） -/
def State.resolve (s : State) (who : Side) (e : Effect) (r : Option Ref) : State :=
  let foe := who.other
  match e, r with
  | .draw n, _ => s.modifyPlayer who (·.draw n)
  | .gainLP n, _ => s.modifyPlayer who (·.heal n)
  | .damage a b, _ => (s.modifyPlayer foe (·.damage a)).modifyPlayer who (·.damage b)
  | .destroyMonsters mine opp, _ =>
    let s := if mine then s.removeMonsters who (fun _ => true) else s
    if opp then s.removeMonsters foe (fun _ => true) else s
  | .pump n, some (.monster id) =>
    let f := fun (m : Monster) => if m.faceUp then { m with atkBonus := m.atkBonus + n } else m
    (s.updateMonster .mine id f).updateMonster .opp id f
  | .toFaceDown, some (.monster id) =>
    -- 变成里侧表示时，之前受到的效果（比如攻击力上升）都消失了
    let f := fun (m : Monster) => if m.faceUp then { m with pos := .faceDown, atkBonus := 0 } else m
    (s.updateMonster .mine id f).updateMonster .opp id f
  | .toAttack, some (.monster id) =>
    s.updateMonster foe id fun m => { m with pos := .attack }
  | .reborn, some (.grave side i c) =>
    match (s.player side).grave[i]?, c.kind with
    | some c', .monster spec =>
      if c' == c && decide ((s.player who).monsters.length < maxMonsters) then
        let m : Monster := { id := s.nextId, name := c.name, spec, summoned := true,
                             foreign := side != who }
        { (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).modifyPlayer who
            fun p => { p with monsters := p.monsters ++ [m] } with nextId := s.nextId + 1 }
      else s
    | _, _ => s
  | .destroySpellTraps mine opp, _ =>
    let s := if mine then s.removeSpellTraps who (fun _ => true) else s
    if opp then s.removeSpellTraps foe (fun _ => true) else s
  | .removeSpellTrap banish, some (.spellTrap id) =>
    (s.removeSpellTraps .mine (·.id == id) banish).removeSpellTraps .opp (·.id == id) banish
  | .massRemoval attackPos banish, _ =>
    s.removeMonsters foe (fun m => (m.pos == .attack) == attackPos) banish
  | .removeAttacker banish burn, some (.monster id) =>
    match (s.player foe).monster? id with
    | some _ => (s.removeMonsters foe (·.id == id) banish).modifyPlayer foe (·.damage burn)
    | none => s
  | .negateAttack endBattle reward, some (.monster id) =>
    match s.battle with
    | some b =>
      if b.attacker == id then
        let atk := (((s.player foe).monster? id).map Monster.atk).getD 0
        let s := { s with battle := none, phase := if endBattle then .main2 else s.phase }
        match reward with
        | .none => s
        | .damage => s.modifyPlayer foe (·.damage atk)
        | .heal => s.modifyPlayer who (·.heal atk)
      else s
    | none => s
  | .destroySummoned, some (.monster id) => s.removeMonsters foe (·.id == id)
  | .noAttacks, _ => s.modifyPlayer foe fun p => { p with cannotAttack := true }
  | .waboku, _ => s.modifyPlayer who fun p => { p with noBattleDamage := true, battleProtected := true }
  | .noBattleDamage, _ =>
    match s.battle with
    | some b => { s with battle := some { b with noDamage := true } }
    | none => s
  | _, _ => s

/-! ## 连锁的结算 -/

/-- 一环结算完：发动的卡送去墓地 -/
def State.finishLink (s : State) (l : Link) : State :=
  match l.card with
  | some c => s.modifyPlayer l.who fun p => { p with grave := p.grave ++ [c] }
  | none => s

/-- 结算连锁的第 `pos` 环 `l`。`neg` 是已经被无效的各环。返回结算后的局面和被无效的各环。
决斗已经结束（有一方基本分为 0）的话，不再结算效果。 -/
def State.resolveLink (s : State) (neg : List Nat) (pos : Nat) (l : Link) : State × List Nat :=
  if s.gameOver || pos ∈ neg then (s.finishLink l, neg)
  else
    match l.effect, l.ref with
    | .negateActivation bribe, some (.link k victim) =>
      let s := if bribe then s.modifyPlayer victim (·.draw 1) else s
      (s.finishLink l, k :: neg)
    | e, r => ((s.resolve l.who e r).finishLink l, neg)

/-- 从最后加入的一环开始结算连锁 -/
def State.resolveChain (s : State) (neg : List Nat) : List Link → State
  | [] => s
  | l :: ls =>
    let r := s.resolveLink neg ls.length l
    r.1.resolveChain r.2 ls

/-! ## 战斗 -/

/-- 攻击还能继续吗：攻击的怪兽还在、还是攻击表示，攻击对象还在；直接攻击的话，对方场上还是没有怪兽，
或者这只怪兽能直接攻击 -/
def State.attackValid (s : State) (b : Attack) : Bool :=
  match s.me.monster? b.attacker with
  | some a =>
    a.pos == .attack &&
      match b.target with
      | some t => (s.opp.monster? t).isSome
      | none => s.opp.monsters.isEmpty || a.spec.directAttack
  | none => false

/-- `side` 一方受到 `n` 点战斗伤害（栗子球、和睦的使者可以让它变成 0） -/
def State.hurt (s : State) (side : Side) (b : Attack) (n : Nat) : State :=
  if (side == .opp && b.noDamage) || (s.player side).noBattleDamage then s
  else s.modifyPlayer side (·.damage n)

/-- `side` 一方编号为 `id` 的怪兽被战斗破坏（和睦的使者可以保护它） -/
def State.battleDestroy (s : State) (side : Side) (id : Nat) : State :=
  if (s.player side).battleProtected then s else s.removeMonsters side (·.id == id)

/-- 自己的怪兽 `a` 和对方的怪兽 `d` 战斗：伤害计算和破坏 -/
def State.fight (s : State) (b : Attack) (a d : Monster) : State :=
  match d.pos with
  | .attack =>
    if d.atk < a.atk then (s.battleDestroy .opp d.id).hurt .opp b (a.atk - d.atk)
    else if a.atk < d.atk then (s.battleDestroy .mine a.id).hurt .mine b (d.atk - a.atk)
    else if a.atk == 0 then s
    else (s.battleDestroy .opp d.id).battleDestroy .mine a.id
  | _ =>
    -- 守备表示：里侧的先翻成表侧
    let s := s.updateMonster .opp d.id fun m => { m with pos := .defense }
    if d.dfn < a.atk then
      let s := s.battleDestroy .opp d.id
      if a.spec.piercing then s.hurt .opp b (a.atk - d.dfn) else s
    else if a.atk < d.dfn then s.hurt .mine b (d.dfn - a.atk)
    else s

/-- 伤害计算 -/
def State.damageCalc (s : State) (b : Attack) : State :=
  match s.me.monster? b.attacker with
  | some a =>
    match b.target with
    | none => s.hurt .opp b a.atk
    | some t =>
      match s.opp.monster? t with
      | some d => s.fight b a d
      | none => s
  | none => s

/-! ## 响应窗口 -/

/-- 打开一个响应窗口，回合玩家先得到优先权 -/
def State.openWindow (s : State) (ev : Event) : State :=
  { s with window := some ev, priority := .mine, passes := 0 }

/-- 双方都放弃了：结算连锁，关闭窗口，然后继续进行中的攻击 -/
def State.closeWindow (s : State) : State :=
  let s := { s.resolveChain [] s.chain with chain := [], window := none, priority := .mine, passes := 0 }
  match s.battle with
  | none => s
  | some b =>
    -- 决斗已经结束的话，攻击也不再继续
    if s.gameOver then { s with battle := none } else
    match b.step with
    | .declared =>
      if s.attackValid b then { s with battle := some { b with step := .damageCalc }, window := some .damageCalc }
      else { s with battle := none }
    | .damageCalc => { s.damageCalc b with battle := none }

/-- 放弃这次优先权。第二次连续放弃时结算连锁、关闭窗口。开放状态下不能放弃。 -/
def State.pass (s : State) : Option State :=
  match s.window with
  | none => none
  | some _ =>
    if s.passes == 0 then some { s with priority := s.priority.other, passes := 1 }
    else some s.closeWindow

/-! ## 发动 -/

/-- 卡的咒文速度：通常魔法 1，速攻魔法、通常陷阱、手坑 2，反击陷阱 3 -/
def CardKind.speed : CardKind → Nat
  | .monster _ => 2
  | .spell quick _ _ => if quick then 2 else 1
  | .trap counter _ _ _ => if counter then 3 else 2

/-- 发动时结算的效果（没有手坑效果的怪兽卡不能发动） -/
def CardKind.effect? : CardKind → Option Effect
  | .monster spec => spec.handTrap.map (·.2)
  | .spell _ e _ => some e
  | .trap _ _ e _ => some e

def CardKind.cost : CardKind → Cost
  | .monster _ => .none
  | .spell _ _ c => c
  | .trap _ _ _ c => c

def CardKind.isTrap : CardKind → Bool
  | .trap .. => true
  | _ => false

/-- 连锁上最后一环的速度（没有连锁时是 0） -/
def State.topSpeed (s : State) : Nat :=
  match s.chain with
  | l :: _ => l.speed
  | [] => 0

/-- `who` 现在满足 `tr` 这个时点吗 -/
def State.triggerOk (s : State) (who : Side) : Trigger → Bool
  | .free => s.window != some .damageCalc
  | .attack direct =>
    s.window == some .attackDeclared && who == .opp &&
      match s.battle with
      | some b => !direct || b.target.isNone
      | none => false
  | .summon minAtk =>
    who == .opp &&
      match s.window with
      | some (.summoned id _) =>
        match s.me.monster? id with
        | some m => m.faceUp && decide (minAtk ≤ m.atk)
        | none => false
      | _ => false
  | .damageCalc => s.window == some .damageCalc && who == .opp
  | .trapActivated =>
    match s.chain with
    | l :: _ => l.isTrap
    | [] => false
  | .oppSpellTrap =>
    match s.chain with
    | l :: _ => l.who != who && l.card.isSome
    | [] => false

/-- `who` 现在能从手卡（`fromHand`）或者魔法与陷阱区发动这种卡吗（不考虑速度、代价和对象） -/
def State.timingOk (s : State) (who : Side) (fromHand : Bool) : CardKind → Bool
  | .monster spec =>
    fromHand && s.window.isSome &&
      match spec.handTrap with
      | some (tr, _) => s.triggerOk who tr
      | none => false
  | .spell quick _ _ =>
    if quick then (!fromHand || who == .mine) && s.triggerOk who .free
    else who == .mine && s.isOpen && s.isMain
  | .trap _ tr _ _ => !fromHand && s.triggerOk who tr

/-- 动作里的对象在范围里 -/
def State.targetInRange (s : State) : Option Target → Bool
  | none => true
  | some (.monster side i) => decide (i < (s.player side).monsters.length)
  | some (.grave side i) => decide (i < (s.player side).grave.length)
  | some (.spellTrap side i) => decide (i < (s.player side).spellTraps.length)

/-- 攻击的怪兽（对方是 `who` 的对手） -/
def State.attackerRef (s : State) (who : Side) : Option (Option Ref) :=
  match s.battle with
  | some b => if ((s.player who.other).monster? b.attacker).isSome then some (some (.monster b.attacker)) else none
  | none => none

/-- `who` 发动效果 `e`、以 `t` 为对象合法吗（包括「卡组不够抽」「没有可以破坏的卡」这类发动条件）。
合法的话返回要记住的对象。 -/
def State.refFor (s : State) (who : Side) : Effect → Option Target → Option (Option Ref)
  | .draw n, none => if n ≤ (s.player who).deck.length then some none else none
  | .gainLP _, none => some none
  | .damage _ _, none => some none
  | .destroyMonsters mine opp, none =>
    if (mine && !(s.player who).monsters.isEmpty) || (opp && !(s.player who.other).monsters.isEmpty)
    then some none else none
  | .pump _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if m.faceUp then some (some (.monster m.id)) else none
    | none => none
  | .toFaceDown, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if m.faceUp then some (some (.monster m.id)) else none
    | none => none
  | .toAttack, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if side == who.other && m.pos != .attack then some (some (.monster m.id)) else none
    | none => none
  | .reborn, some (.grave side i) =>
    match (s.player side).grave[i]? with
    | some c =>
      if c.isMonster && decide ((s.player who).monsters.length < maxMonsters) then
        some (some (.grave side i c))
      else none
    | none => none
  | .destroySpellTraps mine opp, none =>
    if (mine && !(s.player who).spellTraps.isEmpty) || (opp && !(s.player who.other).spellTraps.isEmpty)
    then some none else none
  | .removeSpellTrap _, some (.spellTrap side i) =>
    match (s.player side).spellTraps[i]? with
    | some c => some (some (.spellTrap c.id))
    | none => none
  | .massRemoval _ _, none => some none
  | .removeAttacker _ _, none => s.attackerRef who
  | .negateAttack _ _, none => s.attackerRef who
  | .destroySummoned, none =>
    match s.window with
    | some (.summoned id _) => some (some (.monster id))
    | _ => none
  | .noAttacks, none => some none
  | .waboku, none => some none
  | .noBattleDamage, none => some none
  | .negateActivation _, none =>
    match s.chain with
    | l :: _ => some (some (.link (s.chain.length - 1) l.who))
    | [] => none
  | _, _ => none

/-- 能支付代价吗 -/
def Cost.ok (c : Cost) (p : Player) : Bool :=
  match c with
  | .none => true
  | .payLP n => decide (n ≤ p.lp)

def Cost.pay (c : Cost) (p : Player) : Player :=
  match c with
  | .none => p
  | .payLP n => p.damage n

/-- 发动的卡离开原来的位置，支付代价；手坑作为代价丢弃，送去墓地 -/
def Player.payFor (p : Player) (fromHand : Bool) (i : Nat) (c : Card) : Player :=
  let p := c.kind.cost.pay p
  if fromHand then
    let p := { p with hand := p.hand.eraseIdx i }
    if c.isMonster then { p with grave := p.grave ++ [c] } else p
  else { p with spellTraps := p.spellTraps.eraseIdx i }

/-- 有优先权的一方现在能发动卡 `c` 吗（对象的范围、时点、咒文速度、代价；对象是否合适见 `State.refFor`）。
开放状态下只有回合玩家能发动。 -/
def State.canActivate (s : State) (fromHand : Bool) (c : Card) (t : Option Target) : Bool :=
  (s.window.isSome || s.priority == .mine) && s.targetInRange t &&
    s.timingOk s.priority fromHand c.kind && decide (s.topSpeed ≤ c.kind.speed) &&
    c.kind.cost.ok (s.player s.priority)

/-- 有优先权的一方发动卡 `c`，效果 `e`，对象 `r`：卡离开原来的位置、支付代价，加入连锁；
没有窗口的话打开一个；优先权交给另一方。 -/
def State.pushLink (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref) :
    State :=
  let who := s.priority
  let link : Link := { who, card := if c.isMonster then none else some c, effect := e,
                       speed := c.kind.speed, isTrap := c.kind.isTrap, ref := r }
  { s.modifyPlayer who (·.payFor fromHand i c) with
    chain := link :: s.chain, window := some (s.window.getD .activation), priority := who.other,
    passes := 0 }

/-- 发动卡 `c`（第 `i` 张手卡，或者魔法与陷阱区里编号为 `srcId` 的卡），对象是 `t` -/
def State.activateCard (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) (c : Card)
    (srcId : Option Nat) : Option State :=
  match c.kind.effect? with
  | none => none
  | some e =>
    if s.canActivate fromHand c t then
      match s.refFor s.priority e t with
      | none => none
      | some r =>
        -- 盖放的卡发动之后就不在魔法与陷阱区了，不能以自己为对象
        if r.isSome && r == srcId.map Ref.spellTrap then none
        else some (s.pushLink fromHand i c e r)
    else none

/-- 有优先权的一方的第 `i` 张手卡（`fromHand`），或者魔法与陷阱区里的第 `i` 张卡和它的编号 -/
def State.source (s : State) (fromHand : Bool) (i : Nat) : Option (Card × Option Nat) :=
  let p := s.player s.priority
  if fromHand then p.hand[i]?.map fun c => (c, none)
  else p.spellTraps[i]?.map fun c => (c.card, some c.id)

/-- 有优先权的一方发动第 `i` 张手卡（`fromHand`）或者魔法与陷阱区里的第 `i` 张卡，对象是 `t` -/
def State.activateFrom (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) : Option State :=
  match s.source fromHand i with
  | none => none
  | some (c, srcId) => s.activateCard fromHand i t c srcId

/-! ## 通常召唤和盖放 -/

/-- 解放的选择合法：编号从小到大、都在怪兽区里、数量正好、召唤之后怪兽区放得下 -/
def State.tributeOk (s : State) (level : Nat) (ts : List Nat) : Bool :=
  strictlyIncreasing ts && ts.all (· < s.me.monsters.length) && ts.length == tributesFor level &&
    decide (s.me.monsters.length - ts.length < maxMonsters)

/-- 通常召唤（`pos = .attack`）或盖放（`pos = .faceDown`）第 `i` 张手卡，解放 `ts`。
通常召唤成功之后打开响应窗口（落穴）；盖放不是召唤，不打开。 -/
def State.normalSummon (s : State) (i : Nat) (ts : List Nat) (pos : Position) : Option State :=
  if s.isMain && !s.me.normalSummoned then
    match s.me.hand[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        if s.tributeOk spec.level ts then
          let tributes := pickIdxs ts s.me.monsters
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true }
          let s2 := s1.toGrave .mine tributes false
          let s3 := { s2.modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++
                [{ id := s.nextId, name := c.name, spec, pos, summoned := true }] }
            with nextId := s.nextId + 1 }
          some (if pos == .attack then s3.openWindow (.summoned s.nextId false) else s3)
        else none
      | _ => none
    | none => none
  else none

/-! ## 改变表示形式 -/

def Position.flip : Position → Position
  | .attack => .defense
  | .defense => .attack
  | .faceDown => .attack

/-- 改变自己第 `i` 只怪兽的表示形式：攻击 ↔ 守备，里侧守备表示的翻成攻击表示（反转召唤，打开响应窗口）。
只能在主要阶段；这回合召唤、盖放、特殊召唤的怪兽，已经改变过表示形式的怪兽，攻击过的怪兽都不行。 -/
def State.changePosition (s : State) (i : Nat) : Option State :=
  match s.me.monsters[i]? with
  | some m =>
    if s.isMain && !m.summoned && !m.posChanged && m.attacks == 0 then
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt (fun m => { m with pos := m.pos.flip, posChanged := true })
                   p.monsters i }
      some (if m.pos == .faceDown then s1.openWindow (.summoned m.id true) else s1)
    else none
  | none => none

/-! ## 宣言攻击 -/

/-- 自己第 `i` 只怪兽攻击对方第 `t` 只怪兽（`none` 是直接攻击）。
只能在战斗阶段；攻击的怪兽必须是表侧攻击表示，这回合的攻击次数还没用完；不能被「不能宣言攻击」的效果限制。
对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击。宣言之后打开响应窗口，伤害计算在之后进行。 -/
def State.attack (s : State) (i : Nat) (t : Option Nat) : Option State :=
  if s.phase == .battle && !s.me.cannotAttack then
    match s.me.monsters[i]? with
    | some a =>
      if a.pos == .attack && a.attacks < a.spec.maxAttacks then
        let target : Option (Option Nat) :=
          match t with
          | none => if s.opp.monsters.isEmpty || a.spec.directAttack then some none else none
          | some j => s.opp.monsters[j]?.map fun d => some d.id
        match target with
        | some tgt =>
          let s1 := s.modifyPlayer .mine fun p =>
            { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }
          some ({ s1 with battle := some { attacker := a.id, target := tgt } }.openWindow .attackDeclared)
        | none => none
      else none
    | none => none
  else none

/-! ## 一步 -/

/-- 回合玩家在开放状态下的动作 -/
def State.turnAction (s : State) : Action → Option State
  | .summon i ts => s.normalSummon i ts .attack
  | .set i ts => s.normalSummon i ts .faceDown
  | .changePosition i => s.changePosition i
  | .toBattle =>
    if s.phase == .main1 && !s.firstTurn then some ({ s with phase := .battle }.openWindow .battleStart)
    else none
  | .toMain2 => if s.phase == .battle then some { s with phase := .main2 } else none
  | .attack i t => s.attack i t
  | _ => none

def State.stepCore (s : State) : Action → Option State
  | .pass => s.pass
  | .activate i t => s.activateFrom true i t
  | .activateSet i t => s.activateFrom false i t
  | a => if s.isOpen && s.priority == .mine then s.turnAction a else none

/-- 执行一个动作。决斗已经结束时不能再做任何事。 -/
def State.step (s : State) (a : Action) : Option State :=
  if s.gameOver then none else s.stepCore a

/-- 依次执行一串动作（双方的动作按优先权交替出现在里面） -/
def State.run (s : State) : List Action → Option State
  | [] => some s
  | a :: as =>
    match s.step a with
    | none => none
    | some s' => s'.run as

end YuGiOh

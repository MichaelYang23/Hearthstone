import YuGiOh.Basic

/-!
# 游戏王：规则（操作语义）

`State.step s a`：在局面 `s` 下执行动作 `a`。动作不合法时返回 `none`。
决斗已经结束（有一方基本分为 0）时，任何动作都不合法。
-/

namespace YuGiOh

/-! ## 送去墓地与破坏 -/

/-- 把 `side` 一方控制的这些怪兽送去墓地：自己持有的进这一方的墓地，
对手持有的（`foreign`）进对方的墓地。 -/
def State.toGrave (s : State) (side : Side) (ms : List Monster) : State :=
  let own := (ms.filter (fun m => !m.foreign)).map Monster.toCard
  let other := (ms.filter (fun m => m.foreign)).map Monster.toCard
  (s.modifyPlayer side fun p => { p with grave := p.grave ++ own }).modifyPlayer side.other
    fun p => { p with grave := p.grave ++ other }

/-- 破坏 `side` 一方的第 `i` 只怪兽 -/
def State.destroyAt (s : State) (side : Side) (i : Nat) : State :=
  match (s.player side).monsters[i]? with
  | none => s
  | some m =>
    (s.modifyPlayer side fun p => { p with monsters := p.monsters.eraseIdx i }).toGrave side [m]

/-- 破坏 `side` 一方的全部怪兽 -/
def State.destroyAll (s : State) (side : Side) : State :=
  (s.modifyPlayer side fun p => { p with monsters := [] }).toGrave side (s.player side).monsters

/-- 受到 `n` 点伤害（基本分最低为 0） -/
def Player.damage (p : Player) (n : Nat) : Player := { p with lp := p.lp - n }

/-! ## 魔法卡 -/

/-- `side` 一方第 `i` 只怪兽是表侧表示 -/
def State.faceUpAt (s : State) (side : Side) (i : Nat) : Bool :=
  match (s.player side).monsters[i]? with
  | some m => m.pos != .faceDown
  | none => false

/-- 这个效果能以 `t` 为对象发动吗（包括「卡组不够抽」「没有可以破坏的怪兽」这类发动条件） -/
def State.targetOk (s : State) : Effect → Option Target → Bool
  | .draw n, none => decide (n ≤ s.me.deck.length)
  | .gainLP _, none => true
  | .damage _ _, none => true
  | .destroyMonsters mine opp, none =>
    (mine && !s.me.monsters.isEmpty) || (opp && !s.opp.monsters.isEmpty)
  | .pump _, some (.monster side i) => s.faceUpAt side i
  | .toFaceDown, some (.monster side i) => s.faceUpAt side i
  | .toAttack, some (.monster .opp i) =>
    match s.opp.monsters[i]? with
    | some m => m.pos != .attack
    | none => false
  | .reborn, some (.grave side i) =>
    (match (s.player side).grave[i]? with
     | some c => c.isMonster
     | none => false) && decide (s.me.monsters.length < maxMonsters)
  | _, _ => false

/-- 效果处理 -/
def State.resolve (s : State) : Effect → Option Target → State
  | .draw n, _ =>
    s.modifyPlayer .mine fun p => { p with hand := p.hand ++ p.deck.take n, deck := p.deck.drop n }
  | .gainLP n, _ => s.modifyPlayer .mine fun p => { p with lp := p.lp + n }
  | .damage toOpp toMe, _ => { s with opp := s.opp.damage toOpp, me := s.me.damage toMe }
  | .destroyMonsters mine opp, _ =>
    let s := if mine then s.destroyAll .mine else s
    if opp then s.destroyAll .opp else s
  | .pump n, some (.monster side i) =>
    s.modifyPlayer side fun p =>
      { p with monsters := updateAt (fun m => { m with atkBonus := m.atkBonus + n }) p.monsters i }
  | .toFaceDown, some (.monster side i) =>
    -- 变成里侧表示时，之前受到的效果（比如攻击力上升）都消失了
    s.modifyPlayer side fun p =>
      { p with monsters := updateAt (fun m => { m with pos := .faceDown, atkBonus := 0 }) p.monsters i }
  | .toAttack, some (.monster side i) =>
    s.modifyPlayer side fun p =>
      { p with monsters := updateAt (fun m => { m with pos := .attack }) p.monsters i }
  | .reborn, some (.grave side i) =>
    match (s.player side).grave[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).modifyPlayer .mine
          fun p => { p with monsters := p.monsters ++
            [{ name := c.name, spec, summoned := true, foreign := side == .opp }] }
      | .spell _ _ => s
    | none => s
  | _, _ => s

/-- 发动第 `i` 张手卡。通常魔法只能在主要阶段发动，速攻魔法在战斗阶段也能发动。
发动的魔法卡离开手卡，效果处理之后送去墓地。 -/
def State.activate (s : State) (i : Nat) (t : Option Target) : Option State :=
  match s.me.hand[i]? with
  | some c =>
    match c.kind with
    | .spell quick e =>
      if (s.isMain || (quick && s.phase == .battle)) && s.targetOk e t then
        let s := s.modifyPlayer .mine fun p => { p with hand := p.hand.eraseIdx i }
        let s := s.resolve e t
        some (s.modifyPlayer .mine fun p => { p with grave := p.grave ++ [c] })
      else none
    | .monster _ => none
  | none => none

/-! ## 通常召唤和盖放 -/

/-- 解放的选择合法：编号从小到大、都在怪兽区里、数量正好、召唤之后怪兽区放得下 -/
def State.tributeOk (s : State) (level : Nat) (ts : List Nat) : Bool :=
  strictlyIncreasing ts && ts.all (· < s.me.monsters.length) && ts.length == tributesFor level &&
    decide (s.me.monsters.length - ts.length < maxMonsters)

/-- 通常召唤（`pos = .attack`）或盖放（`pos = .faceDown`）第 `i` 张手卡，解放 `ts` -/
def State.normalSummon (s : State) (i : Nat) (ts : List Nat) (pos : Position) : Option State :=
  if s.isMain && !s.me.normalSummoned then
    match s.me.hand[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        if s.tributeOk spec.level ts then
          let tributes := pickIdxs ts s.me.monsters
          let s := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true }
          let s := s.toGrave .mine tributes
          some (s.modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++ [{ name := c.name, spec, pos, summoned := true }] })
        else none
      | .spell _ _ => none
    | none => none
  else none

/-! ## 改变表示形式 -/

def Position.flip : Position → Position
  | .attack => .defense
  | .defense => .attack
  | .faceDown => .attack

/-- 改变自己第 `i` 只怪兽的表示形式：攻击 ↔ 守备，里侧守备表示的翻成攻击表示（反转召唤）。
只能在主要阶段；这回合召唤、盖放、特殊召唤的怪兽，已经改变过表示形式的怪兽，攻击过的怪兽都不行。 -/
def State.changePosition (s : State) (i : Nat) : Option State :=
  match s.me.monsters[i]? with
  | some m =>
    if s.isMain && !m.summoned && !m.posChanged && m.attacks == 0 then
      some (s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt (fun m => { m with pos := m.pos.flip, posChanged := true })
                   p.monsters i })
    else none
  | none => none

/-! ## 战斗 -/

/-- 自己第 `i` 只怪兽 `a` 攻击对方第 `j` 只怪兽 `d`：伤害计算和破坏 -/
def State.battle (s : State) (i j : Nat) (a d : Monster) : State :=
  match d.pos with
  | .attack =>
    if d.atk < a.atk then
      let s := s.destroyAt .opp j
      { s with opp := s.opp.damage (a.atk - d.atk) }
    else if a.atk < d.atk then
      let s := s.destroyAt .mine i
      { s with me := s.me.damage (d.atk - a.atk) }
    else if a.atk == 0 then s
    else (s.destroyAt .opp j).destroyAt .mine i
  | _ =>
    -- 守备表示：里侧的先翻成表侧
    let s := s.modifyPlayer .opp fun p =>
      { p with monsters := updateAt (fun m => { m with pos := .defense }) p.monsters j }
    if d.dfn < a.atk then
      let s := s.destroyAt .opp j
      if a.spec.piercing then { s with opp := s.opp.damage (a.atk - d.dfn) } else s
    else if a.atk < d.dfn then { s with me := s.me.damage (d.dfn - a.atk) }
    else s

/-- 自己第 `i` 只怪兽攻击对方第 `t` 只怪兽（`none` 是直接攻击）。
只能在战斗阶段；攻击的怪兽必须是表侧攻击表示，这回合的攻击次数还没用完。
对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击。 -/
def State.attack (s : State) (i : Nat) (t : Option Nat) : Option State :=
  if s.phase == .battle then
    match s.me.monsters[i]? with
    | some a =>
      if a.pos == .attack && a.attacks < a.spec.maxAttacks then
        let s := s.modifyPlayer .mine fun p =>
          { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }
        match t with
        | none =>
          if s.opp.monsters.isEmpty || a.spec.directAttack then
            some { s with opp := s.opp.damage a.atk }
          else none
        | some j =>
          match s.opp.monsters[j]? with
          | some d => some (s.battle i j a d)
          | none => none
      else none
    | none => none
  else none

/-! ## 一步 -/

def State.stepCore (s : State) : Action → Option State
  | .summon i ts => s.normalSummon i ts .attack
  | .set i ts => s.normalSummon i ts .faceDown
  | .activate i t => s.activate i t
  | .changePosition i => s.changePosition i
  | .toBattle => if s.phase == .main1 && !s.firstTurn then some { s with phase := .battle } else none
  | .toMain2 => if s.phase == .battle then some { s with phase := .main2 } else none
  | .attack i t => s.attack i t

/-- 执行一个动作。决斗已经结束时不能再做任何事。 -/
def State.step (s : State) (a : Action) : Option State :=
  if s.gameOver then none else s.stepCore a

/-- 依次执行一串动作 -/
def State.run (s : State) : List Action → Option State
  | [] => some s
  | a :: as =>
    match s.step a with
    | none => none
    | some s' => s'.run as

/-- 斩杀：这串动作都合法，执行完之后对手的基本分是 0，自己的不是 -/
def State.isLethal (s : State) (as : List Action) : Bool :=
  match s.run as with
  | some t => t.wins
  | none => false

end YuGiOh

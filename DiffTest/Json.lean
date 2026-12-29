import Lean.Data.Json
import YuGiOh.Solver

/-!
# 差分测试：把局面和动作写成 JSON

只写比较时要看的部分（`scripts/difftest/README.md`）：双方的基本分、各区域的卡（卡名）、怪兽的表示形式和
现在的攻击力守备力、连锁、诱发了的效果、窗口，以及现在行动的一方的所有合法动作。
-/

namespace YuGiOh.DiffTest

open Lean (Json)

/-- 数、字符串、真假值、列表写成 JSON -/
private def js {α : Type} [Lean.ToJson α] (x : α) : Json := Lean.ToJson.toJson x

def Side.toJson : Side → Json
  | .mine => "mine"
  | .opp => "opp"

def Position.toJson : Position → Json
  | .attack => "attack"
  | .defense => "defense"
  | .faceDown => "faceDown"

def Zone.toJson : Zone → Json
  | .main => "main"
  | .col c => Json.mkObj [("col", js c)]
  | .emz r => Json.mkObj [("emz", js r)]

def Phase.toJson : Phase → Json
  | .main1 => "main1"
  | .battle => "battle"
  | .main2 => "main2"

def AttackStep.toJson : AttackStep → Json
  | .declared => "declared"
  | .started => "started"
  | .opened => "opened"
  | .damageCalc => "damageCalc"
  | .battled => "battled"
  | .ended => "ended"

def Event.toJson : Event → Json
  | .activation => "activation"
  | .summoned _ flip => if flip then "flipSummoned" else "summoned"
  | .attackDeclared => "attackDeclared"
  | .replay => "replay"
  | .replayed _ => "replayed"
  | .battleStart => "battleStart"
  | .damageStep => "damageStep"
  | .damageCalc => "damageCalc"
  | .special _ => "special"
  | .trigger d => if d then "triggerDamageStep" else "trigger"
  | .battleDestroyed _ => "battleDestroyed"
  | .summoning _ kind _ _ =>
    match kind with
    | .normal | .again => "summoning"
    | .flip => "flipSummoning"
    | .special .. => "spSummoning"

def nats (l : List Nat) : Json := js l

/-- 两个对象处理方法不同的效果（`Target.duo`）选的一半 -/
def Aims.toJson (a : Aims) : Json :=
  Json.mkObj [("spots", Json.arr (a.on.map fun x =>
      Json.mkObj [("side", Side.toJson x.side), ("monster", js x.monster), ("idx", js x.idx)]).toArray),
    ("mine", nats a.mine), ("opp", nats a.opp), ("zone", Zone.toJson a.zone)]

def Target.toJson : Target → Json
  | .monster side i => Json.mkObj [("kind", "monster"), ("side", Side.toJson side), ("idx", js i)]
  | .grave side i z => Json.mkObj [("kind", "grave"), ("side", Side.toJson side), ("idx", js i),
      ("zone", Zone.toJson z)]
  | .spellTrap side i => Json.mkObj [("kind", "spellTrap"), ("side", Side.toJson side), ("idx", js i)]
  | .deck i d => Json.mkObj [("kind", "deck"), ("idx", js i), ("defense", js d)]
  | .hand i d => Json.mkObj [("kind", "hand"), ("idx", js i), ("defense", js d)]
  | .gy i d => Json.mkObj [("kind", "gy"), ("idx", js i), ("defense", js d)]
  | .fusion i h f d z xs => Json.mkObj [("kind", "fusion"), ("idx", js i), ("hand", nats h), ("field", nats f),
      ("more", nats xs), ("defense", js d), ("zone", Zone.toJson z)]
  | .ritual i h f d x xs => Json.mkObj [("kind", "ritual"), ("idx", js i), ("hand", nats h), ("field", nats f),
      ("defense", js d), ("src", js (match x with
        | .hand => "hand" | .grave => "grave" | .deck => "deck" | .banished => "banished" | _ => "other")),
      ("more", nats xs)]
  | .refill gs us => Json.mkObj [("kind", "refill"), ("gy", nats gs), ("ups", nats us)]
  | .discard hs => Json.mkObj [("kind", "discard"), ("hand", nats hs)]
  | .take side i z => Json.mkObj [("kind", "take"), ("side", Side.toJson side), ("idx", js i),
      ("zone", Zone.toJson z)]
  | .cards xs => Json.mkObj [("kind", "cards"), ("spots", Json.arr (xs.map fun x =>
      Json.mkObj [("side", Side.toJson x.side), ("monster", js x.monster), ("idx", js x.idx)]).toArray)]
  | .alt k => Json.mkObj [("kind", "alt"), ("mode", js (k + 1))]
  | .altAt k t => Json.mkObj [("kind", "altAt"), ("mode", js (k + 1)), ("target", Target.toJson t)]
  | .many ps => Json.mkObj [("kind", "many"), ("picks", Json.arr (ps.map fun (i, d) =>
      Json.mkObj [("idx", js i), ("defense", js d)]).toArray)]
  | .banished side i z => Json.mkObj [("kind", "banished"), ("side", Side.toJson side), ("idx", js i),
      ("zone", Zone.toJson z)]
  | .graves gs hs => Json.mkObj [("kind", "graves"), ("mine", nats gs), ("opp", nats hs)]
  | .swap i z j w => Json.mkObj [("kind", "swap"), ("mine", js i), ("mineZone", Zone.toJson z), ("opp", js j),
      ("oppZone", Zone.toJson w)]
  -- 超量素材（`matIdx`：第 `k % 7` 只怪兽的第 `k / 7` 个）和接受它的自己的怪兽
  | .mats gs hs to => Json.mkObj [("kind", "mats"), ("mine", nats gs), ("opp", nats hs),
      ("to", match to with | some i => js i | none => Json.null)]
  | .duo a b => Json.mkObj [("kind", "duo"), ("halves", Json.arr #[Aims.toJson a, Aims.toJson b])]

/-- 「从以下效果选择 1 个发动」（`Card.alt`）：发动的是第几个效果（`Target.alt k`、`Target.altAt k t` 是 `k + 1`，
别的是 0）和那个效果的对象 -/
def Target.split : Option Target → Nat × Option Target
  | some (.alt k) => (k + 1, none)
  | some (.altAt k t) => (k + 1, some t)
  | t => (0, t)

def optTarget : Option Target → Json
  | some t => Target.toJson t
  | none => Json.null

def Action.toJson (a : Action) : Json :=
  let base := fun (kind : String) (fields : List (String × Json)) =>
    Json.mkObj (("kind", js kind) :: ("repr", js (toString (repr a))) :: fields)
  match a with
  | .summon i ts => base "summon" [("idx", js i), ("tributes", nats ts)]
  | .set i ts => base "set" [("idx", js i), ("tributes", nats ts)]
  | .activate i t d => base "activate" [("idx", js i), ("target", optTarget t), ("discard", nats d)]
  | .activateSet i t d => base "activateSet" [("idx", js i), ("target", optTarget t), ("discard", nats d)]
  | .changePosition i => base "changePosition" [("idx", js i)]
  | .again i => base "again" [("idx", js i)]
  | .toBattle => base "toBattle" []
  | .toMain2 => base "toMain2" []
  | .attack i t => base "attack" [("idx", js i), ("target", match t with | some j => js j | none => Json.null)]
  | .pass => base "pass" []
  -- 守备表示特殊召唤自己（`Pend.lies`）：没有对象，表示形式在结算时回答（`Link.toJson` 的 `"rise"`）
  | .trigger i (some (.alt _)) cs => base "trigger" [("idx", js i), ("target", Json.null), ("defense", js true),
      ("cost", nats cs)]
  | .trigger i t cs => base "trigger" [("idx", js i), ("target", optTarget t), ("cost", nats cs)]
  | .choose t => base "choose" [("target", optTarget t)]
  | .ignite i ts t => base "ignite" [("idx", js i), ("tributes", nats ts), ("target", optTarget t)]
  | .quick i t ms => base "quick" [("idx", js i), ("target", optTarget t), ("mats", nats ms)]
  | .activateGrave i t d => base "activateGrave" [("idx", js i), ("target", optTarget t), ("cost", nats d)]
  | .extraSummon i ms d z => base "extraSummon" [("idx", js i), ("mats", nats ms), ("defense", js d),
      ("zone", Zone.toJson z)]
  | .pendulum hs up => base "pendulum" [("hand", Json.arr (hs.map fun (i, d) =>
        Json.mkObj [("idx", js i), ("defense", js d)]).toArray),
      ("up", match up with
        | some (j, d, z) => Json.mkObj [("idx", js j), ("defense", js d), ("zone", Zone.toJson z)]
        | none => Json.null)]
  | .scale i => base "scale" [("idx", js i)]
  | .proc i d cs o => base "proc" [("idx", js i), ("defense", js d), ("cost", nats cs), ("src", js (match o with
      | .deck => "deck" | .grave => "grave" | .extra => "extra" | _ => "hand"))]
  | .rise g i t d => base "rise" [("grave", js g), ("idx", js i), ("target", optTarget t), ("cost", nats d)]
  | .activateField i k t d => base "activateField" [("idx", js i), ("k", js k), ("target", optTarget t),
      ("cost", nats d)]

/-- 手卡、墓地的卡自己的效果的代价（`Cost`）是哪一种：`"discard"`（丢弃、送去墓地）、`"bottom"`（放回卡组），编号是手卡的，
不算这张卡；`"banish"`（墓地的卡的编号，不算这张卡）、`"tribute"`（解放的怪兽的编号）、`"pick"`（`Cost.pick`，见 `pickedCards`）、
`"mats"`（自己场上的怪兽的超量素材的编号，`matIdx`）、`"none"` -/
def payKind : Cost → String
  | .pick _ => "pick"
  | .tribute .. => "tribute"
  | .discard .. => "discard"
  | .bottom .. => "bottom"
  | .banishGY .. => "banish"
  | .detach _ => "mats"
  | _ => "none"

/-- `o` 的第 `i` 张卡（`Action.proc`）和它离开之后的自己（`State.procFrom`：不从手卡的话先拿到手卡最后） -/
def procSeat (s : State) (i : Nat) (o : Birth) : Option (Card × Player) :=
  match o with
  | .hand => (s.me.hand[i]?).map fun c => (c, s.me.without false i)
  | o => (s.me.fetch o i).bind fun q => q.hand[s.me.hand.length]?.map fun c => (c, q.without false s.me.hand.length)

/-- `o` 的第 `i` 张卡的召唤规则（`MonsterSpec.procAt`） -/
def procOf (s : State) (i : Nat) (o : Birth) : Option Proc :=
  (procSeat s i o).bind fun (c, _) => match c.kind with
    | .monster spec => spec.procAt o
    | _ => none

/-- 召唤规则的特殊召唤 `o` 的第 `i` 张卡的代价是哪一种：`"discard"`（`cost` 是手卡的编号）、`"tribute"`（怪兽的编号）、
`"banish"`（墓地的卡的编号）、`"send"`（对方的魔法·陷阱卡的编号）、`"pick"`（`Cost.pick`，见 `pickedCards`）、`"none"` -/
def procCostKind (s : State) (i : Nat) (o : Birth) : String :=
  match (procOf s i o).map Proc.cost with
  | some .discard => "discard"
  | some (.tribute _) => "tribute"
  | some (.banish _) => "banish"
  | some (.send _) => "send"
  | some (.pay c _) => payKind c
  | some .none | none => "none"

/-- 场上的怪兽的效果的代价（`IgnCost`）是哪一种：`"discard"`、`"bottom"`（动作里的编号是手卡的编号）、
`"detach"`（超量素材的编号）、`"tribute"`、`"self"`、`"pair"`（怪兽的编号）、`"exile"`（把自己除外，编号是自己的）、
`"banish"`（墓地的卡的编号）、`"pairExile"`（和另一只怪兽一起除外，怪兽的编号）、`"pick"`（`IgnCost.pick`，见
`pickedCards`）、`"payLP"`、`"none"` -/
def costKind : IgnCost → String
  | .none => "none"
  | .tribute .. => "tribute"
  | .self _ ban => if ban then "exile" else "self"
  | .pair _ ban => if ban then "pairExile" else "pair"
  | .pick _ => "pick"
  | .detach _ => "detach"
  | .discard .. => "discard"
  | .payLP _ => "payLP"
  | .bottom .. => "bottom"
  | .banish .. => "banish"

/-- 自己第 `i` 只怪兽的起动效果的代价是哪一种（`costKind`） -/
def ignCostKind (s : State) (i : Nat) : String :=
  ((s.me.monsters[i]?.bind (·.spec.ignition)).map fun g => costKind g.cost).getD "none"

/-- 可以行动的一方的第 `i` 只怪兽的诱发即时效果的代价是哪一种（`costKind`） -/
def quickCostKind (s : State) (i : Nat) : String :=
  (((s.player s.priority).monsters[i]?.bind (·.spec.quick)).map fun q => costKind q.cost).getD "none"

/-- 诱发的效果里第 `k` 个的代价是哪一种（`costKind`；`"leave"` 是把墓地的这张卡自己除外，`Pend.leaves`，
`"palm"` 是把手卡的这张卡自己丢弃、送去墓地，`MonsterSpec.palm`：ygopro 不问选哪一张） -/
def trigCostKind (s : State) (k : Nat) : String :=
  (s.pending[k]?.map fun q => if q.key == some .palm then "palm" else if q.leaves then "leave" else
    costKind q.cost).getD "none"

/-- 召唤规则的特殊召唤 `o` 的第 `i` 张卡要把自己场上的怪兽全部作为代价（`PickCost.all`）吗：ygopro 不问选哪些 -/
def procTakesAll (s : State) (i : Nat) (o : Birth) : Bool :=
  match (procOf s i o).map Proc.cost with
  | some (.pay (.pick k) _) => k.all
  | _ => false

/-- 把自己特殊召唤的效果（`Rise`；`g` 为真时是墓地的第 `i` 张卡的，不然是第 `i` 张手卡的）的代价是哪一种（`payKind`） -/
def riseCostKind (s : State) (g : Bool) (i : Nat) : String :=
  match (s.me.riserCard g i).map Card.kind with
  | some (.monster spec) => (spec.rise.map fun r => payKind r.cost).getD "none"
  | _ => "none"

/-- 有优先权的一方场上的第 `i` 张魔法陷阱卡自己的第 `k` 个效果（`Card.fieldAll`） -/
def fieldFxOf (s : State) (i k : Nat) : Option FieldFx :=
  ((s.player s.priority).spellTraps[i]?).bind fun c => c.card.fieldAll[k]?

/-- 场上的魔法陷阱卡自己的效果（`FieldFx`）的代价是哪一种：`"discard"`（丢弃、送去墓地、除外、放回卡组：手卡的编号）、
`"tribute"`（怪兽的编号）、`"banish"`（墓地的卡的编号）、`"pick"`（`Cost.pick`，见 `pickedCards`）、`"none"` -/
def fieldCostKind (s : State) (i k : Nat) : String :=
  match (fieldFxOf s i k).map FieldFx.cost with
  | some (.discard ..) | some (.banish ..) | some (.bottom ..) => "discard"
  | some (.tribute ..) => "tribute"
  | some (.banishGY ..) => "banish"
  | some (.pick _) => "pick"
  | _ => "none"

/-- 从手卡、场上、卡组里选的代价（`Cost.pick`）选的是哪几张卡：`p` 是发动的卡离开之后的玩家，`d` 是动作里的编号
（`pickMonster` 这些；`grave` 的话最后一种是墓地的卡，`PickCost.grave`）。每一张给出在哪里 `"zone"`、
是那里的第几张 `"idx"`、卡名 `"name"`，场上的卡再加上编号 `"id"`；没有那张卡的话卡名是 `null` -/
def pickedCards (p : Player) (d : List Nat) (grave := false) : Json :=
  Json.arr (d.map fun j =>
    let at' := fun (zone : String) (x : Option (Option Nat × String)) =>
      Json.mkObj [("zone", js zone), ("idx", js (j / 4)), ("id", js (x.bind (·.1))), ("name", js (x.map (·.2)))]
    match j % 4 with
    | 0 => at' "monster" ((p.monsters[j / 4]?).map fun m => (some m.id, m.name))
    | 1 => at' "spellTrap" ((p.spellTraps[j / 4]?).map fun c => (some c.id, c.card.name))
    | 2 => at' "hand" ((p.hand[j / 4]?).map fun c => (Option.none, c.name))
    | _ => if grave then at' "grave" ((p.grave[j / 4]?).map fun c => (Option.none, c.name))
      else at' "deck" ((p.deck[j / 4]?).map fun c => (Option.none, c.name))).toArray

/-- 动作 `a` 的代价是从手卡、场上、卡组里选的（`Cost.pick`）的话，选的卡（`pickedCards`）和怎么支付：
`"send"`、`"tribute"`、`"banish"`、`"reveal"`、`"hand"`、`"deck"`、`"discard"`（`PickHow`） -/
def pickOf (s : State) (a : Action) : Option (Json × String) :=
  let how := fun (k : PickCost) => match k.how with
    | .send => "send"
    | .tribute => "tribute"
    | .banish => "banish"
    | .reveal => "reveal"
    | .hand => "hand"
    | .deck => "deck"
    | .discard => "discard"
  let played := fun (fromHand : Bool) (i : Nat) (d : List Nat) =>
    (s.source fromHand i).bind fun (c, _) => match c.kind.cost with
      | .pick k => some (pickedCards ((s.player s.priority).leave fromHand i c) d k.grave, how k)
      | _ => none
  match a with
  | .activate i _ d => played true i d
  | .activateSet i _ d => played false i d
  | .rise g i _ d =>
    match (s.me.riserCard g i).map Card.kind with
    | some (.monster spec) => spec.rise.bind fun r => match r.cost with
      | .pick k => some (pickedCards (s.me.without g i) d k.grave, how k)
      | _ => none
    | _ => none
  | .proc i _ d o => (procSeat s i o).bind fun (_, q) => match (procOf s i o).map Proc.cost with
    | some (.pay (.pick k) _) => some (pickedCards q d k.grave, how k)
    | _ => none
  | .activateField i k _ d => (fieldFxOf s i k).bind fun f => match f.cost with
    | .pick c => some (pickedCards (s.player s.priority) d c.grave, how c)
    | _ => none
  | .activateGrave i _ d =>
    let p := s.player s.priority
    (p.grave[i]?).bind fun c => c.graveAbility.bind fun g => match g.cost with
      | .pick k => some (pickedCards (p.fromGrave i c g) d k.grave, how k)
      | _ => none
  | .ignite i ts _ => (s.me.monsters[i]?.bind (·.spec.ignition)).bind fun g => match g.cost with
    | .pick k => some (pickedCards s.me ts k.grave, how k)
    | _ => none
  | .quick i _ ds =>
    let p := s.player s.priority
    (p.monsters[i]?.bind (·.spec.quick)).bind fun q => match q.cost with
    | .pick k => some (pickedCards p ds k.grave, how k)
    | _ => none
  | .trigger k _ cs => s.pending[k]?.bind fun q => match q.cost with
    | .pick c => some (pickedCards (s.player q.who) cs c.grave, how c)
    | _ => none
  | _ => none

/-- 场上的魔法陷阱卡自己的效果以场上的 1 张卡为对象的话，对象的编号是支付代价之后的局面（`State.fieldPaid`）里的，
这里给出那张卡（编号和卡名） -/
def fieldTarget (s : State) (i k : Nat) (t : Option Target) (d : List Nat) : Option (Nat × String) :=
  match fieldFxOf s i k with
  | some f =>
    let ts := s.fieldPaid i k f d
    match t with
    | some (.monster side j) => ((ts.player side).monsters[j]?).map fun m => (m.id, m.name)
    | some (.spellTrap side j) => ((ts.player side).spellTraps[j]?).map fun x => (x.id, x.card.name)
    | _ => none
  | none => none

/-- 代价是解放怪兽的卡（`Cost.tribute`）以场上的卡为对象的话，对象的编号是解放之后的局面里的（`State.targetState`：
发动的卡、解放的怪兽、连着它的装备卡都已经离场），这里给出那张卡（编号和卡名） -/
def tributeTarget (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) (d : List Nat) :
    Option (Nat × String) :=
  match s.source fromHand i with
  | some (c, _) =>
    if c.kind.cost.tributes then
      let ts := s.targetState fromHand i c d
      match t with
      | some (.monster side j) => ((ts.player side).monsters[j]?).map fun m => (m.id, m.name)
      | some (.spellTrap side j) => ((ts.player side).spellTraps[j]?).map fun x => (x.id, x.card.name)
      | _ => none
    else none
  | none => none

/-- 代价是把自己场上的魔法·陷阱卡送去墓地的卡（`Cost.sendST`）：`d` 是发动的卡离开之后自己的魔法·陷阱卡的编号，
这里给出那些卡（编号和卡名） -/
def sentSTs (s : State) (fromHand : Bool) (i : Nat) (d : List Nat) : Option (List (Nat × String)) :=
  match s.source fromHand i with
  | some (c, _) =>
    match c.kind.cost with
    | .sendST .. => some ((pickIdxs d ((s.player s.priority).leave fromHand i c).spellTraps).map fun x =>
        (x.id, x.card.name))
    | _ => none
  | none => none

/-- 以复数的卡为对象（`Target.cards`、`Target.duo` 的场上的卡，先前一半再后一半）的话，对象是选对象时的局面（`State.targetState`，解放的代价已经付了）里的
哪几张卡（编号和卡名，按选的顺序） -/
def multiTargets (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) (d : List Nat) :
    Option (List (Nat × String)) :=
  let named := fun (c : Card) (xs : List Spot) =>
    let ts := s.targetState fromHand i c d
    xs.filterMap fun x =>
      if x.monster then ((ts.player x.side).monsters[x.idx]?).map fun m => (m.id, m.name)
      else ((ts.player x.side).spellTraps[x.idx]?).map fun c => (c.id, c.card.name)
  match s.source fromHand i, t with
  | some (c, _), some (.cards xs) => some (named c xs)
  | some (c, _), some (.duo a b) => some (named c (a.on ++ b.on))
  | _, _ => none

/-- 通常召唤、盖放第 `i` 张手卡、解放 `ts` 用的是哪一种方法（ygopro 的 `field::summon` 有几种的话会问，`SELECT_OPTION`）：
普通的上级召唤（`State.tributeOk`）是 `none`；「解放 1 只……就能上级召唤」的是那张卡的卡名：手卡的这张怪兽
（`MonsterSpec.oneTribute`）或者上级召唤力（`Aura.oneTribute`）。哪一种都不合法的话也返回一种有可能的 -/
def oneTributeWay (s : State) (i : Nat) (pos : Position) (ts : List Nat) : Option String :=
  match s.me.hand[i]?, ts with
  | some c, [t] =>
    match c.kind with
    | .monster spec =>
      let aura := (s.me.spellTraps.find? fun x =>
        x.faceUp && x.card.kind.auras.any fun | .oneTribute _ => true | _ => false).map (·.card.name)
      let fits := fun (w : OneTribute) => (pos == .attack || w.set) && s.procCond w.cond &&
        (s.me.monsters[t]?).any fun m => w.f.matches m.toCard
      if s.tributeOk c spec.level ts || spec.level < 7 then none
      else if spec.oneTribute.any fits || aura.isNone then spec.oneTribute.map fun _ => c.name
      else aura
    | _ => none
  | _, _ => none

/-- 局面 `s` 里的合法动作：通常召唤、盖放加上用的方法 `"way"`（`oneTributeWay`）；发动代价是解放怪兽（`Cost.tribute`）的卡的话加上 `"tributeCost": true`，
这时 `discard` 里是发动的一方的怪兽的编号，不是手卡的编号，以场上的卡为对象的话还加上那张卡的编号 `"targetId"` 和
卡名 `"targetName"`（`tributeTarget`）；以复数的卡为对象的话加上它们的编号 `"targetIds"` 和卡名 `"targetNames"`
（`multiTargets`）；代价是取除自己的怪兽的超量素材（`Cost.detach`）的话加上 `"matCost": true`，这时是素材的编号（`matIdx`）；
代价是把自己的魔法·陷阱卡送去墓地（`Cost.sendST`）的话加上它们的编号 `"sentIds"` 和卡名
`"sentNames"`（`sentSTs`）；代价是除外墓地的卡（`Cost.banishGY`）的话
加上 `"graveCost": true`，这时是发动的一方的墓地的编号；召唤规则的特殊召唤、起动效果、把自己特殊召唤的效果、墓地的效果、
场上的魔法陷阱卡自己的效果加上代价的种类 `"costKind"`，场上的魔法陷阱卡的效果另外加上那张卡有几个这样的效果 `"effects"`，
墓地的效果另外加上这张卡是不是留在墓地 `"stays"`（`GraveFx.stay`）、是不是把这张卡自己特殊召唤 `"itself"`（`GraveFx.me`、`Effect.raises`）；
「从以下效果选择 1 个发动」的卡（`Card.alt`）加上发动的效果的编号 `"mode"`（第 1 个是 0），`"target"` 是那个效果的对象
（`Target.split`）；代价是从手卡、场上、卡组里选的（`Cost.pick`）的话加上选的卡 `"pick"` 和怎么支付 `"pickHow"`（`pickOf`） -/
def Action.toJsonWith (s : State) (a : Action) : Json :=
  let tributes := fun (fromHand : Bool) (i : Nat) =>
    ((s.source fromHand i).map fun (c, _) => c.kind.cost.tributes).getD false
  let exiles := fun (fromHand : Bool) (i : Nat) =>
    ((s.source fromHand i).map fun (c, _) => c.kind.cost.exiles).getD false
  let detaches := fun (fromHand : Bool) (i : Nat) =>
    ((s.source fromHand i).map fun (c, _) => match c.kind.cost with | .detach _ => true | _ => false).getD false
  let withTarget := fun (j : Json) (fromHand : Bool) (i : Nat) (t : Option Target) (d : List Nat) =>
    let (k, t) := Target.split t
    let j := if detaches fromHand i then j.setObjVal! "matCost" (js true) else j
    let j := if ((s.source fromHand i).map fun (c, _) => !c.alt.isEmpty).getD false then
      (j.setObjVal! "mode" (js k)).setObjVal! "target" (optTarget t) else j
    let j := match sentSTs s fromHand i d with
      | some l => (j.setObjVal! "sentIds" (js (l.map (·.1)))).setObjVal! "sentNames" (js (l.map (·.2)))
      | none => j
    let j := match multiTargets s fromHand i t d with
      | some l => (j.setObjVal! "targetIds" (js (l.map (·.1)))).setObjVal! "targetNames" (js (l.map (·.2)))
      | none => j
    match tributeTarget s fromHand i t d with
    | some (id, name) => (j.setObjVal! "targetId" (js id)).setObjVal! "targetName" (js name)
    | none => j
  let withPick := fun (j : Json) => match pickOf s a with
    | some (l, how) => (j.setObjVal! "pick" l).setObjVal! "pickHow" (js how)
    | none => j
  withPick <| match a with
  | .activate i t d =>
    withTarget (((Action.toJson a).setObjVal! "tributeCost" (js (tributes true i))).setObjVal! "graveCost"
      (js (exiles true i))) true i t d
  | .activateSet i t d =>
    withTarget (((Action.toJson a).setObjVal! "tributeCost" (js (tributes false i))).setObjVal! "graveCost"
      (js (exiles false i))) false i t d
  | .summon i ts => (Action.toJson a).setObjVal! "way" (js (oneTributeWay s i .attack ts))
  | .set i ts => (Action.toJson a).setObjVal! "way" (js (oneTributeWay s i .faceDown ts))
  | .proc i _ _ o => ((Action.toJson a).setObjVal! "costKind" (js (procCostKind s i o))).setObjVal! "pickAll"
      (js (procTakesAll s i o))
  | .ignite i _ _ => (Action.toJson a).setObjVal! "costKind" (js (ignCostKind s i))
  | .quick i _ _ => (Action.toJson a).setObjVal! "costKind" (js (quickCostKind s i))
  | .rise g i _ _ => (Action.toJson a).setObjVal! "costKind" (js (riseCostKind s g i))
  -- `"payer"`：代价里的「这张卡」是场上的第几只怪兽（`State.seat`）
  | .trigger k _ _ => ((Action.toJson a).setObjVal! "costKind" (js (trigCostKind s k))).setObjVal! "payer"
      (js ((s.pending[k]?.map s.seat).getD 0))
  | .activateGrave i _ _ =>
    let g := ((s.player s.priority).grave[i]?).bind Card.graveAbility
    (((Action.toJson a).setObjVal! "costKind" (js ((g.map fun g => payKind g.cost).getD "none"))).setObjVal! "stays"
      (js ((g.map GraveFx.stay).getD false))).setObjVal! "itself"
      (js ((g.map fun g => g.me && g.effect.raises).getD false))
  | .activateField i k t d =>
    let j := (Action.toJson a).setObjVal! "costKind" (js (fieldCostKind s i k))
    let j := j.setObjVal! "effects" (js ((((s.player s.priority).spellTraps[i]?).map fun c =>
      c.card.fieldAll.length).getD 0))
    match fieldTarget s i k t d with
    | some (id, name) => (j.setObjVal! "targetId" (js id)).setObjVal! "targetName" (js name)
    | none => j
  | _ => Action.toJson a

/-- 对手在主要阶段结束的时候发动只能在主要阶段发动的效果（`State.mainEnd`）：发动之后还在主要阶段 1 -/
def endsMain (s : State) : Action → Bool
  | .activate i _ _ => (s.handNow i).phase != s.phase
  | .quick i _ _ => (s.quickNow i).phase != s.phase
  | _ => false

/-- 局面 `s` 里的动作：`Action.toJsonWith`；对手在主要阶段结束的时候发动的（`endsMain`）加上 `"mainEnd"` -/
def Action.toJsonIn (s : State) (a : Action) : Json :=
  if endsMain s a then (Action.toJsonWith s a).setObjVal! "mainEnd" (js true) else Action.toJsonWith s a

def names (l : List Card) : Json := Json.arr (l.map (fun c => js c.name)).toArray

/-- 特殊召唤的怪兽从哪里来（`Monster.sp`）：ygopro 的 `card::summon_info` 里的召唤的位置 -/
def Birth.toJson : Birth → Json
  | .hand => "hand"
  | .deck => "deck"
  | .grave => "grave"
  | .extra => "extra"
  | .banished => "banished"
  | .other => "other"

/-- 场上的怪兽。连接怪兽没有守备力，和 ygopro 一样写 0（模型里它的守备力只在「上升守备力」的时候会变，
没有规则会用到） -/
def Monster.toJson (s : State) (side : Side) (m : Monster) : Json :=
  Json.mkObj [("id", js m.id), ("name", js m.name), ("pos", Position.toJson m.pos), ("atk", js (s.atkOf side m)),
    ("level", js m.level), ("def", js (if m.spec.isLink then 0 else s.defOf side m)), ("attacks", js m.attacks),
    ("zone", Zone.toJson m.zone),
    ("foreign", js m.foreign), ("summoned", js m.summoned), ("posChanged", js m.posChanged),
    ("sp", match m.sp with | some o => Birth.toJson o | none => Json.null),
    ("onceUsed", js m.onceUsed), ("quickUsed", js m.quickUsed), ("atkBonus", js m.atkBonus), ("atkLoss", js m.atkLoss),
    ("defBonus", js m.defBonus), ("defLoss", js m.defLoss), ("proofUsed", js m.proofUsed), ("token", js m.token),
    ("mats", Json.arr (m.xyzMats.map (fun (c, _) => js c.name)).toArray),
    ("matsForeign", Json.arr (m.xyzMats.map (fun (_, f) => js f)).toArray)]

def SetCard.toJson (c : SetCard) : Json :=
  Json.mkObj [("id", js c.id), ("name", js c.card.name), ("faceUp", js c.faceUp),
    ("attached", match c.attached with | some i => js i | none => Json.null)]

def Player.toJson (s : State) (side : Side) : Json :=
  let p := s.player side
  Json.mkObj [("lp", js p.lp), ("hand", names p.hand), ("deck", names p.deck), ("grave", names p.grave),
    ("banished", names p.banished), ("extra", names p.extra), ("extraUp", names p.extraUp),
    ("graveProper", js (p.grave.map Card.proper)), ("banishedProper", js (p.banished.map Card.proper)),
    -- 墓地里有墓地发动的效果的卡是不是回合开始时就在墓地里的（`Card.old`，ygopro 的 `aux.exccon`）
    ("graveOld", js (p.grave.map fun c => c.old || c.tomb.isNone)),
    ("monsters", Json.arr (p.monsters.map (Monster.toJson s side)).toArray),
    ("spellTraps", Json.arr (p.spellTraps.map SetCard.toJson).toArray),
    ("normalSummoned", js p.normalSummoned), ("specialSummoned", js p.specialSummoned),
    ("pendSummoned", js p.pendSummoned), ("refilled", js p.refilled), ("summonedUp", js p.summonedUp),
    ("oaths", js p.oaths.length)]

def Link.toJson (s : State) (l : Link) : Json :=
  Json.mkObj [("who", Side.toJson l.who), ("card", match l.card with | some c => js c.name | none => Json.null),
    ("speed", js l.speed), ("trig", js l.trig.isSome),
    -- 天使的施舍、暗黑界的取引结算时先抽几张（丢弃的卡的编号是抽卡之后的手卡）
    ("draw", js (match l.effect with
      | .drawDiscard n _ | .drawBanish n _ => n
      | .deal d | .dealt d _ => d.first
      | _ => 0)),
    -- 任意数量特殊召唤（`Effect.swarm`）从手卡还是卡组选（`Target.many` 的编号是那里的第几张）
    ("swarm", match l.effect with | .swarm w => js (if w.fromHand then "hand" else "deck") | _ => Json.null),
    -- 现在结算到这一环的话要停下来选卡吗（`State.needsChoice`）：ygopro 用 `Duel.GetFirstMatchingCard`
    -- 自己取第一张的时候，比较程序要等 Lean 这边选了卡再回答表示形式
    ("chooses", js ((s.lift l).canChoose l.who l.effect)),
    -- 选的怪兽是留下的那只（`Effect.foeKeep`：地磅计量；ygopro 选的是送去墓地的那些）
    ("keeps", js (match l.effect with | .foeKeep _ false => true | _ => false)),
    -- 「那之后，可以……」（`Link.may`）：ygopro 先问做不做（`Duel.SelectYesNo`），再选卡
    ("may", js l.may),
    -- 苦涩的决断（`More.dupe`）：Lean 只选 1 张，ygopro 接着再问加入手卡的那 1 张同名卡
    ("dupe", js (match l.effect with | .more (.dupe _) => true | _ => false)),
    -- 选一种处理（`More.either`）：每一种是什么（加入手卡、送去墓地、放到卡组最上面、特殊召唤），ygopro 选了卡之后问（`Duel.SelectOption`）
    ("ways", match l.effect with
      | .more (.either ws) => js (ws.map fun w =>
          match w.to with | .add _ => "add" | .send => "send" | .top => "top" | .call .. => "call")
      | _ => Json.null),
    -- 停下来的话由谁选（`Link.chooser`：替身石人、强制转移的第二步、武器库盗贼、地磅计量……是对方）
    ("chooser", Side.toJson l.chooser),
    -- 把自己特殊召唤的效果（`Link.rise`）：这张卡和特殊召唤的表示形式
    ("rise", match l.rise with
      | some x => Json.mkObj [("name", js x.card.name), ("defense", js x.rise.dfn)]
      | none => Json.null)]

def Pend.toJson (p : Pend) : Json :=
  Json.mkObj [("who", Side.toJson p.who), ("name", js p.name), ("optional", js p.optional), ("hand", js p.inHand),
    ("mon", js p.mon)]

/-- 现在行动的一方的合法动作：求解器的候选动作里 `State.step` 成功的那些（求解器的完备性保证这就是全部） -/
def legal (s : State) : List Action := s.candidates.filter fun a => (s.step a).isSome

def State.toJson (s : State) : Json :=
  Json.mkObj [("phase", Phase.toJson s.phase), ("firstTurn", js s.firstTurn), ("actor", Side.toJson s.actor),
    ("priority", Side.toJson s.priority),
    ("window", match s.window with | some e => Event.toJson e | none => Json.null), ("passes", js s.passes),
    -- 对手现在可以发动只能在主要阶段发动的效果：ygopro 单独在主要阶段结束的时候（`TIMING_MAIN_END`）问他
    ("mainEnd", js ((s.mainEnd true).phase != s.phase)),
    ("chain", Json.arr (s.chain.map (Link.toJson s)).toArray),
    ("pending", Json.arr (s.pending.map Pend.toJson).toArray), ("resolving", js s.resolving.isSome),
    ("battle", match s.battle with
      | some b => Json.mkObj [("attacker", js b.attacker),
          ("target", match b.target with | some t => js t | none => Json.null),
          ("step", AttackStep.toJson b.step)]
      | none => Json.null),
    ("wins", js s.wins), ("lost", js s.me.lost),
    ("me", Player.toJson s .mine), ("opp", Player.toJson s .opp),
    ("legal", Json.arr ((legal s).map (Action.toJsonIn s)).toArray)]

end YuGiOh.DiffTest

import Hearthstone.ExactLethal
import Hearthstone.CardClass
import Hearthstone.Sim

/-!
# 对手什么也不做时，最早第几回合能打死人（`lake exe goldfish`，第 20 条）

`lake exe goldfish 职业 first|second 回合数 [width=N] [hp=N] [cost=N] [only=牌名,牌名]`：对手每回合都直接结束，我方想抽到什么就抽到什么
（手里有 `k` 张「想要哪张就是哪张」的牌，同名最多两张），用束搜索找出前几个回合里最多能打多少伤害。

这只是**搜索**：找到的打法是真的（用真的引擎一步步走出来），没找到更高的不等于没有。
-/

open Hearthstone Hearthstone.Sim

/-- 占位的牌：抽到它就当作多了一张想要哪张就是哪张的牌 -/
def dummy : Card := { name := "?", cost := 99, kind := .spell (.draw 0) }

structure Node where
  s : State
  k : Nat
  used : List String := []
  log : List String := []

instance : Inhabited Node := ⟨{ s := { me := {}, opp := {} }, k := 0 }⟩

/-- 把抽到的占位牌换成「想要哪张就是哪张」的张数 -/
def Node.collect (n : Node) : Node :=
  { n with s := { n.s with me := { n.s.me with hand := [] } }, k := min 10 (n.k + n.s.me.hand.length) }

def Node.key (n : Node) : UInt64 :=
  mixHash (mixHash n.s.me.lightHash n.s.opp.lightHash) (hash (n.k, n.s.me.bonus, n.s.me.fatigue, n.s.me.cardsPlayed != 0,
    n.used.map (hash ·) |>.foldl (· + ·) 0))

def dealt (hp : Nat) (n : Node) : Nat := hp - (n.s.opp.hero.hp + n.s.opp.hero.armor)

def showT : Option Target → String
  | none => ""
  | some (.hero .friendly) => "→自己"
  | some (.hero .enemy) => "→对手"
  | some (.minion .friendly i) => s!"→我方{i}"
  | some (.minion .enemy i) => s!"→敌方{i}"

/-- 一张牌的所有打法 -/
def playNode (n : Node) (c : Card) (cost1 : Bool := true) : List Node :=
  let c' : Card := { c with discover := none }
  let s : State := { n.s with me := { n.s.me with hand := [c'] } }
  if s.me.costOf c' > s.me.avail then [] else
  let extra := if c.discover.isSome then 1 else 0
  let mk (x : State) (t : Option Target) (ch : Bool) : Node :=
    { s := x, k := n.k - (if cost1 then 1 else 0) + extra, used := if cost1 then c.name :: n.used else n.used,
      log := s!"{c.name}{if ch then "②" else ""}{showT t}" :: n.log }
  match c.kind with
  | .randomSpell _ =>
    match s.playRandom (.play 0 none false none) with
    | some d =>
      match d.foldl (fun b (_, x) => match b with
          | some y => if x.opp.hero.hp < y.opp.hero.hp then some x else b
          | none => some x) (none : Option State) with
      | some x => [mk x none false]
      | none => []
    | none => []
  | _ =>
    (if c'.kind.isChoose then [false, true] else [false]).flatMap fun ch =>
      (none :: (s.allTargets.map some)).filterMap fun t =>
        (s.step (.play 0 t ch none)).map fun x => mk x t ch

def expand (pool : List Card) (n : Node) : List Node :=
  let s := n.s
  let coins := if s.me.secretBelief.isSome then
      (playNode { n with s := { s with me := { s.me with secretBelief := none } } } Sim.coin false) else []
  let plays := if n.k = 0 then [] else pool.flatMap fun c =>
    if n.used.count c.name ≥ 2 then [] else playNode n c
  let targets := Target.hero .enemy :: (List.range s.opp.board.length).map (Target.minion .enemy)
  let atks := (List.range s.me.board.length).flatMap fun i => targets.filterMap fun t =>
    (s.step (.attack i t)).map fun x => { n with s := x, log := s!"攻{i}{showT (some t)}" :: n.log }
  let hatk := targets.filterMap fun t =>
    (s.step (.heroAttack t)).map fun x => { n with s := x, log := s!"英雄攻{showT (some t)}" :: n.log }
  let hp := (none :: (s.allTargets.map some)).filterMap fun t =>
    (s.step (.heroPower t)).map fun x => { n with s := x, log := s!"技能{showT t}" :: n.log }
  (coins ++ plays ++ atks ++ hatk ++ hp).map Node.collect

/-- 几种打分：各留一批，免得只留下一种思路 -/
def scores (hp : Nat) (n : Node) : List Float :=
  let me := n.s.me
  let d := (dealt hp n).toFloat
  let atk := ((List.range me.board.length).map fun i => ((me.board[i]?).map fun m => (me.boosted i m).atk).getD 0).sum.toFloat
  let live := ((List.range me.board.length).map fun i => ((me.board[i]?).map fun m =>
    if m.attacks < m.maxAttacks && (!m.sick || m.charge) then (me.boosted i m).atk * (m.maxAttacks - m.attacks) else 0).getD 0).sum.toFloat
  let trig := (me.board.filter fun m => m.trigger.isSome || m.aura.isSome).length.toFloat
  let num := me.board.length.toFloat
  let mana := me.avail.toFloat + (if me.secretBelief.isSome then 1 else 0)
  let k := n.k.toFloat
  let harm := (me.board.map fun m : Minion => m.maxHp - m.hp).sum.toFloat + (30 - me.hero.hp).toFloat / 5
  let hatk := if me.heroAttacks < me.heroMaxAttacks then me.heroAtk.toFloat else 0
  let gain := (me.board.map fun m : Minion => match m.trigger.map Trigger.reaction with
    | some (Reaction.gain a _) => if m.sick then 0 else a
    | some (Reaction.gainTemp a) => if m.sick then 0 else a
    | _ => 0).sum.toFloat
  [d + live + gain * (k + harm), d + live + hatk + 0.3 * atk, d + atk + hatk + 1.5 * mana + k, d + 0.7 * atk + 4 * trig + k + mana,
   d + atk + 2 * num + mana + k, d + atk + 3 * k + mana, d + atk + 3 * trig + 1.5 * harm + 2 * k]

def topBy (width : Nat) (score : Node → Float) (a : Array Node) : Array Node :=
  if a.size ≤ width then a else ((a.map fun n => (score n, n)).qsort (fun x y => x.1 > y.1)).toSubarray 0 width |>.toArray.map (·.2)

def dedup (a : Array Node) : Array Node := Id.run do
  let mut seen : Std.HashSet UInt64 := {}
  let mut out := #[]
  for n in a do
    let h := n.key
    if !seen.contains h then
      seen := seen.insert h
      out := out.push n
  return out

def prune (width hp : Nat) (a : Array Node) : Array Node :=
  let a := a.map fun n => ((scores hp n).toArray, n)
  dedup <| (List.range 7).toArray.flatMap fun i =>
    let b := if a.size ≤ width then a else (a.qsort (fun x y => x.1[i]! > y.1[i]!)).extract 0 width
    b.map (·.2)

def parExpand (pool : List Card) (a : Array Node) : Array Node :=
  let chunks := 64
  let size := a.size / chunks + 1
  let tasks := (List.range chunks).map fun i =>
    let part := a.extract (i * size) ((i + 1) * size)
    Task.spawn fun _ => dedup (part.flatMap fun n => (expand pool n).toArray)
  dedup (tasks.toArray.flatMap (·.get))

/-- 对手什么也不做的一回合 -/
def passTurn (n : Node) : Node :=
  { n with s := n.s.endTurn.endTurn, log := "‖" :: n.log } |>.collect

def main (args : List String) : IO Unit := do
  let get (k : String) (d : Nat) := (args.findSome? fun a => if a.startsWith (k ++ "=") then (a.drop (k.length + 1)).toNat? else none).getD d
  let cls := args.head!
  let some c := HeroClass.all.find? (fun c => (repr c).pretty.endsWith cls) | throw (.userError s!"没有这个职业：{cls}")
  let second := args[1]! == "second"
  let turns := args[2]!.toNat!
  let width := get "width" 300
  let hp := get "hp" 100
  let maxCost := get "cost" 10
  let only := (args.findSome? fun a => if a.startsWith "only=" then some ((a.drop 5).toString.splitOn ",") else none).getD []
  let pool := c.pool.filter fun x => x.cost ≤ maxCost && (only.isEmpty || only.contains x.name)
  let deck := List.replicate 60 dummy
  let me : Player := { deck, heroPower := c.power, secretBelief := if second then some [] else none }
  let opp : Player := { deck, hero := { hp, maxHp := hp } }
  let start : Node := { s := { me := me.startTurn, opp }, k := if second then 4 else 3 }
  let mut cur := #[start.collect]
  let t0 ← IO.monoMsNow
  for t in [1:turns+1] do
    let mut layer := cur
    let mut ends := cur.map passTurn
    let mut best := cur.foldl (fun b n => if dealt hp n > dealt hp b then n else b) cur[0]!
    let mut i := 0
    while layer.size > 0 && i < 40 do
      let nxt := parExpand pool layer
      let old := dealt hp best
      for n in nxt do if dealt hp n > dealt hp best then best := n
      if t == turns && dealt hp best > old then
        IO.println s!"到现在\t{i}\t{dealt hp best}\t{", ".intercalate best.log.reverse}"
        (← IO.getStdout).flush
      layer := prune width hp nxt
      if t < turns then ends := prune (width * 4) hp (ends ++ layer.map passTurn)
      i := i + 1
    let fin := (ends.foldl (fun b n => if dealt hp n > dealt hp b then n else b) ends[0]!)
    let b := if t < turns && dealt hp fin > dealt hp best then fin else best
    IO.println s!"{cls}\t{args[1]!}\t第{t}回合\t{dealt hp b}\t{", ".intercalate b.log.reverse}\t{(← IO.monoMsNow) - t0}ms"
    (← IO.getStdout).flush
    cur := ends

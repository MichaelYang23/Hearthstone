import Hearthstone.Net
import Hearthstone.HandBelief

/-!
# 对手手牌的证据：收集数据（`lake exe hands`）

`lake exe hands A B [每一格每种先后手的局数] 种子 [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]`：
和 `bench` 打同一组对局。每一方打完自己的回合，写下（给对手推断他的手牌用的）看得到的东西，和真正的手牌（用来学、用来检验）。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

def handRng (seed i j k : Nat) (nd : Nat) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 牌组里不同名的牌 -/
def distinctCards (d : Deck) : List Card :=
  d.cards.foldl (fun l c => if l.any (·.name == c.name) then l else l ++ [c]) []

/-- 不知道是什么的牌：费用很高，打不出去，只占一个位置 -/
def blank : Card := { coin with name := "？", cost := 100 }

/-- 从对手看得到的角度看当前玩家的局面：手牌换成 `hand`，牌库里是不知道的牌，自己的奥秘（对手看不到是哪个）去掉，
对手的奥秘当作没有（当前玩家看不到） -/
def asSeen (s : State) (hand : List Card) : State :=
  { s with me := { s.me with hand := hand, deck := List.replicate s.me.deck.length blank },
           opp := { s.opp with secrets := [] } }

/-- 当前玩家手里只有 `c` 时，贪心 AI 打出它能多几分；付不起、打不出时是 `none` -/
def playGain (ev : Eval) (s : State) (c : Card) : Option Int :=
  let x := asSeen s [c]
  let vs := (aiActions x).filterMap fun a => match a with
    | .play _ _ _ _ => actionScore ev ⟨1⟩ x a
    | _ => none
  match vs with
  | [] => none
  | v :: vs => some ((vs.foldl max v).floor - ev.cur x)

/-- 整回合搜索（默认权重）从回合开始时的局面、手牌是 `hand` 时，最好的计划有多少分 -/
def bestTurn (ev : Eval) (s : State) (hand : List Card) : Int :=
  let (ps, _) := searchPlans ev { beam := 6, samples := 2 } 1 ⟨1⟩ (asSeen s hand)
  match ps[0]? with
  | some (_, v) => v.floor
  | none => 0

/-- 这一回合打出的牌之外，手里要是还有 `c`，整回合搜索最多能多几分（和多一张打不出去的牌比） -/
def turnGain (ev : Eval) (s : State) (played : List Card) (base : Int) (c : Card) : Option Int :=
  if s.me.costOf c ≤ s.me.avail + 2 then some (bestTurn ev s (played ++ [c]) - base) else none

def kindCode (c : Card) : Nat :=
  match c.kind with
  | .minion _ => 0
  | .weapon _ => 2
  | .secret _ => 3
  | _ => if c.kind.isSpell then 1 else 0

def showGain : Option Int → String
  | none => "x"
  | some v => toString v

/-- 一局：每个回合结束时一行 -/
def handsGame (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat) : Array String := Id.run do
  let ev : Eval := ({} : Weights).eval
  let (s0, g0) := setup g a b
  -- 和 `setup` 一样洗一次牌，看起手留了几张
  let (da, g1) := shuffle g a.cards
  let (db, _) := shuffle g1 b.cards
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut rows : Array String := #[]
  -- 每张手牌：第几个回合来的（起手是 0）
  -- 和它是怎么来的：1 起手留下的，2 换牌换来的，0 回合开始抽的，3 回合中间来的
  let opening (d : List Card) (n : Nat) : List (Nat × Nat) :=
    let k := ((d.take n).filter (·.cost ≤ 3)).length
    List.replicate k (0, 1) ++ List.replicate (n - k) (0, 2)
  let mut slA : List (Nat × Nat) := opening da 3
  let mut slB : List (Nat × Nat) := opening db 4 ++ [(0, 2)]
  let ca := distinctCards a
  let cb := distinctCards b
  for t in [0:turns] do
    if (resultOf s first).isSome then break
    let cs := if first then ca else cb
    let sl0 := if first then slA else slB
    let sl := sl0 ++ List.replicate (s.me.hand.length - sl0.length) (t + 1, 0)
    let (s', g', log) := if first then aa.turn a b g s else ab.turn b a g s
    -- 每个动作以后手牌的张数
    let lens := (log.drop 1).map (fun (x, _) => x.me.hand.length) ++ [s'.me.hand.length]
    let sl' := (log.zip lens).foldl (fun acc ((_, act), n) => Hidden.trackHand (t + 1, 3) acc act n) sl
    if first then slA := sl' else slB := sl'
    if (resultOf s' first).isSome then break
    let hidden := s'.me.hand ++ s'.me.deck ++ (s'.me.secrets ++ s'.me.dormant).filterMap (secretCard (if first then a else b))
    let played := log.filterMap fun (x, act) => match act with
      | .play i _ _ _ => x.me.hand[i]?
      | _ => none
    let base := bestTurn ev s (played ++ [blank])
    let per := cs.map fun c =>
      let n := (hidden.filter (·.name == c.name)).length
      if n == 0 then "0,x,x,x" else
      s!"{n},{showGain (playGain ev s c)},{showGain (playGain ev s' c)},{showGain (turnGain ev s played base c)}"
    let hand := (s'.me.hand.zip sl').map fun (c, k, m) =>
      let i := (cs.findIdx? (·.name == c.name)).getD 99
      s!"{i},{k},{m}"
    rows := rows.push s!"{t}\t{if first then 1 else 0}\t{s.me.avail}\t{s'.me.avail}\t{s'.me.hand.length}\t{sl'.length}\t{s'.me.deck.length}\t{";".intercalate per}\t{";".intercalate hand}"
    s := s'.endTurn
    g := g'
    first := !first
  return rows

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let part : Option (Nat × Nat) ← match args.find? (·.startsWith "part=") with
    | none => pure none
    | some p => match ((p.drop 5).toString.splitOn "/").map String.toNat? with
      | [some k, some m] => if k < m then pure (some (k, m)) else throw <| IO.userError s!"{p}：K 要小于 M"
      | _ => throw <| IO.userError s!"{p}：应该是 part=K/M"
  let args := args.filter fun a => !a.startsWith "part="
  let (turns, args) := turnsArg args
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => throw <| IO.userError e
  let (sets, args) ← modelsArg args
  let (nets, args) ← netsArg args
  match (args.head? >>= (agentOfNet · sets nets)), ((args.drop 1).head? >>= (agentOfNet · sets nets)) with
  | some aa, some ab =>
    let n := ((args.drop 2).head? >>= String.toNat?).getD 2
    let seed := ((args.drop 3).head? >>= String.toNat?).getD 0
    if seed == 0 then
      out.putStrLn "要给出种子"
      return
    let (pk, pm) := part.getD (0, 1)
    let specs := (List.range ds.length).flatMap fun i => (List.range ds.length).flatMap fun j => [true, false].map fun f => (i, j, f)
    let mine := specs.zipIdx.filterMap fun (x, idx) => if idx % pm == pk then some x else none
    let jobs := mine.map fun (i, j, f) => Task.spawn fun _ => Id.run do
        let mut rows : Array String := #[]
        match ds[i]?, ds[j]? with
        | some a, some b =>
          for k in [0:n] do
            let g := if f then handRng seed i j k ds.length else handRng seed j i k ds.length
            let rs := if f then handsGame g a b aa ab turns else handsGame g b a ab aa turns
            for r in rs do
              rows := rows.push s!"H\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{r}"
        | _, _ => pure ()
        return rows
    out.putStrLn s!"HANDS\t{pk}\t{pm}\t{args.head!}\t{args[1]!}\t{seed}\t{n}\t{turns}"
    for (d, i) in ds.zipIdx do
      out.putStrLn s!"DECK\t{i}\t{d.name}\t{";".intercalate ((distinctCards d).map fun c => s!"{c.name},{c.cost},{kindCode c},{(d.cards.filter (·.name == c.name)).length}")}"
    for job in jobs do
      for r in job.get do
        out.putStrLn r
      out.flush
  | _, _ => out.putStrLn "用法：hands A B [每一格每种先后手的局数] 种子 [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]"

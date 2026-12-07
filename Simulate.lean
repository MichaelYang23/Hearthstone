import Hearthstone.Agents

/-!
模拟对局，生成对阵表：`lake exe simulate [AI] [每种先后手的局数] [随机种子]`。
AI 是 `greedy`（贪心，默认）、`search`（整回合搜索）或 `look`（考虑看不到的牌和对手的回应），
前面加 `tuned-` 就用每套牌自己调出来的权重；`look` 前面加 `infer-`（比如 `infer-look`）就不知道对手的牌表，
只知道职业，按对手亮出来的牌推断他用的是哪种卡组，加 `prior-` 就只按先验猜，不看亮出来的牌。
`lake exe simulate vs A B [局数] [种子]` 让两个 AI 对打。
`lake exe simulate guess [AI] [局数] [种子]` 统计推断对手卡组推断得准不准。
参数里加上 `all` 就用八套牌（每个职业两种），不加就是原来的四套。
输出每两套牌的胜负，以及可以直接放进 `MetaSim.lean` 的对阵表（平局算各半）。
-/

open Hearthstone Hearthstone.Sim

/-- `lake exe simulate trace i j [种子] [AI]`：看第 `i` 套牌先手对第 `j` 套牌的一局 -/
def trace (decks : List Deck) (args : List String) : IO Unit := do
  let i := (args.head? >>= String.toNat?).getD 0
  let j := ((args.drop 1).head? >>= String.toNat?).getD 1
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 1
  let ag := ((args.drop 3).head? >>= agentOf).getD {}
  match decks[i]?, decks[j]? with
  | some a, some b => for l in gameTrace ⟨UInt64.ofNat seed⟩ a b ag ag do IO.println l
  | _, _ => IO.println "没有这套牌"

/-- `lake exe simulate vs A B [局数] [种子]`：两个 AI 对打。每一对牌组（四套牌是 16 对，包括同一套牌）
A 先手、B 先手各打 `n` 局，输出 A 的胜率。 -/
def versus (decks : List Deck) (args : List String) : IO Unit := do
  let (aa, ab) := match (args.head? >>= agentOf), ((args.drop 1).head? >>= agentOf) with
    | some x, some y => (x, y)
    | _, _ => ({ level := .search }, {})
  let n := ((args.drop 2).head? >>= String.toNat?).getD 50
  let seed := ((args.drop 3).head? >>= String.toNat?).getD 2026
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.map fun (b, j) =>
    (a, b, Task.spawn fun _ => matchup (UInt64.ofNat (seed * 100 + i * 10 + j)) a b aa ab n)
  let mut wa := 0
  let mut wb := 0
  let mut dr := 0
  for (a, b, job) in jobs do
    let (x, y, z) := job.get
    IO.println s!"-- A 用{a.name}，B 用{b.name}：A {x} 胜 {y} 负 {z} 平"
    wa := wa + x
    wb := wb + y
    dr := dr + z
  let tot := wa + wb + dr
  IO.println s!"A 共 {wa} 胜 {wb} 负 {dr} 平（{tot} 局），胜率 {(2 * wa + dr) * 1000 / (2 * tot)}‰"

/-- 一局里每个玩家每个回合开始时推断对手的卡组：返回（这是他的第几个回合，真卡组的后验概率，猜对的分）。
候选是八套牌里和对手同一个职业的，先验一样；猜对的分：后验最大的只有真卡组是 1，几种一样大是 1/几，否则是 0。 -/
def guessGame (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat := 60) : List (Nat × Float × Float) :=
  let (s, g) := setup g a b
  let rec loop : Nat → Nat → Rng → State → Bool → List (Nat × Float × Float) → List (Nat × Float × Float)
    | 0, _, _, _, _, acc => acc
    | t + 1, k, g, s, first, acc =>
      match resultOf s first with
      | some _ => acc
      | none =>
        let opp := if first then b else a
        let cands := fieldPriors.filter fun (d, _) => d.heroPower == opp.heroPower
        let ws := deckWeights cands true opp s
        let tot := (ws.map (·.2)).sum
        let wTrue := ((ws.find? fun (d, _) => d.name == opp.name).map (·.2)).getD 0
        let top := (ws.map (·.2)).foldl max 0
        let nTop := (ws.filter fun (_, w) => w == top).length
        let p := if tot == 0 then 0 else wTrue.toFloat / tot.toFloat
        let hit := if tot != 0 && wTrue == top then 1 / nTop.toFloat else 0
        let acc := acc ++ [(k / 2 + 1, p, hit)]
        let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
        match resultOf s first with
        | some _ => acc
        | none => loop t (k + 1) g s.endTurn (!first) acc
  loop turns 0 g s true []

/-- `lake exe simulate guess [AI] [局数] [种子] [all]`：每一对牌组每种先后手打 `n` 局，
按回合统计推断对手卡组的结果（真卡组的平均后验概率、猜对的比例）。 -/
def guess (decks : List Deck) (args : List String) : IO Unit := do
  let (ag, args) := match args.head? >>= agentOf with
    | some ag => (ag, args.drop 1)
    | none => ({ level := .search }, args)
  let n := (args.head? >>= String.toNat?).getD 50
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 2026
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.map fun (b, j) =>
    (a, b, Task.spawn fun _ => Id.run do
      let mut g : Rng := ⟨UInt64.ofNat (seed * 100 + i * 10 + j)⟩
      let mut out : Array (Nat × Float × Float) := #[]
      for _ in [0:n] do
        let (r, g') := g.next
        g := g'
        out := out ++ (guessGame ⟨r⟩ a b ag ag).toArray
      return out)
  let mut byTurn : Array (Nat × Float × Float) := Array.replicate 11 (0, 0, 0)
  let mut byDeck : Array (String × Nat × Float × Float) := #[]
  for (_, b, job) in jobs do
    let rs := job.get
    let mut c := 0
    let mut sp := 0.0
    let mut sh := 0.0
    for (k, p, h) in rs do
      let k := min k 10
      let (c0, p0, h0) := byTurn[k]!
      byTurn := byTurn.set! k (c0 + 1, p0 + p, h0 + h)
      if k ≤ 5 then
        c := c + 1
        sp := sp + p
        sh := sh + h
    byDeck := match byDeck.findIdx? (·.1 == b.name) with
      | some idx => byDeck.modify idx fun (nm, c0, p0, h0) => (nm, c0 + c, p0 + sp, h0 + sh)
      | none => byDeck.push (b.name, c, sp, sh)
  let pct (x : Float) : String :=
    let t := (x * 1000).round.toUInt64.toNat
    s!"{t / 10}.{t % 10}"
  IO.println "按回合（对手用哪套牌的推断，回合开始时）："
  for k in [1:11] do
    let (c, p, h) := byTurn[k]!
    if c > 0 then
      IO.println s!"  第 {k}{if k == 10 then " 及以后" else ""} 个回合：真卡组的平均后验 {pct (p / c.toFloat)}%，猜对 {pct (h / c.toFloat)}%（{c} 次）"
  IO.println "按对手的卡组（前五个回合）："
  for (nm, c, p, h) in byDeck do
    IO.println s!"  对手是{nm}：真卡组的平均后验 {pct (p / c.toFloat)}%，猜对 {pct (h / c.toFloat)}%（{c} 次）"

/-- 第 `k` 局的随机数：只和种子、局号有关（和 `Tune.lean` 的一样） -/
def pairRng (seed : Nat) (k : Nat) : Rng :=
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat k * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 一局里第一个玩家的得分：赢 2，平 1，输 0 -/
def pointsOf (aFirst : Bool) : Result → Int
  | .firstWins => if aFirst then 2 else 0
  | .secondWins => if aFirst then 0 else 2
  | .draw => 1

/-- `lake exe simulate pair A1 A2 B i [局数] [种子]`：**成对的对局**。A1 和 A2 都用第 `i` 套牌，
和用每一套牌的 B 打先手、后手各 `n` 局；A1 和 A2 打的是开局完全相同的对局（第 `k` 局的随机数只和种子、局号有关）。
逐局相减（赢 2、平 1、输 0），输出 A1 和 A2 的胜率和差的标准误差。开局相同可以消掉发牌好坏带来的大部分噪声。 -/
def pair (decks : List Deck) (args : List String) : IO Unit := do
  match (args.head? >>= agentOf), ((args.drop 1).head? >>= agentOf), ((args.drop 2).head? >>= agentOf),
      ((args.drop 3).head? >>= String.toNat?) with
  | some a1, some a2, some b, some i =>
    let n := ((args.drop 4).head? >>= String.toNat?).getD 100
    let seed := ((args.drop 5).head? >>= String.toNat?).getD 2026
    let some d := decks[i]? | IO.println "没有这套牌"
    let chunk := 10
    let jobs := decks.zipIdx.flatMap fun (e, j) => [true, false].flatMap fun first =>
      (List.range ((n + chunk - 1) / chunk)).map fun c => (e, Task.spawn fun _ => Id.run do
        let mut out : Array (Int × Int) := #[]
        for k in [c * chunk : min n (c * chunk + chunk)] do
          let g := pairRng seed (k * 20 + j * 2 + (if first then 0 else 1))
          let play (a : Agent) : Int :=
            let (r, _) := if first then game g d e a b else game g e d b a
            pointsOf first r
          out := out.push (play a1, play a2)
        return out)
    let mut all : Array (Int × Int) := #[]
    let mut per : Array (String × Int × Int × Nat) := #[]
    for (e, job) in jobs do
      let r := job.get
      all := all ++ r
      let s1 := (r.map (·.1)).foldl (· + ·) 0
      let s2 := (r.map (·.2)).foldl (· + ·) 0
      per := match per.findIdx? (·.1 == e.name) with
        | some k => per.modify k fun (nm, x, y, m) => (nm, x + s1, y + s2, m + r.size)
        | none => per.push (e.name, s1, s2, r.size)
    let pct (s : Int) (m : Nat) : Float := Float.ofInt s / (2 * m.toFloat) * 100
    let fmt1 (x : Float) : String :=
      let t := (x * 10).round
      let a := t.abs.toUInt64.toNat
      s!"{if t < 0 then "-" else ""}{a / 10}.{a % 10}"
    for (nm, x, y, m) in per do
      IO.println s!"-- 对{nm}：A1 {fmt1 (pct x m)}%，A2 {fmt1 (pct y m)}%（{m} 局）"
    let m := all.size
    let diffs := all.map fun (x, y) => Float.ofInt (x - y) / 2
    let mean := diffs.foldl (· + ·) 0 / m.toFloat
    let var := (diffs.map fun x => (x - mean) * (x - mean)).foldl (· + ·) 0 / m.toFloat
    let s1 := (all.map (·.1)).foldl (· + ·) 0
    let s2 := (all.map (·.2)).foldl (· + ·) 0
    IO.println s!"用{d.name}：A1 {fmt1 (pct s1 m)}%，A2 {fmt1 (pct s2 m)}%，差 {fmt1 (mean * 100)} 个百分点，标准误差 {fmt1 (Float.sqrt (var / m.toFloat) * 100)}（{m} 对对局）"
  | _, _, _, _ => IO.println "用法：simulate pair A1 A2 B 牌组编号 [局数] [种子]"

def main (args : List String) : IO Unit := do
  let (decks, args) := if args.contains "all" then (allDecks, args.erase "all") else (decks, args)
  if args.head? == some "trace" then return (← trace decks (args.drop 1))
  if args.head? == some "vs" then return (← versus decks (args.drop 1))
  if args.head? == some "guess" then return (← guess decks (args.drop 1))
  if args.head? == some "pair" then return (← pair decks (args.drop 1))
  -- 第一个参数可以是 AI 的名字
  let (ag, args) := match args.head? >>= agentOf with
    | some ag => (ag, args.drop 1)
    | none => ({}, args)
  let n := (args.head? >>= String.toNat?).getD 100
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 2026
  let out ← IO.getStdout
  let k := decks.length
  let mut res : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  -- 每一对牌组单独一个任务，并行地跑
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.filterMap fun (b, j) =>
    if i < j then some (a, i, b, j, Task.spawn fun _ => matchup (UInt64.ofNat (seed * 100 + i * 10 + j)) a b ag ag n)
    else none
  for (a, i, b, j, job) in jobs do
    let (wi, wj, dr) := job.get
    out.putStrLn s!"-- {a.name} 对 {b.name}：{wi} 胜 {wj} 负 {dr} 平（共 {2 * n} 局）"
    out.flush
    res := res.push (i, j, wi, wj, dr)
  let rate (i j : Nat) : Rat :=
    if i == j then 1 / 2
    else match res.find? (fun r => r.1 == i && r.2.1 == j) with
      | some (_, _, wi, _, dr) => ((2 * wi + dr : Nat) : Rat) / ((4 * n : Nat) : Rat)
      | none => match res.find? (fun r => r.1 == j && r.2.1 == i) with
        | some (_, _, _, wj, dr) => ((2 * wj + dr : Nat) : Rat) / ((4 * n : Nat) : Rat)
        | none => 1 / 2
  out.putStrLn "def simTable : Table :="
  for i in [0:k] do
    let row := (List.range k).map fun j => toString (rate i j)
    let pre := if i == 0 then "  [ [" else "    ["
    let post := if i + 1 == k then "] ]" else "],"
    out.putStrLn (pre ++ ", ".intercalate row ++ post)

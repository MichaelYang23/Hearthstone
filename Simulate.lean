import Hearthstone.Agents

/-!
模拟对局，生成对阵表：`lake exe simulate [AI] [每种先后手的局数] [随机种子]`。
AI 是 `greedy`（贪心，默认）、`search`（整回合搜索）或 `look`（考虑看不到的牌和对手的回应），
前面加 `tuned-` 就用每套牌自己调出来的权重；`look` 前面加 `infer-`（比如 `infer-look`）就不知道对手的牌表，
只知道职业，按对手亮出来的牌推断他用的是哪种卡组，加 `prior-` 就只按先验猜，不看亮出来的牌。
`lake exe simulate vs A B [局数] [种子]` 让两个 AI 对打。
`lake exe simulate guess [AI] [局数] [种子]` 统计推断对手卡组推断得准不准。
参数里加上 `all` 就用八套牌（每个职业两种），不加就是原来的四套。
`lake exe simulate cell AI i j [局数] [种子]` 只打对阵表里的一格。
参数里加上 `turns=N` 就是每局最多 `N` 个回合（双方合计，默认 89，见 `Sim.turnCap`；以前是 60，`turns=60` 可以重现以前的结果）。
输出每两套牌的胜负，以及可以直接放进 `MetaSim.lean` 的对阵表（平局算各半）。
-/

open Hearthstone Hearthstone.Sim

/-- `lake exe simulate trace i j [种子] [AI]`：看第 `i` 套牌先手对第 `j` 套牌的一局 -/
def trace (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  let i := (args.head? >>= String.toNat?).getD 0
  let j := ((args.drop 1).head? >>= String.toNat?).getD 1
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 1
  let ag := ((args.drop 3).head? >>= agentOf).getD {}
  match decks[i]?, decks[j]? with
  | some a, some b => for l in gameTrace ⟨UInt64.ofNat seed⟩ a b ag ag cap do IO.println l
  | _, _ => IO.println "没有这套牌"

/-- `lake exe simulate vs A B [局数] [种子]`：两个 AI 对打。每一对牌组（四套牌是 16 对，包括同一套牌）
A 先手、B 先手各打 `n` 局，输出 A 的胜率。 -/
def versus (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  let (aa, ab) := match (args.head? >>= agentOf), ((args.drop 1).head? >>= agentOf) with
    | some x, some y => (x, y)
    | _, _ => ({ level := .search }, {})
  let n := ((args.drop 2).head? >>= String.toNat?).getD 50
  let seed := ((args.drop 3).head? >>= String.toNat?).getD 2026
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.map fun (b, j) =>
    (a, b, Task.spawn fun _ => matchup (UInt64.ofNat (seed * 100 + i * 10 + j)) a b aa ab n cap)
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
候选是环境（`fieldPriors`，十六套牌）里和对手同一个职业的，先验一样；猜对的分：后验最大的只有真卡组是 1，几种一样大是 1/几，否则是 0。 -/
def guessGame (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat := turnCap) : List (Nat × Float × Float) :=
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

/-- `lake exe simulate guess [AI] [局数] [种子] [all|all16]`：每一对牌组每种先后手打 `n` 局，
按回合统计推断对手卡组的结果（真卡组的平均后验概率、猜对的比例）。`all16` 用十六套牌（`pool16`），
这时第 `i` 套打第 `j` 套的随机数从 `种子 · 1000 + i · 16 + j` 开始（八套牌时和以前一样是 `种子 · 100 + i · 10 + j`）。 -/
def guess (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  let (ag, args) := match args.head? >>= agentOf with
    | some ag => (ag, args.drop 1)
    | none => ({ level := .search }, args)
  let n := (args.head? >>= String.toNat?).getD 50
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 2026
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.map fun (b, j) =>
    (a, b, Task.spawn fun _ => Id.run do
      let mut g : Rng := ⟨UInt64.ofNat (if decks.length == 16 then seed * 1000 + i * 16 + j else seed * 100 + i * 10 + j)⟩
      let mut out : Array (Nat × Float × Float) := #[]
      for _ in [0:n] do
        let (r, g') := g.next
        g := g'
        out := out ++ (guessGame ⟨r⟩ a b ag ag cap).toArray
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
def pair (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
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
            let (r, _) := if first then game g d e a b cap else game g e d b a cap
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

/-- 一个回合打完时的几个量（从刚打完的一方看） -/
def turnStats (s : State) : Array Float :=
  let life (p : Player) : Nat := p.hero.hp + p.hero.armor
  let stats (p : Player) : Nat := (p.board.map fun m => m.atk + m.hp).sum
  #[(life s.opp).toFloat, (stats s.opp).toFloat, s.opp.board.length.toFloat, (stats s.me).toFloat,
    s.me.board.length.toFloat, (min s.me.hand.length 10).toFloat,
    (s.me.secrets.length + s.me.dormant.length).toFloat, s.me.mana.toFloat, (life s.me).toFloat,
    (if s.me.heroPowerUsed then 1 else 0), s.me.cardsPlayed.toFloat]

def turnStatNames : List String :=
  ["对手的生命", "对手场上的身材", "对手的随从数", "自己场上的身材", "自己的随从数", "手牌数", "奥秘数", "剩下的法力",
    "自己的生命", "用了英雄技能", "打出的牌数"]

/-- 一局里第 `i` 套牌（`a1`、`a2`）的每一个回合：两个 AI 从同一个局面、同一个随机数各打一回合，
记下（回合数，A1 打完的量，A2 打完的量，两者是否一样）；对局按 A2 的打法继续 -/
def diffGame (g : Rng) (d e : Deck) (dFirst : Bool) (a1 a2 b : Agent) (turns : Nat := turnCap) :
    List (Nat × Array Float × Array Float × Bool) :=
  let (s, g) := if dFirst then setup g d e else setup g e d
  let rec loop : Nat → Rng → State → Bool → List (Nat × Array Float × Array Float × Bool) →
      List (Nat × Array Float × Array Float × Bool)
    | 0, _, _, _, acc => acc
    | t + 1, g, s, first, acc =>
      match resultOf s first with
      | some _ => acc
      | none =>
        let mine := first == dFirst
        let (s', g', acc) :=
          if mine then
            let (s1, _, _) := a1.turn d e g s
            let (s2, g2, _) := a2.turn d e g s
            (s2, g2, acc ++ [(s.me.maxMana, turnStats s1, turnStats s2, stateKey s1 == stateKey s2)])
          else
            let (s2, g2, _) := b.turn e d g s
            (s2, g2, acc)
        match resultOf s' first with
        | some _ => acc
        | none => loop t g' s'.endTurn (!first) acc
  loop turns g s true []

/-- 一局里第 `i` 套牌（按 `a` 打）每一个打完、没用英雄技能、还剩至少 2 费的回合：
如果再用一次英雄技能，学出来的胜率 `m` 的 logit 怎么变。返回（回合数，回合结束时每个特征的贡献之差，
对手回合结束时每个特征的贡献之差）；后者用「对手什么都不做就结束回合」的局面近似。 -/
def heroPowerGame (g : Rng) (d e : Deck) (dFirst : Bool) (a b : Agent) (m : Hearthstone.Value.ValueModel)
    (turns : Nat := turnCap) : Array (Nat × Array Float × Array Float) := Id.run do
  let (s, g) := if dFirst then setup g d e else setup g e d
  let contrib (θ : Array Int) (x y : FloatArray) : Array Float :=
    (List.range x.size).toArray.map fun i => Float.ofInt θ[i]! * (y[i]! - x[i]!) / 1000000
  let mut out := #[]
  let mut st := s
  let mut g := g
  let mut first := true
  for _ in [0:turns] do
    if (resultOf st first).isSome then break
    let mine := first == dFirst
    let (s2, g2, _) := if mine then a.turn d e g st else b.turn e d g st
    if (resultOf s2 first).isSome then break
    if mine && !s2.me.heroPowerUsed && s2.me.mana ≥ 2 then
      if let some s3 := s2.step (.heroPower none) then
        if (resultOf s3 first).isNone then
          let f := Hearthstone.Value.features
          out := out.push (s2.me.maxMana,
            contrib m.atEnd (f s2.me s2.opp) (f s3.me s3.opp),
            contrib m.atStart (f s2.endTurn.opp s2.endTurn.me) (f s3.endTurn.opp s3.endTurn.me))
    st := s2.endTurn
    g := g2
    first := !first
  return out

/-- `lake exe simulate heropower A B i [局数] [种子] [all]`：第 `i` 套牌按 A 打，和用每一套牌的 B 打先手、后手各 `n` 局。
在它打完、没用英雄技能、还剩至少 2 费的回合，如果再用一次英雄技能，第 1 代学出来的胜率（`learnedModels`）的 logit
平均怎么变，按特征分开（只列变化大于 0.005 的）。用来看学出来的胜率为什么让 AI 不用英雄技能。 -/
def heroPower (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  match (args.head? >>= agentOf), ((args.drop 1).head? >>= agentOf), ((args.drop 2).head? >>= String.toNat?) with
  | some a, some b, some i =>
    let n := ((args.drop 3).head? >>= String.toNat?).getD 10
    let seed := ((args.drop 4).head? >>= String.toNat?).getD 2026
    let some d := decks[i]? | IO.println "没有这套牌"
    let some m := Hearthstone.Value.learnedModels.lookup d.name | IO.println "这套牌没有学出来的系数"
    let jobs := decks.zipIdx.flatMap fun (e, j) => [true, false].map fun first => Task.spawn fun _ => Id.run do
      let mut out := #[]
      for k in [0:n] do
        out := out ++ heroPowerGame (pairRng seed (k * 20 + j * 2 + (if first then 0 else 1))) d e first a b m cap
      return out
    let mut rows := #[]
    for job in jobs do
      rows := rows ++ job.get
    let fmt (x : Float) : String :=
      let t := (x * 1000).round
      let a := t.abs.toUInt64.toNat
      s!"{if t < 0 then "-" else ""}{a / 1000}.{toString (1000 + a % 1000) |>.drop 1}"
    let nF := Hearthstone.Value.nFeatures
    for (lo, hi) in [(1, 4), (5, 7), (8, 10)] do
      let rs := rows.filter fun (t, _, _) => lo ≤ t && t ≤ hi
      if rs.size > 0 then
        let avg (f : Array Float × Array Float → Float) : Float :=
          (rs.map fun (_, u, v) => f (u, v)).foldl (· + ·) 0 / rs.size.toFloat
        let tot1 := avg fun (u, _) => u.foldl (· + ·) 0
        let tot2 := avg fun (_, v) => v.foldl (· + ·) 0
        IO.println s!"{lo}-{hi} 费：{rs.size} 个回合；用了英雄技能以后 logit 平均变化：回合结束时 {fmt tot1}，对手回合结束时（近似）{fmt tot2}"
        for (nm, k) in Hearthstone.Value.featureNames.zipIdx do
          let x := avg fun (u, _) => u[k]!
          let y := avg fun (_, v) => v[k]!
          if k < nF && (x.abs > 0.005 || y.abs > 0.005) then
            IO.println s!"  {nm}：{fmt x}，{fmt y}"
  | _, _, _ => IO.println "用法：simulate heropower A B 牌组编号 [局数] [种子]"

/-- `lake exe simulate diff A1 A2 B i [局数] [种子] [all]`：第 `i` 套牌按 A2 打，和用每一套牌的 B 打先手、后手各 `n` 局；
在它的每一个回合，A1 也从同一个局面打一回合。按回合数分段，输出打法不一样的比例和打完以后各个量的平均差（A1 − A2）。 -/
def diff (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  match (args.head? >>= agentOf), ((args.drop 1).head? >>= agentOf), ((args.drop 2).head? >>= agentOf),
      ((args.drop 3).head? >>= String.toNat?) with
  | some a1, some a2, some b, some i =>
    let n := ((args.drop 4).head? >>= String.toNat?).getD 10
    let seed := ((args.drop 5).head? >>= String.toNat?).getD 2026
    let some d := decks[i]? | IO.println "没有这套牌"
    let chunk := 5
    let jobs := decks.zipIdx.flatMap fun (e, j) => [true, false].flatMap fun first =>
      (List.range ((n + chunk - 1) / chunk)).map fun c => Task.spawn fun _ => Id.run do
        let mut out := #[]
        for k in [c * chunk : min n (c * chunk + chunk)] do
          out := out ++ (diffGame (pairRng seed (k * 20 + j * 2 + (if first then 0 else 1))) d e first a1 a2 b cap).toArray
        return out
    let mut all := #[]
    for job in jobs do
      all := all ++ job.get
    let fmt (x : Float) : String :=
      let t := (x * 100).round
      let a := t.abs.toUInt64.toNat
      s!"{if t < 0 then "-" else ""}{a / 100}.{if a % 100 < 10 then "0" else ""}{a % 100}"
    for (lo, hi, nm) in [(1, 4, "1-4 费"), (5, 7, "5-7 费"), (8, 10, "8-10 费")] do
      let xs := all.filter fun (t, _, _, _) => lo ≤ t && t ≤ hi
      let m := xs.size
      if m > 0 then
        let differ := (xs.filter fun (_, _, _, same) => !same).size
        IO.println s!"{nm}：{m} 个回合，打法不一样的 {differ} 个（{fmt (differ.toFloat / m.toFloat * 100)}%）"
        let ds := xs.filter fun (_, _, _, same) => !same
        for (name, k) in turnStatNames.zipIdx do
          let a := (ds.map fun (_, u, _, _) => u[k]!).foldl (· + ·) 0 / ds.size.toFloat
          let b := (ds.map fun (_, _, v, _) => v[k]!).foldl (· + ·) 0 / ds.size.toFloat
          let dd := ds.map fun (_, u, v, _) => u[k]! - v[k]!
          let mean := dd.foldl (· + ·) 0 / ds.size.toFloat
          let var := (dd.map fun x => (x - mean) * (x - mean)).foldl (· + ·) 0 / ds.size.toFloat
          IO.println s!"  {name}：A1 {fmt a}，A2 {fmt b}，差 {fmt mean}（标准误差 {fmt (Float.sqrt (var / ds.size.toFloat))}）"
  | _, _, _, _ => IO.println "用法：simulate diff A1 A2 B 牌组编号 [局数] [种子]"

/-- `lake exe simulate cell AI i j [局数] [种子] [all] [turns=N]`：只打对阵表里的一格（第 `i` 套牌先手对第 `j` 套牌，
各先手 `n` 局）。`i < j` 时随机数和 `lake exe simulate AI 局数 种子` 里这一格的一样（`seed * 100 + i * 10 + j`），
所以回合数的上限改了以后，没有一局打满原来上限的格子结果完全相同，只要重打有平局的格子。
`i = j` 是同一套牌的镜像对局（对阵表里没有）。
输出胜负、回合数用完的局数，以及每局回合数的分布。 -/
def cell (decks : List Deck) (cap : Nat) (args : List String) : IO Unit := do
  let (ag, args) := match args.head? >>= agentOf with
    | some ag => (ag, args.drop 1)
    | none => ({}, args)
  match (args.head? >>= String.toNat?), ((args.drop 1).head? >>= String.toNat?) with
  | some i, some j =>
    let n := ((args.drop 2).head? >>= String.toNat?).getD 100
    let seed := ((args.drop 3).head? >>= String.toNat?).getD 2026
    let (some a, some b) := (decks[i]?, decks[j]?) | IO.println "没有这套牌"
    let gs := matchupGames (UInt64.ofNat (seed * 100 + i * 10 + j)) a b ag ag n cap
    let wa := (gs.filter fun (f, r, _, _) => (f && r == .firstWins) || (!f && r == .secondWins)).size
    let dr := (gs.filter fun (_, r, _, _) => r == .draw).size
    let capped := (gs.filter fun (_, _, _, c) => c).size
    IO.println s!"{a.name} 对 {b.name}：{wa} 胜 {gs.size - wa - dr} 负 {dr} 平（共 {gs.size} 局，每局最多 {cap} 个回合），其中 {capped} 局是回合数用完"
    let lens := (gs.map fun (_, _, k, _) => k).qsort (· < ·)
    let q (x : Nat) : Nat := lens[min (lens.size - 1) (x * lens.size / 100)]!
    IO.println s!"回合数（双方合计）：平均 {(lens.foldl (· + ·) 0).toFloat / lens.size.toFloat}，中位数 {q 50}，90% 分位 {q 90}，99% 分位 {q 99}，最多 {lens.back!}"
    for t in [60, 70, 80, 89, 100, 120] do
      if t < cap then
        IO.println s!"  超过 {t} 个回合：{(lens.filter (· > t)).size} 局"
    -- 按回合数用完以外的结局，超过 60 个回合的那些局谁赢了
    let long := gs.filter fun (_, r, k, c) => k > 60 && !c && r != .draw
    let la := (long.filter fun (f, r, _, _) => (f && r == .firstWins) || (!f && r == .secondWins)).size
    IO.println s!"  超过 60 个回合、分出胜负的 {long.size} 局：{a.name} 赢 {la} 局，{b.name} 赢 {long.size - la} 局"
  | _, _ => IO.println "用法：simulate cell [AI] i j [局数] [种子]"

def main (args : List String) : IO Unit := do
  let (decks, args) := if args.contains "all" then (allDecks, args.erase "all") else (decks, args)
  -- 十六套牌（扩卡池）只用于 guess：别的命令的随机数按八套牌编号，十六套牌会撞
  if args.contains "all16" && args.head? != some "guess" then
    IO.eprintln "all16 只用于 guess"; return
  let (decks, args) := if args.contains "all16" then (pool16, args.erase "all16") else (decks, args)
  let (cap, args) := turnsArg args
  if args.head? == some "trace" then return (← trace decks cap (args.drop 1))
  if args.head? == some "vs" then return (← versus decks cap (args.drop 1))
  if args.head? == some "guess" then return (← guess decks cap (args.drop 1))
  if args.head? == some "pair" then return (← pair decks cap (args.drop 1))
  if args.head? == some "diff" then return (← diff decks cap (args.drop 1))
  if args.head? == some "heropower" then return (← heroPower decks cap (args.drop 1))
  if args.head? == some "cell" then return (← cell decks cap (args.drop 1))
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
    if i < j then some (a, i, b, j, Task.spawn fun _ => matchup (UInt64.ofNat (seed * 100 + i * 10 + j)) a b ag ag n cap)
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

import Hearthstone.Sim

/-!
模拟对局，生成对阵表：`lake exe simulate [AI] [每种先后手的局数] [随机种子]`。
AI 是 `greedy`（贪心，默认）、`search`（整回合搜索）或 `look`（考虑看不到的牌和对手的回应），
前面加 `tuned-` 就用每套牌自己调出来的权重。
`lake exe simulate vs A B [局数] [种子]` 让两个 AI 对打。
输出每两套牌的胜负，以及可以直接放进 `MetaSim.lean` 的对阵表（平局算各半）。
-/

open Hearthstone.Sim

/-- 按名字找 AI：`greedy`、`search`、`look`，或者 `search:束宽`、`look:计划数:补全次数`；
前面加 `tuned-`（比如 `tuned-look`）就用每套牌自己调出来的权重（`tunedPlans`） -/
partial def agentOf (name : String) : Option Agent :=
  if name.startsWith "tuned-" then
    (agentOf (name.drop 6).toString).map fun ag => { ag with plans := tunedPlans }
  else
  match name.splitOn ":" with
  | ["greedy"] => some {}
  | ["search"] => some { level := .search }
  | ["search", k] => k.toNat?.map fun b => { level := .search, cfg := { beam := b } }
  | ["look"] => some { level := .look }
  | ["look", k, m] => match k.toNat?, m.toNat? with
    | some k, some m => some { level := .look, look := { plans := k, worlds := m } }
    | _, _ => none
  | _ => none

/-- `lake exe simulate trace i j [种子] [AI]`：看第 `i` 套牌先手对第 `j` 套牌的一局 -/
def trace (args : List String) : IO Unit := do
  let i := (args.head? >>= String.toNat?).getD 0
  let j := ((args.drop 1).head? >>= String.toNat?).getD 1
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 1
  let ag := ((args.drop 3).head? >>= agentOf).getD {}
  match decks[i]?, decks[j]? with
  | some a, some b => for l in gameTrace ⟨UInt64.ofNat seed⟩ a b ag ag do IO.println l
  | _, _ => IO.println "没有这套牌"

/-- `lake exe simulate vs A B [局数] [种子]`：两个 AI 对打。每一对牌组（16 对，包括同一套牌）
A 先手、B 先手各打 `n` 局，输出 A 的胜率。 -/
def versus (args : List String) : IO Unit := do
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

def main (args : List String) : IO Unit := do
  if args.head? == some "trace" then return (← trace (args.drop 1))
  if args.head? == some "vs" then return (← versus (args.drop 1))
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

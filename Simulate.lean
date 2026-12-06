import Hearthstone.Sim

/-!
模拟对局，生成对阵表：`lake exe simulate [每种先后手的局数] [随机种子]`。
输出每两套牌的胜负，以及可以直接放进 `MetaSim.lean` 的对阵表（平局算各半）。
-/

open Hearthstone.Sim

/-- `lake exe simulate trace i j [种子]`：看第 `i` 套牌先手对第 `j` 套牌的一局 -/
def trace (args : List String) : IO Unit := do
  let i := (args.head? >>= String.toNat?).getD 0
  let j := ((args.drop 1).head? >>= String.toNat?).getD 1
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 1
  match decks[i]?, decks[j]? with
  | some a, some b => for l in gameTrace ⟨UInt64.ofNat seed⟩ a b do IO.println l
  | _, _ => IO.println "没有这套牌"

def main (args : List String) : IO Unit := do
  if args.head? == some "trace" then return (← trace (args.drop 1))
  let n := (args.head? >>= String.toNat?).getD 100
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 2026
  let out ← IO.getStdout
  let k := decks.length
  let mut res : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  -- 每一对牌组单独一个任务，并行地跑
  let jobs := decks.zipIdx.flatMap fun (a, i) => decks.zipIdx.filterMap fun (b, j) =>
    if i < j then some (a, i, b, j, Task.spawn fun _ => matchup (UInt64.ofNat (seed * 100 + i * 10 + j)) a b n)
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

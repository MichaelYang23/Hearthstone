import Hearthstone.Net
import Std.Data.HashMap

/-!
# 固定基准（`lake exe bench`）

`lake exe bench A B [每一格每种先后手的局数] [种子] [turns=N] [models=名字:文件,…] [nets=名字:文件,…] [pool=16] [decks=编号,…]`：AI A 和 AI B 在八套牌上打**固定的一组对局**，
输出 A 的得分率（赢 1、平 1/2、输 0）和它的 **Wilson 95% 区间**。
加 `pool=16` 时用十六套牌（`Sim.lean` 的 `pool16`，扩卡池）：256 种组合，`n = 20` 是 10240 局。

* 八套牌的 64 种组合（A 用第 `i` 套、B 用第 `j` 套，包括同一套牌）每种先后手各 `n` 局，共 `128 n` 局
  （`n = 80` 是 10240 局）。
* **复式**（和桥牌的复式赛、DouZero 的换座位一样）：一局的随机数只和种子、先手的牌组、后手的牌组、局号有关
  （`benchRng`），和谁坐哪边无关。所以「A 用第 `i` 套先手、B 用第 `j` 套后手」和「B 用第 `i` 套先手、A 用第 `j` 套后手」
  是**同一副牌**，只是两个 AI 换了座位；A 和 B 一样时得分率正好是 50%。
* 用同一个种子时，**不同的 A 面对的也是完全相同的开局**（共同随机数），不同的比较之间可以逐局对照。
* 种子和要比较的 AI 事先写在 `data/bench/PREREG.md` 里、先提交再跑（预注册），
  跑完把输出放在 `data/bench/` 下。用来训练、调参的种子不能用作基准种子。
* **分段跑**：加 `part=K/M` 只跑第 `K` 段（`K` = 0 到 `M − 1`，把 10 局一批的任务按编号模 `M` 分开），
  不汇总，逐局输出 `GAME` 行；再用 `lake exe bench from=文件,…` 把 `M` 段合起来，输出和一次跑完**逐字节相同**
  （每局的随机数只和种子、牌组、局号有关，和别的局无关；合并时按一次跑完的顺序汇总）。
  用于跑一段就可能被打断的机器。
* **只打一部分组合**：加 `decks=编号,…`（编号从 0 开始，按牌池的顺序）只打至少一边用这几套牌之一的组合。
  每局的随机数不变，所以打的局和不加时的对应的局完全相同，只是少了别的组合。

**区间**：Wilson 得分区间 `(p̂ + z²/2m ± z √(p̂(1 − p̂)/m + z²/4m²)) / (1 + z²/m)`，`z = 1.96`，`m` 是局数，
`p̂` 是得分率（平局算半局赢）。它假设每局独立、胜率相同；这里的对局分成 128 层（牌组组合 × 先后手），
各层胜率不同，按层分开算的方差不会比二项分布的方差大；同一副牌在两个座位上的结果通常负相关
（牌好的一边赢），所以 Wilson 区间偏保守。也输出按层算的和按副算的标准误差作对照。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

/-- 先手用第 `i` 套牌、后手用第 `j` 套牌的第 `k` 局的随机数（和谁坐哪边无关）；`nd` 是牌池里有几套牌
（八套牌时和以前一样） -/
def benchRng (seed i j k : Nat) (nd : Nat := 8) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 一局里 A 的得分（赢 2、平 1、输 0），`aFirst`：A 是不是先手 -/
def aPoints (aFirst : Bool) : Result → Nat
  | .firstWins => if aFirst then 2 else 0
  | .secondWins => if aFirst then 0 else 2
  | .draw => 1

/-- Wilson 95% 区间（`p` 是得分率，`m` 是局数） -/
def wilson (p : Float) (m : Nat) : Float × Float :=
  let z := 1.96
  let n := m.toFloat
  let c := (p + z * z / (2 * n)) / (1 + z * z / n)
  let h := z * Float.sqrt (p * (1 - p) / n + z * z / (4 * n * n)) / (1 + z * z / n)
  (c - h, c + h)

/-- 百分数，一位小数 -/
def pct1 (x : Float) : String :=
  let t := (x * 1000).round
  let a := t.abs.toUInt64.toNat
  s!"{if t < 0 then "-" else ""}{a / 10}.{a % 10}"

/-- 一层（一种牌组组合、一种先后手）的结果：赢、输、平 -/
structure Cell where
  i : Nat
  j : Nat
  aFirst : Bool
  w : Nat := 0
  l : Nat := 0
  d : Nat := 0

def Cell.games (c : Cell) : Nat := c.w + c.l + c.d
/-- 得分（以半局为单位：赢 2、平 1） -/
def Cell.points (c : Cell) : Nat := 2 * c.w + c.d

/-- 一批（10 局）的结果：这一层的胜负平，和每局（这副牌的键，A 的得分） -/
abbrev Batch := Cell × Array ((Nat × Nat × Nat) × Nat)

/-- 每一批任务：A 用第 `i` 套、B 用第 `j` 套、A 是不是先手、第 `c` 批（一次跑完时的顺序）。
`sel` 不空时只要 `i` 或 `j` 在 `sel` 里的组合（`decks=`） -/
def batchSpecs (nd n : Nat) (chunk : Nat := 10) (sel : List Nat := []) : List (Nat × Nat × Bool × Nat) :=
  (List.range nd).flatMap fun i => ((List.range nd).filter fun j => sel.isEmpty || sel.contains i || sel.contains j).flatMap
    fun j => [true, false].flatMap fun f => (List.range ((n + chunk - 1) / chunk)).map fun c => (i, j, f, c)

/-- 参数里有 `pool=16` 时是十六套牌，否则是八套牌 -/
def poolOfSpecs (specs : List String) : List Deck :=
  if specs.contains "pool=16" then pool16 else allDecks

/-- 参数里的 `decks=编号,…`：只打至少一边用这几套牌之一的组合（编号从 0 开始，按牌池的顺序）；没有就是全部 -/
def decksOfSpecs (specs : List String) : List Nat :=
  match specs.find? (·.startsWith "decks=") with
  | some a => ((a.drop 6).toString.splitOn ",").filterMap String.toNat?
  | none => []

/-- 汇总并输出（`results` 按 `batchSpecs` 的顺序） -/
def report (out : IO.FS.Stream) (aName bName : String) (specs : List String) (seed n cap : Nat)
    (results : List Batch) : IO Unit := do
  let ds := poolOfSpecs specs
  -- 合并成 128 层；每副牌 A 在两个座位上的得分加起来
  let mut cells : Array Cell := #[]
  let mut deals : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for (c, gs) in results do
    for (key, pts) in gs do
      deals := deals.insert key (deals.getD key 0 + pts)
    cells := match cells.findIdx? fun x => x.i == c.i && x.j == c.j && x.aFirst == c.aFirst with
      | some k => cells.modify k fun x => { x with w := x.w + c.w, l := x.l + c.l, d := x.d + c.d }
      | none => cells.push c
  let name (k : Nat) : String := (ds[k]?.map (·.name)).getD "?"
  let rate (cs : Array Cell) : Float :=
    (cs.foldl (fun s (c : Cell) => s + c.points) 0).toFloat / (2 * (cs.foldl (fun s (c : Cell) => s + c.games) 0).toFloat)
  out.putStrLn s!"基准：A = {aName}，B = {bName}，种子 {seed}，每一格每种先后手 {n} 局，每局最多 {cap} 个回合"
  for a in specs do
    if a.startsWith "nets=" then out.putStrLn s!"网络：{(a.drop 5).toString}"
    else if a.startsWith "pool=" then out.putStrLn s!"牌池：{(a.drop 5).toString} 套牌"
    else if a.startsWith "decks=" then
      out.putStrLn s!"只打至少一边用这几套牌之一的组合：{"、".intercalate ((decksOfSpecs specs).map name)}"
    else out.putStrLn s!"系数：{(a.drop 7).toString}"
  for k in [0:ds.length] do
    let cs := cells.filter (·.i == k)
    out.putStrLn s!"-- A 用{name k}：{pct1 (rate cs)}%（{cs.foldl (fun s (c : Cell) => s + c.games) 0} 局）"
  for k in [0:ds.length] do
    let cs := cells.filter (·.j == k)
    out.putStrLn s!"-- B 用{name k}：A {pct1 (rate cs)}%（{cs.foldl (fun s (c : Cell) => s + c.games) 0} 局）"
  for f in [true, false] do
    let cs := cells.filter (·.aFirst == f)
    out.putStrLn s!"-- A {if f then "先手" else "后手"}：{pct1 (rate cs)}%"
  let w := cells.foldl (fun s (c : Cell) => s + c.w) 0
  let l := cells.foldl (fun s (c : Cell) => s + c.l) 0
  let d := cells.foldl (fun s (c : Cell) => s + c.d) 0
  let m := w + l + d
  let p := rate cells
  let (lo, hi) := wilson p m
  -- 按层算的标准误差：每层 `Var = p_c(1 − p_c)/m_c`（把平局当半局，用每局得分的样本方差）
  let varStrat := cells.foldl (init := 0.0) fun acc (c : Cell) =>
    let mc := c.games.toFloat
    let pc := c.points.toFloat / (2 * mc)
    -- 每局得分 ∈ {0, 1/2, 1} 的样本方差
    let ex2 := (c.w.toFloat + 0.25 * c.d.toFloat) / mc
    let v := max (ex2 - pc * pc) 0
    acc + (mc / m.toFloat) ^ 2 * v / mc
  -- 按副算的标准误差：每副牌 A 在两个座位上的平均得分（0 到 1），这些数的标准差除以 √副数
  let ds' := deals.toArray.map fun (_, pts) => pts.toFloat / 4
  let nd := ds'.size.toFloat
  let md := ds'.foldl (· + ·) 0 / nd
  let vd := (ds'.foldl (fun acc x => acc + (x - md) * (x - md)) 0) / (nd - 1) / nd
  out.putStrLn s!"A {w} 胜 {l} 负 {d} 平（{m} 局），得分率 {pct1 p}%，Wilson 95% 区间 [{pct1 lo}, {pct1 hi}]"
  out.putStrLn s!"对照：按层算的标准误差 {pct1 (Float.sqrt varStrat)}；按副（{ds'.size} 副牌，每副两个座位各一局）算的标准误差 {pct1 (Float.sqrt vd)}"
  out.putStrLn s!"BENCH\t{aName}\t{bName}\t{seed}\t{n}\t{cap}\t{w}\t{l}\t{d}\t{pct1 p}\t{pct1 lo}\t{pct1 hi}"

/-- `from=文件,…`：把分段跑的输出合起来 -/
def mergeMain (out : IO.FS.Stream) (files : List String) : IO Unit := do
  let mut head : Option (String × String × Nat × Nat × Nat × Nat × List String) := none
  let mut seen : Array Nat := #[]
  let mut pts : Std.HashMap (Nat × Nat × Bool × Nat) Nat := {}
  for file in files do
    for line in ← IO.FS.lines file do
      let f := line.splitOn "\t"
      match f with
      | "PART" :: k :: m :: a :: b :: seed :: n :: cap :: specs =>
        let h := (a, b, seed.toNat!, n.toNat!, cap.toNat!, m.toNat!, specs)
        if let some h0 := head then
          if h0 != h then throw <| IO.userError s!"{file} 的设置和前面的不一样"
        head := some h
        if seen.contains k.toNat! then throw <| IO.userError s!"第 {k} 段出现了两次"
        seen := seen.push k.toNat!
      | ["GAME", i, j, af, k, p] =>
        let key := (i.toNat!, j.toNat!, af == "1", k.toNat!)
        if pts.contains key then throw <| IO.userError s!"{file}：同一局出现了两次 {line}"
        pts := pts.insert key p.toNat!
      | _ => pure ()
  let some (a, b, seed, n, cap, m, specs) := head | throw <| IO.userError "没有 PART 行"
  if seen.size != m then throw <| IO.userError s!"只有 {seen.size} 段，应该有 {m} 段"
  let nd := (poolOfSpecs specs).length
  let chunk := 10
  let bs := batchSpecs nd n chunk (decksOfSpecs specs)
  let want := ((bs.map fun (i, j, f, _) => (i, j, f)).eraseDups.length) * n
  if pts.size != want then throw <| IO.userError s!"有 {pts.size} 局，应该有 {want} 局"
  let results : List Batch := bs.map fun (i, j, f, c) => Id.run do
    let mut cell : Cell := { i, j, aFirst := f }
    let mut games : Array ((Nat × Nat × Nat) × Nat) := #[]
    for k in [c * chunk : min n (c * chunk + chunk)] do
      let p := pts.getD (i, j, f, k) 0
      games := games.push ((if f then (i, j, k) else (j, i, k)), p)
      match p with
      | 2 => cell := { cell with w := cell.w + 1 }
      | 1 => cell := { cell with d := cell.d + 1 }
      | _ => cell := { cell with l := cell.l + 1 }
    return (cell, games)
  report out a b specs seed n cap results

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  if let some f := args.find? (·.startsWith "from=") then
    mergeMain out ((f.drop 5).toString.splitOn ",")
    return
  let part : Option (Nat × Nat) ← match args.find? (·.startsWith "part=") with
    | none => pure none
    | some p => match ((p.drop 5).toString.splitOn "/").map String.toNat? with
      | [some k, some m] => if k < m then pure (some (k, m)) else throw <| IO.userError s!"{p}：K 要小于 M"
      | _ => throw <| IO.userError s!"{p}：应该是 part=K/M"
  let args := args.filter fun a => !a.startsWith "part="
  let (cap, args) := turnsArg args
  let specs := args.filter fun a => a.startsWith "models=" || a.startsWith "nets=" || a.startsWith "pool=" || a.startsWith "decks="
  let args := args.filter fun a => !a.startsWith "decks="
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => throw <| IO.userError e
  let (sets, args) ← modelsArg args
  let (nets, args) ← netsArg args
  match (args.head? >>= (agentOfNet · sets nets)), ((args.drop 1).head? >>= (agentOfNet · sets nets)) with
  | some aa, some ab =>
    let n := ((args.drop 2).head? >>= String.toNat?).getD 80
    let seed := ((args.drop 3).head? >>= String.toNat?).getD 0
    if seed == 0 then
      out.putStrLn "要给出基准种子（写在 data/bench/PREREG.md 里的那个）"
      return
    let chunk := 10
    let (pk, pm) := part.getD (0, 1)
    let mine := (batchSpecs ds.length n chunk (decksOfSpecs specs)).zipIdx.filterMap fun (s, idx) =>
      if idx % pm == pk then some s else none
    let jobs := mine.map fun (i, j, f, c) => Task.spawn fun _ => Id.run do
        let mut cell : Cell := { i, j, aFirst := f }
        let mut games : Array ((Nat × Nat × Nat) × Nat) := #[]
        match ds[i]?, ds[j]? with
        | some a, some b =>
          for k in [c * chunk : min n (c * chunk + chunk)] do
            let g := if f then benchRng seed i j k ds.length else benchRng seed j i k ds.length
            let (r, _) := if f then game g a b aa ab cap else game g b a ab aa cap
            let pts := aPoints f r
            -- 这副牌：（先手的牌组，后手的牌组，局号）
            games := games.push ((if f then (i, j, k) else (j, i, k)), pts)
            match pts with
            | 2 => cell := { cell with w := cell.w + 1 }
            | 1 => cell := { cell with d := cell.d + 1 }
            | _ => cell := { cell with l := cell.l + 1 }
        | _, _ => pure ()
        return (cell, games)
    if part.isSome then
      out.putStrLn ("\t".intercalate (["PART", toString pk, toString pm, args.head!, args[1]!, toString seed, toString n, toString cap] ++ specs))
      for ((i, j, f, c), job) in mine.zip jobs do
        let (_, gs) := job.get
        for ((_, p), k) in gs.toList.zip ((List.range n).drop (c * chunk)) do
          out.putStrLn s!"GAME\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{p}"
        out.flush
      return
    report out args.head! args[1]! specs seed n cap (jobs.map Task.get)
  | _, _ => out.putStrLn "用法：bench A B [每一格每种先后手的局数] 种子 [turns=N] [models=…] [nets=…] [pool=16] [decks=编号,…] [part=K/M]；或者 bench from=文件,…"

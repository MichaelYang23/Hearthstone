import Hearthstone.Sim

/-!
用自我对战给每套牌调出自己的打法（局面分的权重）：
`lake exe tune [每个对手每种先后手的局数] [轮数] [随机种子] [断点文件]`
（加上 `turns=N` 就是每局最多 `N` 个回合，默认 89；`Agents.lean` 里调好的权重是在 60 个回合的上限下调的，要重现就加 `turns=60`）。

「这套牌怎么赢」体现在权重上：比如快攻牌应该更看重对方英雄的生命值、不太在乎对方的随从，
控制牌应该更看重解掉对方的随从（尤其是攻击力）、保住自己的生命值。这里不预先规定，
而是让每套牌自己从对局里学：

* 每套牌一组权重（`Agent.plans`），起点都是默认权重乘 4（`Weights.scale`，赢的分也乘；乘一个正数不改变 AI 的任何决定，见 `score_scale`，
  乘 4 是为了能做小的调整）。
* **逐个坐标爬山**，一轮依次调每一套牌 `D`：对每一个权重，试着加一步，不行就减一步；行的话沿同一个方向再试，最多三步。
  第一轮一步是当前值的一半，之后是四分之一（至少 1）。
* 「行」的判断用**成对的对局**：`D` 打其他三套牌，先手、后手各 `n` 局，新权重和旧权重打**开局完全相同**的两组对局
  （第 `k` 局的随机数只和种子、局号有关，见 `gameRng`），对手用它们当前的权重。
  两组结果逐局相减（赢 2 分、平 1 分、输 0 分），差的和 `S`、差的平方和 `Q`，要求 `S > 0` 而且 `4S² ≥ 25Q`
  （差的平均值至少是它的标准误差的 2.5 倍，偶然通过的概率大约 0.6%）才换。开局相同可以消掉「发牌好坏」带来的大部分噪声。
  每次比较用新的种子，免得调出来的权重只适合某几个种子。
* 一轮里哪套牌的权重都没换就停。

调权重用的是整回合搜索 AI（比考虑对手的 AI 快十几倍）；调完再用考虑对手的 AI、用没用过的种子单独验证。
**这一步的结果是统计结论**：2.5 倍标准误差的门槛挡不住所有的偶然，一轮试两百次左右，总会有一两次偶然通过。
-/

open Hearthstone.Sim

/-- 要调的权重的名字、取值和修改。四套牌里没有风怒、复生、吸血、剧毒，这几个权重不调。 -/
def fields : List (String × (Weights → Int) × (Weights → Int → Weights)) :=
  [ ("atk", (·.atk), fun w v => { w with atk := v }),
    ("hp", (·.hp), fun w v => { w with hp := v }),
    ("oppAtk", (·.oppAtk), fun w v => { w with oppAtk := v }),
    ("oppHp", (·.oppHp), fun w v => { w with oppHp := v }),
    ("taunt", (·.taunt), fun w v => { w with taunt := v }),
    ("shield", (·.shield), fun w v => { w with shield := v }),
    ("deathrattle", (·.deathrattle), fun w v => { w with deathrattle := v }),
    ("spellDamage", (·.spellDamage), fun w v => { w with spellDamage := v }),
    ("trigger", (·.trigger), fun w v => { w with trigger := v }),
    ("aura", (·.aura), fun w v => { w with aura := v }),
    ("weapon", (·.weapon), fun w v => { w with weapon := v }),
    ("hand", (·.hand), fun w v => { w with hand := v }),
    ("secret", (·.secret), fun w v => { w with secret := v }),
    ("life", (·.life), fun w v => { w with life := v }),
    ("life15", (·.life15), fun w v => { w with life15 := v }),
    ("life8", (·.life8), fun w v => { w with life8 := v }),
    ("oppLife", (·.oppLife), fun w v => { w with oppLife := v }),
    ("oppLife15", (·.oppLife15), fun w v => { w with oppLife15 := v }),
    ("oppLife8", (·.oppLife8), fun w v => { w with oppLife8 := v }) ]

def showWeights (w : Weights) : String :=
  " ".intercalate (fields.map fun (n, get, _) => s!"{n}={get w}")

/-- 第 `k` 局的随机数：只和种子、局号有关 -/
def gameRng (seed : Nat) (k : Nat) : Rng :=
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat k * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 一局里牌组 `d` 的得分：赢 2，平 1，输 0 -/
def points (dFirst : Bool) : Result → Int
  | .firstWins => if dFirst then 2 else 0
  | .secondWins => if dFirst then 0 else 2
  | .draw => 1

/-- 牌组 `d` 打其他每一套牌，先手、后手各 `n` 局，返回每一局 `d` 的得分（顺序固定） -/
def fieldGames (seed : Nat) (ag : Agent) (d : Deck) (n : Nat) (cap : Nat := turnCap) : Array Int :=
  let chunk := 10
  let others := decks.zipIdx.filter fun (e, _) => e.name != d.name
  let jobs := others.flatMap fun (e, j) => [true, false].flatMap fun first =>
    (List.range ((n + chunk - 1) / chunk)).map fun c => Task.spawn fun _ => Id.run do
      let mut out : Array Int := #[]
      for k in [c * chunk : min n (c * chunk + chunk)] do
        let g := gameRng seed (k * 20 + j * 2 + (if first then 0 else 1))
        let (r, _) := if first then game g d e ag ag cap else game g e d ag ag cap
        out := out.push (points first r)
      return out
  jobs.foldl (fun acc t => acc ++ t.get) #[]

/-- 换牌组 `d` 的权重 -/
def setPlan (plans : List (String × Weights)) (d : Deck) (w : Weights) : List (String × Weights) :=
  plans.map fun (n, v) => if n == d.name then (n, w) else (n, v)

/-- 断点：每调完一套牌写一次。第一行是「第几轮（从 0 数） 第几套牌（从 0 数） 用过几个种子 这一轮换过没有（1/0）」，
后面每行是一套牌的权重（按 `fields` 的顺序；没有调的权重是默认值乘 4）。 -/
def saveCheckpoint (path : System.FilePath) (r di k : Nat) (changed : Bool)
    (plans : List (String × Weights)) : IO Unit := do
  let head := s!"{r} {di} {k} {if changed then 1 else 0}"
  let rows := plans.map fun (_, w) => " ".intercalate (fields.map fun (_, get, _) => toString (get w))
  IO.FS.writeFile path ("\n".intercalate (head :: rows) ++ "\n")

def loadCheckpoint (path : System.FilePath) :
    IO (Option (Nat × Nat × Nat × Bool × List (String × Weights))) := do
  if !(← path.pathExists) then return none
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "")
  match lines with
  | head :: rows =>
    match (head.splitOn " ").map String.toNat? with
    | [some r, some di, some k, some c] =>
      if rows.length != decks.length then return none
      let parse (row : String) : Weights :=
        let vs := (row.splitOn " ").filterMap String.toInt?
        (fields.zip vs).foldl (fun w ((_, _, set), v) => set w v) (Weights.scale 4 {})
      return some (r, di, k, c == 1, (decks.zip rows).map fun (d, row) => (d.name, parse row))
    | _ => return none
  | [] => return none

/-- `lake exe tune [n] [轮数] [种子] [断点文件]`：给了断点文件就每调完一套牌写一次断点，文件已经存在就从断点接着调
（调权重是确定的：接着调和一口气调完结果一样）。 -/
def main (args : List String) : IO Unit := do
  let (cap, args) := turnsArg args
  let n := (args.head? >>= String.toNat?).getD 100
  let rounds := ((args.drop 1).head? >>= String.toNat?).getD 3
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 9000
  let ckpt : Option System.FilePath := (args.drop 3).head?.map (⟨·⟩)
  let out ← IO.getStdout
  let mk (plans : List (String × Weights)) : Agent := { level := .search, plans := plans }
  let mut plans : List (String × Weights) := decks.map fun d => (d.name, Weights.scale 4 {})
  let mut k := 0
  -- 从断点接着调：第 r0 轮的前 done 套牌已经调完
  let mut r0 := 0
  let mut done := 0
  let mut changed0 := false
  match ckpt with
  | some path =>
    match ← loadCheckpoint path with
    | some (r, di, k', c, ps) =>
      r0 := r; done := di + 1; k := k'; changed0 := c; plans := ps
      out.putStrLn s!"从断点接着调：第 {r + 1} 轮，已经调完 {di + 1} 套牌，用过 {k'} 个种子"
    | none => out.putStrLn s!"起点（每套牌一样）：{showWeights (Weights.scale 4 {})}"
  | none => out.putStrLn s!"起点（每套牌一样）：{showWeights (Weights.scale 4 {})}"
  for r in [r0:rounds] do
    let mut changed := if r == r0 then changed0 else false
    for (d, di) in decks.zipIdx do
      if r == r0 && di < done then continue
      for (name, get, set) in fields do
        for dir in [1, -1] do
          let mut moved := false
          for _ in [0:3] do
            let w := (plans.lookup d.name).getD {}
            let v := get w
            let step : Int := max 1 (v / (if r == 0 then 2 else 4))
            let v' := v + dir * step
            if v' < 0 then break
            let cand := setPlan plans d (set w v')
            let s := seed + k
            k := k + 1
            let base := fieldGames s (mk plans) d n cap
            let new := fieldGames s (mk cand) d n cap
            let diffs : Array Int := (base.zip new).map fun (x, y) => y - x
            let sum := diffs.foldl (· + ·) 0
            let sq := diffs.foldl (fun a x => a + x * x) 0
            let ok := sum > 0 && 4 * sum * sum ≥ 25 * sq
            let tot := 2 * base.size
            out.putStrLn s!"第 {r + 1} 轮 {d.name} {name} {v} → {v'}：旧 {base.foldl (· + ·) 0}/{tot}，新 {new.foldl (· + ·) 0}/{tot}，差 {sum}，差的平方和 {sq}{if ok then "，换" else ""}"
            out.flush
            if ok then
              plans := cand
              changed := true
              moved := true
            else break
          if moved then break
      out.putStrLn s!"第 {r + 1} 轮 {d.name}：{showWeights ((plans.lookup d.name).getD {})}"
      out.flush
      if let some path := ckpt then saveCheckpoint path r di k changed plans
    if !changed then break
  out.putStrLn "结果："
  for (name, w) in plans do
    out.putStrLn s!"  (\"{name}\", {repr w}),"

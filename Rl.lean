import Hearthstone.Net

/-!
# 给网络造训练数据（`lake exe rl`）

* `rl teacher 种子 局数 part=K/M out=前缀`：双方都用 `pfull-look:12:8` 自我对战（蒸馏的老师），
  记下每个决策点每个候选计划执行完的局面的特征和 8 个世界的平均胜率。
* `rl self 种子 局数 part=K/M out=前缀 nets=cur:文件,init:文件`：PPO 的一批对局。
  对局按 `n²` 局一块（`n` 是牌组数，每块 `n²` 种组合各一局），第 `t / n²` 块模 3：
  0 是双方都用 `cur`（按概率抽计划，双方的决策点都记），1 是 `cur` 先手打 `init`，2 是 `cur` 后手打 `init`
  （`cur` 按概率抽、记决策点；`init` 按分最高的选、不记）。
* `rl expert 种子 局数 part=K/M out=前缀 nets=cur:文件[,val:文件] [k=4] [branch=1]`：专家迭代的老师（`Net.lean` 的 `expertPlan`）自我对战：
  双方都用网络 `cur` 加推演（`base` 的 `:12:8`，网络按自己的概率抽 `k` 个计划去推演，`k` 至少是 2），
  记下每个决策点全部候选计划的特征、选了第几个、推演过的计划的平均胜率（没推演的是 `NaN`）。
  给了 `val`，推演最后的打分用这个价值网络（`rolloutEval`，第 10 条）。
  另外写一份价值网络的训练数据（`前缀.v.bin`、`前缀.v.idx`，见下）：每个回合开始时轮到的一方的局面特征（`gameLogV`）。
  加 `branch=1` 时再写一份反事实分支的数据（`前缀.c.bin`、`前缀.c.idx`）：每个决策点推演过的每个计划都在真实的对局里执行，
  双方都只用网络 `cur`（按分最高的选）打到结束，记下自己的下一个回合开始的局面和这个分支的结果（`branchOut`）。
* 三种模式都可以加：`pool=16` 用十六套牌（网络的输入按十六套牌编码，`enc16`）；
  `models=名字:文件` 读胜率系数；`base=AI` 是老师、候选计划和 `lin` 用的 AI（默认 `pfull-look`，
  比如 `base=q-look models=q:data/models/q16-5601.full.tsv`），老师是它的 `:12:8`。

第 `t` 局（`t` 从 0 数到 `局数 − 1`，只跑 `t mod M = K` 的）用第 `(t mod n²) / n` 套牌打第 `t mod n` 套，
随机数由种子和 `t` 决定（和对局程序的 `benchRng` 同一种算法），所以分段跑的结果和一次跑完一样。
八套牌、`base` 默认时和加这些参数以前逐字节相同。

输出两个文件：`前缀.bin` 是 32 位浮点数（小端），每个决策点依次是决策前的局面的特征和每个候选计划的特征
（每组的个数是 `.idx` 第一行的输入数）；`前缀.idx` 每个决策点一行：`局号 是不是先手(1/0) 候选数 选了第几个 这一方的得分(赢 2、平 1、输 0) 目标`
（目标是逗号分开的平均胜率，没有时是 `-`）。第一行是 `inputs 输入数`。写完才改成正式的文件名。
`expert` 模式的价值数据格式一样，每个回合开始是一行，候选数是 0：
`局号 是不是先手 0 0 这一方的得分 - 第几个回合（从 0 数）`；`.v.bin` 里每行是这一方的局面特征。
`.c.bin`、`.c.idx` 的格式也一样，每个分支一行，行尾多三列：
`局号 是不是先手 0 0 这个分支里这一方的得分 - 做决定的回合 这一局的第几个决策点 推演过的计划里的第几个 是不是老师选的(1/0)`。
`.bin`、`.idx` 和加价值数据以前逐字节相同；`.bin`、`.idx`、`.v.bin`、`.v.idx` 加不加 `branch=1` 都一样。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Value Hearthstone.Net

def gameRng (seed t : Nat) : Rng :=
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat (t + 7777777) * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

def points (first : Bool) : Result → Nat
  | .firstWins => if first then 2 else 0
  | .secondWins => if first then 0 else 2
  | .draw => 1

def showF (x : Float) : String := toString x

/-- 第 `t` 局的反事实分支用的种子（和这一局的随机数分开） -/
def branchSeed (seed t : Nat) : UInt64 := (gameRng seed t).state ^^^ 0xA5A5A5A55A5A5A5A

def main (args : List String) : IO UInt32 := do
  let opt (k : String) : Option String := (args.find? (·.startsWith (k ++ "="))).map fun a => (a.drop (k.length + 1)).toString
  let (nets, args) ← netsArg args
  let (sets, args) ← modelsArg args
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  let enc := encFor ds
  let nd := ds.length
  let baseName := (opt "base").getD "pfull-look"
  let pos := args.filter fun a => !a.contains '='
  let some out := opt "out" | IO.eprintln "要给 out=前缀"; return 2
  let (pk, pm) := match ((opt "part").getD "0/1").splitOn "/" |>.map String.toNat? with
    | [some k, some m] => if k < m then (k, m) else (0, 0)
    | _ => (0, 0)
  if pm == 0 then IO.eprintln "part=K/M 写错了"; return 2
  match pos with
  | [mode, seedS, gamesS] =>
    let some seed := seedS.toNat? | IO.eprintln "种子要是自然数"; return 2
    let some games := gamesS.toNat? | IO.eprintln "局数要是自然数"; return 2
    let some base := agentOf (baseName ++ ":12:8") sets | IO.eprintln s!"不认识的 AI：{baseName}"; return 2
    let teacher := teacherTurnFn enc base
    let (learner, opp) ← match mode with
      | "teacher" => pure (teacher, teacher)
      | "expert" =>
        let some cur := nets.lookup "cur" | throw (IO.userError "expert 要给 nets=cur:文件")
        if cur.enc.nInputs != enc.nInputs then throw (IO.userError "网络的输入个数和牌池对不上")
        let vnet := nets.lookup "val"
        if let some v := vnet then
          if v.enc.nInputs != enc.nInputs then throw (IO.userError "价值网络的输入个数和牌池对不上")
        let some k := ((opt "k").getD "4").toNat? | throw (IO.userError "k= 要是自然数")
        if k < 2 then throw (IO.userError "k 至少是 2")
        let t := expertTurnFn base cur k vnet
        pure (t, t)
      | "self" =>
        match nets.lookup "cur", nets.lookup "init" with
        | some cur, some init =>
          let ag := { base with look := { base.look with worlds := 3 } }
          pure (netTurnFn ag cur true, netTurnFn ag init false)
        | _, _ => throw (IO.userError "self 要给 nets=cur:文件,init:文件")
      | _ => throw (IO.userError s!"不认识的模式：{mode}")
    let hb ← IO.FS.Handle.mk (out ++ ".bin.part") .write
    let hi ← IO.FS.Handle.mk (out ++ ".idx.part") .write
    hi.putStrLn s!"inputs\t{enc.nInputs}"
    -- 价值数据（只有 expert 模式写）
    let withV := mode == "expert"
    let hvb ← if withV then some <$> IO.FS.Handle.mk (out ++ ".v.bin.part") .write else pure none
    let hvi ← if withV then some <$> IO.FS.Handle.mk (out ++ ".v.idx.part") .write else pure none
    if let some h := hvi then h.putStrLn s!"inputs\t{enc.nInputs}"
    -- 反事实分支（只有 expert 模式加 branch=1 时写）：双方都只用网络 `cur`
    let withC := withV && (opt "branch") == some "1"
    if (opt "branch").isSome && !withC then throw (IO.userError "branch=1 只能用在 expert 模式")
    let playout : Option TurnFn := if withC then (nets.lookup "cur").map (netTurnFn base · false) else none
    let hcb ← if withC then some <$> IO.FS.Handle.mk (out ++ ".c.bin.part") .write else pure none
    let hci ← if withC then some <$> IO.FS.Handle.mk (out ++ ".c.idx.part") .write else pure none
    if let some h := hci then h.putStrLn s!"inputs\t{enc.nInputs}"
    let mut nDec := 0
    let mut nVal := 0
    let mut nBr := 0
    for t in [0:games] do
      if t % pm != pk then continue
      let (i, j) := ((t % (nd * nd)) / nd, t % nd)
      let some a := ds[i]? | continue
      let some b := ds[j]? | continue
      -- 第 `t` 局谁先手、两边各用哪个
      let (ta, tb, logA, logB) :=
        if mode != "self" || (t / (nd * nd)) % 3 == 0 then (learner, learner, true, true)
        else if (t / (nd * nd)) % 3 == 1 then (learner, opp, true, false)
        else (opp, learner, false, true)
      let (r, decs, vals, brs) := if withV then
          gameLogV (gameRng seed t) a b ta tb (stateFeatures enc (base.evalFor a b) a.name b.name)
            (stateFeatures enc (base.evalFor b a) b.name a.name) (branch := playout.map fun p => (p, p, branchSeed seed t))
        else
          let (r, decs) := gameLog (gameRng seed t) a b ta tb
          (r, decs, #[], #[])
      if let (some hc, some hd) := (hcb, hci) then
        let mut cb := ByteArray.empty
        for br in brs do
          cb := pushFeats cb br.feats
          hd.putStrLn s!"{t}\t{if br.first then 1 else 0}\t0\t0\t{points br.first br.result}\t-\t{br.turn}\t{br.dec}\t{br.plan}\t{if br.chosen then 1 else 0}"
          nBr := nBr + 1
        hc.write cb
      if let (some hv, some hw) := (hvb, hvi) then
        let mut vb := ByteArray.empty
        for (x, first, turn) in vals do
          vb := pushFeats vb x
          hw.putStrLn s!"{t}\t{if first then 1 else 0}\t0\t0\t{points first r}\t-\t{turn}"
          nVal := nVal + 1
        hv.write vb
      let mut bytes := ByteArray.empty
      for (d, first) in decs do
        if (first && !logA) || (!first && !logB) then continue
        bytes := d.cands.foldl pushFeats (pushFeats bytes d.state)
        let tgt := if d.target.isEmpty then "-" else ",".intercalate (d.target.toList.map showF)
        hi.putStrLn s!"{t}\t{if first then 1 else 0}\t{d.cands.size}\t{d.chosen}\t{points first r}\t{tgt}"
        nDec := nDec + 1
      hb.write bytes
    hb.flush
    hi.flush
    if let (some hv, some hw) := (hvb, hvi) then
      hv.flush
      hw.flush
      IO.FS.rename (out ++ ".v.bin.part") (out ++ ".v.bin")
      IO.FS.rename (out ++ ".v.idx.part") (out ++ ".v.idx")
    if let (some hc, some hd) := (hcb, hci) then
      hc.flush
      hd.flush
      IO.FS.rename (out ++ ".c.bin.part") (out ++ ".c.bin")
      IO.FS.rename (out ++ ".c.idx.part") (out ++ ".c.idx")
    IO.FS.rename (out ++ ".bin.part") (out ++ ".bin")
    IO.FS.rename (out ++ ".idx.part") (out ++ ".idx")
    IO.println s!"{mode} 第 {pk}/{pm} 段：{nDec} 个决策点{if withV then s!"，{nVal} 个回合开始的局面" else ""}{if withC then s!"，{nBr} 个反事实分支" else ""}"
    return 0
  | _ =>
    IO.eprintln "用法：rl teacher 种子 局数 part=K/M out=前缀；rl self 种子 局数 part=K/M out=前缀 nets=cur:文件,init:文件；rl expert 种子 局数 part=K/M out=前缀 nets=cur:文件[,val:文件] [k=4] [branch=1]；都可以加 pool=16 models=名字:文件 base=AI"
    return 2

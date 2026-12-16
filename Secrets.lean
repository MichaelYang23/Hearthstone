import Hearthstone.Net

/-!
# 奥秘猜不准时的斩杀检查（`lake exe secrets`）

`lake exe secrets A B [每一格每种先后手的局数] 种子 [cap=N] [hp=N] [prob=1] [hist=1] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]`：
和 `bench` 打同一组对局（同样的种子、牌组、局号就是同一局）。每个回合开始、轮到的一方还没动的时候，
和 `lake exe lethal` 一样，把看不到的部分补全一次（`determinize`，用另外的随机数，不影响对局）。
对手的生命加护甲不超过 `hp`（默认 30），而且补全的局面里对手的奥秘有不止一种可能
（`Hidden.secretWorldsOf` 不止一个世界）时，查：

* `xl-` 的 AI 在这个补全的局面上会打哪一串斩杀：`findLethalAI` 找到的（1），没找到时 `exactLethal`（不靠抽牌）找到的（2），
  都没找到（0）；
* 这一串在每个可能的世界里是不是都是斩杀（1/0）；
* 这一串在「补全的局面换上对手真正的奥秘」上是不是斩杀（1/0）：只看奥秘猜得对不对，别的看不到的部分用补全的；
* 万全之策（`Hidden.robustExact`，在拿掉自己牌库的世界里，最多试 `cap` 次动作，默认 10 万）：1 有、0 没有、2 不知道，试了几次；
* 换上真正的奥秘的局面上有没有斩杀（`exactLethal`，不靠抽牌）：1 有、0 没有、2 不知道。

再让 AI 打这一回合，记下轮到的一方这一回合赢了没有。每个查过的回合输出一行 `SEC`：
牌组、局号、第几个回合、轮到谁、对手的生命加护甲、世界数、对手真正的奥秘在不在这些世界里（1/0），
接着是上面五项（第四项两个数），最后是这一回合赢了没有（1/0）。

加 `prob=1` 时（第 14 条），在「这一回合赢了没有」前面再加五项（带权重的世界见 `Sim.secretWeights`）：
全部权重；斩杀成功的概率最大的打法（`Hidden.probExact`，最多试 `cap` 次动作）：1 有结论、2 不知道，
它的权重之和（不知道时是 0），试了几次；`xl-` 那一串（没有时是 0）斩杀的世界的权重之和。
不加 `prob=1` 时，输出和以前一样。

加 `hist=1` 时（第 15 条），对手的奥秘可能是哪几组跟着对局的经过更新（`SecretBelief.lean`）：查之前先整理真实的局面上记着的组
（`prepBelief`；记录由名字前加 `xh-` 的 AI 维护），补全用 `determinizeH`，上面所有的「每个世界」都换成按记录筛过的世界
（`Hidden.beliefWorlds`，第一项世界数也是筛过的）。还是只查筛之前不止一个世界的回合（和不加时一样的回合）。
在「这一回合赢了没有」前面再加两项：筛之前的世界数；对手真正的奥秘在不在记着的组里（1/0，检查记录没有去掉真正的奥秘）。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

/-- 和 `bench` 一样的随机数 -/
def secRng (seed i j k : Nat) (nd : Nat) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

def answerCode : Hearthstone.LethalAnswer → Nat
  | .found _ => 1
  | .none => 0
  | .unknown => 2

/-- 查一个回合开始：`s` 是真实的局面，`d` 是补全的局面。返回这一行要写的数（世界只有一个时是 `none`） -/
def checkSecrets (cap : Nat) (prob hist : Bool) (s d : State) : Option String :=
  let wsAll := Hidden.secretWorldsOf d
  let ws := if hist then (match Hidden.beliefWorlds d with | [] => wsAll | f => f) else wsAll
  if wsAll.length ≤ 1 then none
  else
    let trueIn := ws.any (·.opp.secrets == s.opp.secrets)
    let dt : State := { d with opp := { d.opp with secrets := s.opp.secrets } }
    -- `xl-` 会打的那一串，和它在每个世界里、在换上真正的奥秘的局面上是不是斩杀
    let (src, rob, tru, xl) : Nat × Bool × Bool × List Action :=
      match findLethalAI d with
      | some l => (1, ws.all (·.isLethal l), dt.isLethal l, l)
      | none =>
        match (exactLethal cap d.noDraw).1 with
        | .found l => (2, ws.all (·.noDraw.isLethal l), dt.noDraw.isLethal l, l)
        | _ => (0, false, false, [])
    let (r, rn) := Hidden.robustExact cap (ws.map State.noDraw)
    let (te, _) := exactLethal cap dt.noDraw
    let b (x : Bool) := if x then 1 else 0
    let row := s!"{ws.length}\t{b trueIn}\t{src}\t{b rob}\t{b tru}\t{answerCode r}\t{rn}\t{answerCode te}"
    let row := if !prob then row
    else
      let ww := secretWeights d hist
      let (pr, pn) := Hidden.probExact cap ww
      let (pc, pv) : Nat × Nat := match pr with
        | some (v, _) => (1, v)
        | none => (2, 0)
      let xw := if src == 0 then 0 else Hidden.totalW (ww.filter fun x => x.1.isLethal xl)
      s!"{row}\t{Hidden.totalW ww}\t{pc}\t{pv}\t{pn}\t{xw}"
    if !hist then some row
    else
      let inB := match s.opp.secretBelief with
        | some bs => bs.contains s.opp.secrets
        | none => false
      some s!"{row}\t{wsAll.length}\t{b inB}"

/-- 打一局，`a` 先手由 `aa` 操作，`b` 后手由 `ab` 操作；每个回合开始时查。返回查过的回合的一行（还没加牌组和局号） -/
def secretsGame (cap hp : Nat) (prob hist : Bool) (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat) : Array String := Id.run do
  let (s0, g0) := setup g a b
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut rows : Array String := #[]
  for t in [0:turns] do
    if (resultOf s first).isSome then break
    let oppHp := s.opp.hero.hp + s.opp.hero.armor
    let oppDeck := if first then b else a
    -- `hist`：真实的局面上记着的组先整理一下（和 `xh-` 的 AI 轮到自己时一样），补全只抽对得上的
    let sh := if hist then prepBelief oppDeck s else s
    let (d, _) := (if hist then determinizeH else determinize) oppDeck ⟨stateKey s ^^^ 0x1F2E3D4C5B6A7988⟩ sh
    let row := if oppHp ≤ hp then checkSecrets cap prob hist sh d else none
    let (s', g', _) := if first then aa.turn a b g s else ab.turn b a g s
    let won := s'.oppDead && !s'.meDead
    if let some r := row then
      rows := rows.push s!"{t}\t{if first then 1 else 0}\t{oppHp}\t{r}\t{if won then 1 else 0}"
    if (resultOf s' first).isSome then break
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
  let num (key : String) (dflt : Nat) : Nat :=
    ((args.find? (·.startsWith (key ++ "="))).bind fun a => (a.drop (key.length + 1)).toString.toNat?).getD dflt
  let cap := num "cap" 100000
  let hp := num "hp" 30
  let prob := num "prob" 0 == 1
  let hist := num "hist" 0 == 1
  let args := args.filter fun a =>
    !a.startsWith "part=" && !a.startsWith "cap=" && !a.startsWith "hp=" && !a.startsWith "prob=" && !a.startsWith "hist="
  let (turns, args) := turnsArg args
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => throw <| IO.userError e
  let (sets, args) ← modelsArg args
  let (nets, args) ← netsArg args
  match (args.head? >>= (agentOfNet · sets nets)), ((args.drop 1).head? >>= (agentOfNet · sets nets)) with
  | some aa, some ab =>
    let n := ((args.drop 2).head? >>= String.toNat?).getD 20
    let seed := ((args.drop 3).head? >>= String.toNat?).getD 0
    if seed == 0 then
      out.putStrLn "要给出种子"
      return
    let chunk := 10
    let (pk, pm) := part.getD (0, 1)
    let specs := (List.range ds.length).flatMap fun i => (List.range ds.length).flatMap fun j =>
      [true, false].flatMap fun f => (List.range ((n + chunk - 1) / chunk)).map fun c => (i, j, f, c)
    let mine := specs.zipIdx.filterMap fun (x, idx) => if idx % pm == pk then some x else none
    let jobs := mine.map fun (i, j, f, c) => Task.spawn fun _ => Id.run do
        let mut rows : Array String := #[]
        match ds[i]?, ds[j]? with
        | some a, some b =>
          for k in [c * chunk : min n (c * chunk + chunk)] do
            let g := if f then secRng seed i j k ds.length else secRng seed j i k ds.length
            let rs := if f then secretsGame cap hp prob hist g a b aa ab turns
              else secretsGame cap hp prob hist g b a ab aa turns
            for r in rs do
              rows := rows.push s!"SEC\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{r}"
        | _, _ => pure ()
        return rows
    out.putStrLn (s!"SECRETS\t{pk}\t{pm}\t{args.head!}\t{args[1]!}\t{seed}\t{n}\t{turns}\tcap={cap}\thp={hp}"
      ++ (if prob then "\tprob=1" else "") ++ (if hist then "\thist=1" else ""))
    for job in jobs do
      for r in job.get do
        out.putStrLn r
      out.flush
  | _, _ => out.putStrLn "用法：secrets A B [每一格每种先后手的局数] 种子 [cap=N] [hp=N] [prob=1] [hist=1] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]"

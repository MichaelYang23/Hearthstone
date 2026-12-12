import Hearthstone.Net

/-!
# 斩杀检查（`lake exe lethal`）

`lake exe lethal A B [每一格每种先后手的局数] 种子 [cap=N] [hp=N] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]`：
和 `bench` 打同一组对局（同样的种子、牌组、局号就是同一局），每个回合开始、轮到的一方还没动的时候，
在两个局面上各查一次斩杀：

* **真实的局面**（看得到对手的手牌、奥秘和自己牌库的顺序）；
* **补全的局面**：和 AI 一样，把看不到的部分随机补全一次（`determinize`，用另外的随机数，不影响对局）。

每个局面查两种：对局的 AI 一直用的 `findLethalAI`，和带记忆的完整判定 `exactLethal`（最多试 `cap` 个局面，默认 10 万）。
完整的判定和 `xl-` 的 AI 一样，在拿掉自己牌库的局面上查（`State.noDraw`：不靠抽牌的斩杀）。
对手的生命加护甲大于 `hp` 时不查（默认 30，和 `xl-` 一样）。`show=1` 时把补全的局面上找到、这回合却没赢的斩杀写出来（`SHOW` 行）。查完再让 AI 打这一回合，记下这一回合轮到的一方有没有赢。
每个回合输出一行 `TURN`：牌组、局号、第几个回合、轮到谁、对手的生命加护甲，
真实的局面上 `findLethalAI` 找到没有（1/0）、`exactLethal` 的结果（1 有斩杀、0 没有、2 不知道）和试了几个局面，
补全的局面上同样三个数，最后是这一回合轮到的一方有没有赢（1/0）。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

/-- 和 `bench` 一样的随机数 -/
def lethalRng (seed i j k : Nat) (nd : Nat) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 查一个局面：`findLethalAI` 找到没有，`exactLethal`（不靠抽牌）的结果（1/0/2）和试了几个局面 -/
def checkState (cap : Nat) (s : State) : Bool × Nat × Nat :=
  let b := (findLethalAI s).isSome
  let (r, n) := exactLethal cap s.noDraw
  let e := match r with
    | .found _ => 1
    | .none => 0
    | .unknown => 2
  (b, e, n)

/-- 把一个斩杀写出来：局面和每一步 -/
def showLethal (s : State) (as : List Action) : Array String := Id.run do
  let mut out := #[s!"SHOW\t{playerLine "我" s.me}；法力 {s.me.mana}；手牌：{", ".intercalate (s.me.hand.map (·.name))}",
    s!"SHOW\t{playerLine "对手" s.opp}；奥秘 {s.opp.secrets.length}"]
  let mut x := s
  for a in as do
    out := out.push s!"SHOW\t  {describe x a}"
    match x.step a with
    | some y => x := y
    | none => break
  return out

/-- 打一局，`a` 先手由 `aa` 操作，`b` 后手由 `ab` 操作；每个回合开始时查斩杀。返回每个回合的一行（还没加牌组和局号） -/
def lethalGame (cap hp : Nat) (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat) (verbose : Bool := false) :
    Array String := Id.run do
  let (s0, g0) := setup g a b
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut rows : Array String := #[]
  for t in [0:turns] do
    if (resultOf s first).isSome then break
    let oppHp := s.opp.hero.hp + s.opp.hero.armor
    let check := oppHp ≤ hp
    let (tb, te, tn) := if check then checkState cap s else (false, 3, 0)
    let oppDeck := if first then b else a
    let (d, _) := determinize oppDeck ⟨stateKey s ^^^ 0x1F2E3D4C5B6A7988⟩ s
    let (db, de, dn) := if check then checkState cap d else (false, 3, 0)
    let (s', g', _) := if first then aa.turn a b g s else ab.turn b a g s
    let won := s'.oppDead && !s'.meDead
    rows := rows.push s!"{t}\t{if first then 1 else 0}\t{oppHp}\t{if tb then 1 else 0}\t{te}\t{tn}\t{if db then 1 else 0}\t{de}\t{dn}\t{if won then 1 else 0}"
    if verbose && check && de == 1 && !won then
      if let (.found l, _) := exactLethal cap d.noDraw then
        rows := rows ++ showLethal d.noDraw l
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
  let verbose := num "show" 0 == 1
  let args := args.filter fun a => !a.startsWith "part=" && !a.startsWith "cap=" && !a.startsWith "hp=" && !a.startsWith "show="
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
            let g := if f then lethalRng seed i j k ds.length else lethalRng seed j i k ds.length
            let rs := if f then lethalGame cap hp g a b aa ab turns verbose else lethalGame cap hp g b a ab aa turns verbose
            for r in rs do
              rows := rows.push (if r.startsWith "SHOW" then r else s!"TURN\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{r}")
        | _, _ => pure ()
        return rows
    out.putStrLn s!"LETHAL\t{pk}\t{pm}\t{args.head!}\t{args[1]!}\t{seed}\t{n}\t{turns}\tcap={cap}\thp={hp}"
    for job in jobs do
      for r in job.get do
        out.putStrLn r
      out.flush
  | _, _ => out.putStrLn "用法：lethal A B [每一格每种先后手的局数] 种子 [cap=N] [hp=N] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]"

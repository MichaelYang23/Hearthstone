import Hearthstone.Net

/-!
# 防守最多值多少（`lake exe defence`，只用来测量）

`lake exe defence A B [每一格每种先后手的局数] 种子 [cap=N] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]`：
和 `bench` 打同一种对局。一方在对手的回合里被打死时，回到他的上一个回合开始，看有没有别的打法能让对手下回合杀不死他
（用证明过完备的 `exactLethal`，看得到对手真正的手牌和抽到的牌，所以是防守能做到的上限）；
有的话，换成其中局面分最高的，双方接着打完几次，看他能赢多少。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

def defRng (seed i j k : Nat) (nd : Nat) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- 从轮到先手（`first`）或后手的局面 `s` 接着打完 -/
def playOn (a b : Deck) (aa ab : Agent) : Nat → Rng → State → Bool → Result
  | 0, _, _, _ => .draw
  | t + 1, g, s, first =>
    match resultOf s first with
    | some r => r
    | none =>
      let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
      match resultOf s first with
      | some r => r
      | none => playOn a b aa ab t g s.endTurn (!first)

/-- 上一个回合开始时的局面 `s`（轮到后来被打死的一方）：候选打法的个数、对手下回合一定杀不死的、不知道的，
和换成其中分最高的以后接着打 `reps` 次赢了几次 -/
def lastStand (cap reps turns : Nat) (a b : Deck) (aa ab : Agent) (first : Bool) (s : State) : String := Id.run do
  let ag := if first then aa else ab
  let ev := if first then ag.evalFor a b else ag.evalFor b a
  let (plans, g) := searchPlans ev { beam := 24, samples := 2 } 60 ⟨stateKey s ^^^ 0x9E3779B97F4A7C15⟩ s
  let mut safe : Array (State × Rat) := #[]
  let mut unk := 0
  for (p, v) in plans do
    let (x, _) := runPlan ev p g s
    if x.gameOver then continue
    let y := x.endTurn
    if y.gameOver then continue
    match (exactLethal cap y.noDraw).1 with
    | .none => safe := safe.push (y, v)
    | .unknown => unk := unk + 1
    | .found _ => pure ()
  let mut wins := 0
  let mut draws := 0
  match safe[0]? with
  | none => pure ()
  | some z =>
    let (y, _) := safe.foldl (fun m x => if x.2 > m.2 then x else m) z
    for r in [0:reps] do
      match playOn a b aa ab turns ⟨stateKey s + UInt64.ofNat (r + 1) * 0xD1B54A32D192ED03⟩ y (!first) with
      | .firstWins => if first then wins := wins + 1
      | .secondWins => if !first then wins := wins + 1
      | .draw => draws := draws + 1
  return s!"{s.me.hero.hp + s.me.hero.armor}\t{plans.size}\t{safe.size}\t{unk}\t{wins}\t{draws}"

/-- 一局：结果、打了几个回合；有一方在对手的回合里被打死时，再加上 `lastStand` -/
def defenceGame (cap reps : Nat) (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat) : String := Id.run do
  let (s0, g0) := setup g a b
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut prev : Option State := none
  for t in [0:turns] do
    if let some _ := resultOf s first then return s!"{t}\t其他"
    let (s', g', _) := if first then aa.turn a b g s else ab.turn b a g s
    if let some r := resultOf s' first then
      let killed := match r with
        | .draw => false
        | .firstWins => first
        | .secondWins => !first
      match killed, prev with
      | true, some p => return s!"{t}\t打死\t{lastStand cap reps (turns - t) a b aa ab (!first) p}"
      | _, _ => return s!"{t}\t其他"
    prev := some s
    s := s'.endTurn
    g := g'
    first := !first
  return s!"{turns}\t其他"

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let num (key : String) (d : Nat) : Nat := ((args.find? (·.startsWith key)).bind fun p => (p.drop key.length).toString.toNat?).getD d
  let cap := num "cap=" 20000
  let reps := num "reps=" 4
  let part : Option (Nat × Nat) := (args.find? (·.startsWith "part=")).bind fun p =>
    match ((p.drop 5).toString.splitOn "/").map String.toNat? with
    | [some k, some m] => some (k, m)
    | _ => none
  let args := args.filter fun a => !(a.startsWith "part=" || a.startsWith "cap=" || a.startsWith "reps=")
  let (turns, args) := turnsArg args
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => throw <| IO.userError e
  let (sets, args) ← modelsArg args
  let (nets, args) ← netsArg args
  match (args.head? >>= (agentOfNet · sets nets)), ((args.drop 1).head? >>= (agentOfNet · sets nets)) with
  | some aa, some ab =>
    let n := ((args.drop 2).head? >>= String.toNat?).getD 1
    let seed := ((args.drop 3).head? >>= String.toNat?).getD 0
    if seed == 0 then
      out.putStrLn "要给出种子"
      return
    let (pk, pm) := part.getD (0, 1)
    let specs := (List.range ds.length).flatMap fun i => (List.range ds.length).flatMap fun j =>
      [true, false].flatMap fun f => (List.range n).map fun k => (i, j, f, k)
    let mine := specs.zipIdx.filterMap fun (x, idx) => if idx % pm == pk then some x else none
    let jobs := mine.map fun (i, j, f, k) => Task.spawn fun _ =>
        match ds[i]?, ds[j]? with
        | some a, some b =>
          let r := if f then defenceGame cap reps (defRng seed i j k ds.length) a b aa ab turns
            else defenceGame cap reps (defRng seed j i k ds.length) b a ab aa turns
          s!"D\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{r}"
        | _, _ => ""
    out.putStrLn s!"DEFENCE\t{pk}\t{pm}\t{args.head!}\t{args[1]!}\t{seed}\t{n}\t{turns}\tcap={cap}\treps={reps}"
    for job in jobs do
      out.putStrLn job.get
      out.flush
  | _, _ => out.putStrLn "用法：defence A B [每一格每种先后手的局数] 种子 [cap=N] [reps=N] [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]"

import Hearthstone.Net
import Hearthstone.NoPeek

/-!
# 重新发牌，看 AI 会不会改主意（`lake exe leak`，第 19 条）

`lake exe leak A B [每一格每种先后手的局数] 种子 [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]`：
和 `bench` 打同一组对局（`A` 和 `B`）。每到 `A` 的回合开始时，把看不到的牌重新发一遍
（自己的牌库重新洗，对手的手牌、牌库、奥秘按 `A` 的记录重新抽，`determinizeH`），看得到的都不变，比较 `A` 想出来的第一个动作：

* `牌`：随机数一样，看不到的牌不一样。证明了 `xm-` 的 AI 永远一样（`Agent.turn_first`），这里检查真正运行的程序也是；
* `数`：看不到的牌一样，随机数不一样（改主意只是因为随机数）；
* `牌和数`：两样都不一样。不加 `xm-` 的 AI 直接在真实的局面上洗牌，`牌` 这一项不会是 0，
  但要是它没有得到看不到的牌的信息，`牌和数` 和 `数` 的比例应该一样；会偷看的 AI（`ph-`、`greedy`、`search`）`牌和数` 会更高。

每一局输出一行：`L 格 局 位置数 牌 数 牌和数 计划牌 计划数 计划牌和数 不对的`。前三样比较第一个动作，`计划…` 比较整个计划
（没有「想的那一部分」的 AI 只记第一个动作）；`不对的` 是重新发牌以后不满足证明的前提（`SameInfo`、`Proper`），
或者盖住时有牌不在牌表里、换成了白板（`blankCard`，证明照样成立，但是 AI 会想错）的位置数，应该是 0。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Net

def leakRng (seed i j k : Nat) (nd : Nat) : Rng :=
  let idx := (i * nd + j) * 100000 + k
  let (x, _) := (⟨UInt64.ofNat seed * 0xD1B54A32D192ED03 + UInt64.ofNat idx * 0x9E3779B97F4A7C15⟩ : Rng).next
  ⟨x⟩

/-- `A` 在局面 `s`（奥秘记录已经整理过）想出来的计划。没有「想的那一部分」的 AI（`greedy`、`search`）：真的打一回合，取第一个动作 -/
def planOf (ag : Agent) (my opp : Deck) (g : Rng) (s : State) : List Action :=
  if ag.mask then
    let (k, _) := g.next
    (ag.thinkFn my opp ⟨k⟩ (maskState my opp s)).1
  else if ag.thinks || ag.think.isSome || (ag.custom.isNone && ag.level == .look && ag.know == .list) then
    (ag.thinkFn my opp g s).1
  else ((ag.turn my opp g s).2.2.map (·.2)).take 1

/-- 盖住以后没有白板：看不到的牌都在公开的牌表里 -/
def noBlank (s : State) : Bool :=
  (s.me.deck ++ s.opp.hand ++ s.opp.deck).all (· != blankCard) && s.opp.secrets.all (· != blankCard.toSecret)

/-- 证明的前提：看到的一样（`SameInfo`），两个局面都 `Proper` -/
def premises (my opp : Deck) (s t : State) : Bool :=
  let proper (x : State) := (x.opp.deck.all fun c => !isCoin c) && decide x.opp.secrets.Nodup
  observe s == observe t && s.opp.secretBelief == t.opp.secretBelief &&
    s.opp.hand.filter isCoin == t.opp.hand.filter isCoin && s.me.deck.isPerm t.me.deck &&
    (hiddenPool opp s).isPerm (hiddenPool opp t) && proper s && proper t &&
    maskState my opp s == maskState my opp t && noBlank (maskState my opp s)

structure Tally where
  n : Nat := 0
  cards : Nat := 0
  rand : Nat := 0
  both : Nat := 0
  planCards : Nat := 0
  planRand : Nat := 0
  planBoth : Nat := 0
  bad : Nat := 0

/-- 一局：`probe` 是先手（`true`）还是后手的那一方被检查 -/
def leakGame (g : Rng) (a b : Deck) (aa ab : Agent) (probe : Bool) (turns : Nat) : Tally := Id.run do
  let (s0, g0) := setup g a b
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut t : Tally := {}
  -- 检查用的随机数和对局的分开
  let mut h : Rng := ⟨g0.state ^^^ 0x5DEECE66D⟩
  for _ in [0:turns] do
    if (resultOf s first).isSome then break
    if first == probe then
      let (ag, my, opp) := if probe then (aa, a, b) else (ab, b, a)
      let x := if ag.cfg.hist then prepBelief opp s else s
      let (y, h1) := determinizeH opp h x
      let (r1, h2) := h1.next
      let (r2, h3) := h2.next
      h := h3
      let p := planOf ag my opp ⟨r1⟩ x
      let pc := planOf ag my opp ⟨r1⟩ y
      let pr := planOf ag my opp ⟨r2⟩ x
      let pb := planOf ag my opp ⟨r2⟩ y
      let d (q : List Action) : Nat := if p.head? == q.head? then 0 else 1
      let e (q : List Action) : Nat := if p == q then 0 else 1
      t := { n := t.n + 1, cards := t.cards + d pc, rand := t.rand + d pr, both := t.both + d pb,
             planCards := t.planCards + e pc, planRand := t.planRand + e pr, planBoth := t.planBoth + e pb, bad := t.bad + (if premises my opp x y then 0 else 1) }
    let (s', g', _) := if first then aa.turn a b g s else ab.turn b a g s
    if (resultOf s' first).isSome then break
    s := s'.endTurn
    g := g'
    first := !first
  return t

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let part : Option (Nat × Nat) ← match args.find? (·.startsWith "part=") with
    | none => pure none
    | some p => match ((p.drop 5).toString.splitOn "/").map String.toNat? with
      | [some k, some m] => if k < m then pure (some (k, m)) else throw <| IO.userError s!"{p}：K 要小于 M"
      | _ => throw <| IO.userError s!"{p}：应该是 part=K/M"
  let args := args.filter fun a => !a.startsWith "part="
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
    let specs := (List.range ds.length).flatMap fun i => (List.range ds.length).flatMap fun j => [true, false].map fun f => (i, j, f)
    let mine := specs.zipIdx.filterMap fun (x, idx) => if idx % pm == pk then some x else none
    let jobs := mine.map fun (i, j, f) => Task.spawn fun _ => Id.run do
        let mut rows : Array String := #[]
        match ds[i]?, ds[j]? with
        | some a, some b =>
          for k in [0:n] do
            let g := if f then leakRng seed i j k ds.length else leakRng seed j i k ds.length
            let t := if f then leakGame g a b aa ab true turns else leakGame g b a ab aa false turns
            rows := rows.push s!"L\t{i}\t{j}\t{if f then 1 else 0}\t{k}\t{t.n}\t{t.cards}\t{t.rand}\t{t.both}\t{t.planCards}\t{t.planRand}\t{t.planBoth}\t{t.bad}"
        | _, _ => pure ()
        return rows
    out.putStrLn s!"LEAK\t{pk}\t{pm}\t{args.head!}\t{args[1]!}\t{seed}\t{n}\t{turns}"
    for job in jobs do
      for r in job.get do
        out.putStrLn r
      out.flush
  | _, _ => out.putStrLn "用法：leak A B [每一格每种先后手的局数] 种子 [turns=N] [models=…] [nets=…] [pool=16] [part=K/M]"

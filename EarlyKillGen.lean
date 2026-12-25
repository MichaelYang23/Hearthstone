import Hearthstone.EarlyKill

/-!
# 找「安全局面」的清单（`lake exe earlykill 职业 out=文件`，第 20 条）

从开局的概括出发，把走得到的局面都找出来，每个尽量放大（放大以后还走不出去就留着），直到清单封闭。
它写出来的清单不需要相信：`Hearthstone/EarlyKill/Cert/` 里的每个文件都由内核重新检查。

`out=文件`：写出 Lean 文件；`show`：打印清单；`ord=N`、`top=分量,…`：放大的顺序和一开始就放到最大的分量（开发时用）。
-/

open Hearthstone Hearthstone.EarlyKill

structure Dim where
  name : String
  get : Abs → Nat
  set : Abs → Nat → Abs
  cap : Nat

/-- 放大的顺序：先放大不常用的 -/
def dims : List Dim := [
  ⟨"wd", (·.wd), fun a v => { a with wd := v }, 1⟩,
  ⟨"hurt", (·.hurt), fun a v => { a with hurt := v }, 1⟩,
  ⟨"bite", (·.bite), fun a v => { a with bite := v }, 1⟩,
  ⟨"Q", (·.Q), fun a v => { a with Q := v }, 4⟩,
  ⟨"px", (·.px), fun a v => { a with px := v }, 8⟩,
  ⟨"ph", (·.ph), fun a v => { a with ph := v }, 20⟩,
  ⟨"d", (·.d), fun a v => { a with d := v }, 6⟩,
  ⟨"P", (·.P), fun a v => { a with P := v }, 4⟩,
  ⟨"X", (·.X), fun a v => { a with X := v }, 7⟩,
  ⟨"n", (·.n), fun a v => { a with n := v }, 20⟩,
  ⟨"dD", (·.dD), fun a v => { a with dD := v }, 3⟩,
  ⟨"gS", (·.gS), fun a v => { a with gS := v }, 4⟩,
  ⟨"gD", (·.gD), fun a v => { a with gD := v }, 8⟩,
  ⟨"gF", (·.gF), fun a v => { a with gF := v }, 8⟩,
  ⟨"gC", (·.gC), fun a v => { a with gC := v }, 8⟩,
  ⟨"sd", (·.sd), fun a v => { a with sd := v }, 5⟩,
  ⟨"au", (·.au), fun a v => { a with au := v }, 10⟩,
  ⟨"hl", (·.hl), fun a v => { a with hl := v }, 12⟩,
  ⟨"un", (·.un), fun a v => { a with un := v }, 2⟩,
  ⟨"uf", (·.uf), fun a v => { a with uf := v }, 4⟩,
  ⟨"sr", (·.sr), fun a v => { a with sr := v }, 6⟩,
  ⟨"sn", (·.sn), fun a v => { a with sn := v }, 15⟩,
  ⟨"sf", (·.sf), fun a v => { a with sf := v }, 20⟩,
  ⟨"c0", (·.c0), fun a v => { a with c0 := v }, 1⟩,
  ⟨"c1", (·.c1), fun a v => { a with c1 := v }, 9⟩,
  ⟨"c2", (·.c2), fun a v => { a with c2 := v }, 9⟩,
  ⟨"mana", (·.mana), fun a v => { a with mana := v }, 6⟩,
  ⟨"k", (·.k), fun a v => { a with k := v }, 14⟩,
  ⟨"T", (·.T), fun a v => { a with T := v }, 29⟩]

def Abs.show (a : Abs) : String :=
  s!"{if a.two then "二" else "一"} " ++ " ".intercalate (dims.reverse.filterMap fun d => if d.get a = 0 then none else some s!"{d.name}={d.get a}")

/-- 写成一行数字：`two`（0 或 1），然后是 29 个分量 -/
def Abs.nums (a : Abs) : String :=
  " ".intercalate ([if a.two then 1 else 0, a.T, a.mana, a.k, a.c0, a.c1, a.c2, a.sn, a.sr, a.sf, a.hl, a.au, a.sd, a.gC, a.gF, a.gD, a.gS,
    a.dD, a.ph, a.px, a.d, a.P, a.Q, a.n, a.X, a.un, a.uf, a.hurt, a.bite, a.wd].map toString)

structure Ctx where
  lim : Lim
  pool : List Card
  cards : Array Card
  hp : Option HeroPower
  ord : List Dim := dims
  top : List Dim := []

/-- 归一化：n、X 封顶；top 里的分量强制取上限 -/
def Ctx.nm (c : Ctx) (a : Abs) : Abs :=
  c.top.foldl (fun a d => d.set a (max (d.get a) d.cap)) { a with n := min 20 a.n }

def Ctx.succ (c : Ctx) (a : Abs) : Array (String × Abs) :=
  let xs := c.cards.flatMap fun x => ((a.play c.lim c.pool x).map fun b => (x.name, c.nm b)).toArray
  xs ++ ((a.power c.hp).map fun b => ("技能", c.nm b)).toArray ++ (a.attacks.map fun b => ("攻", c.nm b)).toArray
    ++ (if a.two then #[] else #[("‖", c.nm a.endT1)])

structure St where
  safe : Array Abs := #[]
  tries : Nat := 0
  fail : Option (List String × Abs) := none

def inCap (a : Abs) : Bool := dims.all fun d => d.get a ≤ d.cap
def St.covered (s : St) (a : Abs) : Bool := s.safe.any (fun b => a.le b)
def stepSafe (c : Ctx) (s : St) (a : Abs) : Bool :=
  a.T ≤ 29 && (a.bite = 0 || a.hurt ≠ 0) && (c.succ a).all fun (_, b) => b.le a || s.covered b

def generalize (c : Ctx) (s : St) (a : Abs) : Abs := Id.run do
  let mut x := a
  for d in c.ord do
    if d.name = "c1" && c.lim.l1 = "" || d.name = "c2" && c.lim.l2 = "" then continue
    let v := d.get x
    if v < d.cap then
      if stepSafe c s (d.set x d.cap) then x := d.set x d.cap
      else
        let mut lo := v
        let mut hi := d.cap
        while hi - lo > 1 do
          let m := (lo + hi) / 2
          if stepSafe c s (d.set x m) then lo := m else hi := m
        x := d.set x lo
  return x

partial def prove (c : Ctx) (log : List String) (a : Abs) : StateT St IO Bool := do
  if (← get).covered a then return true
  if a.T > 29 || !inCap a then
    modify fun s => { s with fail := some (log, a) }
    return false
  for (n, b) in (c.succ a).qsort (fun x y => x.2.T > y.2.T) do
    if b.le a then continue
    if !(← prove c (n :: log) b) then return false
  let s ← get
  if !stepSafe c s a then
    IO.println s!"奇怪：{Abs.show a}"
    return false
  let g := generalize c s a
  let safe := (s.safe.filter fun b => !b.le g).push g
  set { s with safe, tries := s.tries + 1 }
  if (s.tries + 1) % 100 = 0 then
    IO.println s!"{s.tries + 1} 个，留 {safe.size}：{Abs.show g}    ← {", ".intercalate log.reverse}"
    (← IO.getStdout).flush
  return true

instance : Inhabited Card := ⟨coin⟩

/-- 随便走几步，得到一些样本局面 -/
def sample (c : Ctx) (start : Abs) (num : Nat) : Array Abs := Id.run do
  let mut g := mkStdGen 7
  let mut out := #[start]
  while out.size < num do
    let (i, g1) := randNat g 0 (out.size - 1)
    let ss := c.succ out[i]!
    let (j, g2) := randNat g1 0 (ss.size - 1)
    g := g2
    if ss.size > 0 then
      if ss[j]!.2.T ≤ 24 then out := out.push ss[j]!.2
  return out

/-- 在样本局面上，打 x 的每个结果都不超过打 y 的某个结果（或者原来的局面） -/
def domOn (sm : Array Abs) (tx ty : Array (List Abs)) : Bool :=
  (List.range sm.size).all fun i => tx[i]!.all fun b => b.le sm[i]! || ty[i]!.any fun d => b.le d

def limited (l : Lim) (x : Card) : Bool := x.name = coinName || x.name = l.l1 || x.name = l.l2

def reduceCards (c : Ctx) (start : Abs) : Array Card := Id.run do
  let sm := sample c start 1500
  let tab := (c.cards.map fun x => Task.spawn fun _ => sm.map fun a => (a.play c.lim c.pool x).map c.nm).map (·.get)
  let mut keep : Array Nat := #[]
  for i in [0:c.cards.size] do
    if limited c.lim c.cards[i]! then keep := keep.push i
    else if !(keep.any fun j => domOn sm tab[i]! tab[j]!) then
      keep := (keep.filter fun j => limited c.lim c.cards[j]! || !domOn sm tab[j]! tab[i]!).push i
  return keep.map fun i => c.cards[i]!

def main (args : List String) : IO Unit := do
  let cls := args.head!
  let some c := HeroClass.all.find? (fun c => (repr c).pretty.endsWith cls) | throw (.userError s!"没有这个职业：{cls}")
  let str (k : String) : Option String := args.findSome? fun a => if a.startsWith (k ++ "=") then some (a.drop (k.length + 1)).toString else none
  let get (k : String) (d : Nat) := ((str k).bind (·.toNat?)).getD d
  let lim := EarlyKill.HeroClass.lim c
  let pool := c.pool
  let start : Abs := { c0 := 1, k := 6, c1 := if lim.l1 = "" then 0 else 2, c2 := if lim.l2 = "" then 0 else 2 }
  let front (ns : List String) := (ns.filterMap fun n => dims.find? (·.name == n)) ++ dims.filter (fun d => !ns.contains d.name)
  let ord := match get "ord" 0 with
    | 1 => front ["T"]
    | 2 => front ["k", "mana", "c0", "c1", "c2"]
    | 5 => front ["c0", "c1", "c2", "mana", "k", "T"]
    | _ => dims
  let tops := ((str "top").getD "").splitOn ","
  let ctx : Ctx := { lim, pool, cards := (coin :: pool).toArray, hp := c.power, ord, top := dims.filter fun d => tops.contains d.name }
  let start := ctx.nm start
  let t0 ← IO.monoMsNow
  let full := ctx
  let mut ctx := { ctx with cards := reduceCards { ctx with cards := ctx.cards.filter (·.cost ≤ 4) } start }
  IO.println s!"{cls}：牌 {full.cards.size}，样本上不被支配的 {ctx.cards.size}，{(← IO.monoMsNow) - t0}ms"
  (← IO.getStdout).flush
  let mut ok := false
  let mut st : St := {}
  let mut keep : Array Abs := #[]
  for round in [1:12] do
    let (ok', st') ← (prove ctx [] start).run {}
    ok := ok'
    st := st'
    if !ok then break
    keep := (st.safe.filter fun b => start.le b).extract 0 1
    let mut todo := keep
    let mut miss : Array Card := #[]
    while todo.size > 0 do
      let x := todo.back!
      todo := todo.pop
      -- 盖不住的结果来自还没有加进来的牌：下面会加进来，再来一轮
      for (_, b) in full.succ x do
        if !b.le x && !keep.any (fun y => b.le y) then
          if let some y := st.safe.find? (fun y => b.le y) then
            keep := keep.push y
            todo := todo.push y
      for c in full.cards do
        if !miss.contains c && !ctx.cards.contains c then
          if (x.play lim pool c).any fun b => let b := ctx.nm b; !b.le x && !st.covered b then miss := miss.push c
    IO.println s!"第 {round} 轮：牌 {ctx.cards.size}，试过 {st.tries}，走得到的 {keep.size}，还缺 {miss.size}，{(← IO.monoMsNow) - t0}ms"
    (← IO.getStdout).flush
    if miss.isEmpty then break
    ctx := { ctx with cards := ctx.cards ++ miss }
  IO.println s!"{cls}：{if ok then "成立" else "不成立"}，牌 {full.cards.size}，试过 {st.tries}，留下 {st.safe.size}，走得到的 {keep.size}，{(← IO.monoMsNow) - t0}ms"
  if let some (l, a) := st.fail then if !ok then IO.println s!"反例：{", ".intercalate l.reverse}\n{Abs.show a}"
  if ok && args.contains "show" then
    for x in keep do IO.println (Abs.show x)
  if let some out := str "out" then
    if !ok then return
    -- 每个局面走一步以后去哪几个局面：每次挑能盖住最多结果的那个
    let find := keep.map fun x => Task.spawn fun _ => Id.run do
      let mut left := (full.succ x).map (·.2)
      let mut next : Array Nat := #[]
      let cand := (Array.range keep.size).filter fun j => left.any fun b => b.le keep[j]!
      while left.size > 0 do
        let mut best := 0
        let mut num := 0
        for j in cand do
          let n := left.countP fun b => b.le keep[j]!
          if n > num then best := j; num := n
        if num = 0 then return (x, none)
        next := next.push best
        left := left.filter fun b => !b.le keep[best]!
      return (x, some next)
    let mut rows : List String := []
    for t in find do
      match t.get with
      | (x, none) => IO.println s!"这个局面走得出去：{Abs.show x}"; return
      | (x, some next) => rows := s!"{Abs.nums x} {" ".intercalate (next.toList.map toString)}" :: rows
    let big := s!"{keep.foldl (fun m x => max m x.mana) 0} {keep.foldl (fun m x => max m (x.mana + x.d)) 0}"
    let ns := s!"Hearthstone.EarlyKill.Cert.{cls}"
    IO.FS.writeFile out s!"import Hearthstone.EarlyKill.Check

/-! 自动生成，请不要手动修改：`lake exe earlykill {cls} out=Hearthstone/EarlyKill/Cert/{cls}.lean`。
{keep.size} 个局面。每行是一个局面的 30 个数（顺序和 `Abs` 一样），后面是走一步以后去的行号（从 0 数）。
这里的数不需要相信：下面的定理由内核检查。 -/

namespace {ns}

def nodes : Lean.RArray Node := nodes% \"{"\n".intercalate rows.reverse}\"

def tab₁ : Tab := table% (kit .{cls}) false {big}
def tab₂ : Tab := table% (kit .{cls}) true {big}

set_option maxRecDepth 100000

theorem ok : (kit .{cls}).pool.all okCard = true := by decide +kernel
theorem tab₁_ok : tabOk (kit .{cls}) false {big} tab₁ = true := by decide +kernel
theorem tab₂_ok : tabOk (kit .{cls}) true {big} tab₂ = true := by decide +kernel
{"\n".intercalate ((List.range 8).map fun i => s!"theorem part{i} : allR (Node.chk (kit .{cls}) {big} tab₁ tab₂ nodes) (part 3 {i} nodes) = true := by decide +kernel")}
theorem closed : allR (Node.chk (kit .{cls}) {big} tab₁ tab₂ nodes) nodes = true := allR_part 3 _ fun
  | 0, _ => part0 | 1, _ => part1 | 2, _ => part2 | 3, _ => part3 | 4, _ => part4 | 5, _ => part5 | 6, _ => part6 | 7, _ => part7

theorem cert : Cert (kit .{cls}) (absOf nodes) := cert_of ok tab₁_ok tab₂_ok closed (by decide +kernel)

end {ns}
"
    IO.println s!"{cls}：写好了 {out}，{keep.size} 个局面，费用最多 {big}"

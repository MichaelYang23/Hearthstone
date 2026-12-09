import Hearthstone.Agents
import Hearthstone.CardText

/-!
# 人和 AI 对打（`lake exe play`）

给小样本的人类试打用：人用八套牌里的一套，和某个 AI 打一局。

`lake exe play 我的牌组 对手的牌组 AI 种子 first|second [动作编号,动作编号,…]`

* 牌组是 `pool16` 里的编号（0 到 15，`lake exe play decks` 列出来；0 到 7 是原来的八套牌）；
* `first` 是人先手，`second` 是人后手；
* 后面是到目前为止人做的动作的编号，用逗号隔开，`0` 是结束回合（每一步可以选的编号程序会列出来）。

程序**从头重放**这一局：开局、AI 的回合都只由种子决定，人的动作按给出的编号依次执行，
所以一局棋可以只用「种子 + 动作编号」记下来，下次接着打只要在后面加编号。
加上 `-i` 就是交互模式：每一步从标准输入读一个编号（`q` 退出），结束时打印整局的动作编号。

和 AI 对等的信息：人看得到自己的手牌和牌库张数、对手的手牌张数、牌库张数、奥秘个数，和对手用的是哪套牌
（考虑对手的 AI 也知道对手的牌表）。看不到对手的手牌和奥秘是什么。

和真实游戏的差别：随从只能放在最右边；发现由程序按默认局面分替人选（AI 也是这样选的）；
可以选的动作和 AI 考虑的动作一样（`aiActions`），效果完全相同的几个只列一个。
-/

open Hearthstone Hearthstone.Sim

/-- 卡牌描述 -/
def textOf (name : String) : String :=
  -- 后手拿到的幸运币就是「伪造的幸运币」改了名字
  (cardText.lookup (if name == "幸运币" then "伪造的幸运币" else name)).getD ""

def minionLine (m : Minion) : String :=
  let tags := [(m.taunt, "嘲讽"), (m.divineShield, "圣盾"), (m.charge, "冲锋"), (m.rush, "突袭"),
    (m.windfury, "风怒"), (m.lifesteal, "吸血"), (m.poisonous, "剧毒"), (m.stealth, "潜行"),
    (m.elusive, "扰魔"), (m.reborn.isSome, "复生"), (m.deathrattle.isSome, "亡语"),
    (m.frozen, "冻结"), (m.immune, "免疫"), (m.spellDamage > 0, s!"法术伤害+{m.spellDamage}")]
    |>.filter (·.1) |>.map (·.2)
  s!"{m.name} {m.atk}/{m.hp}" ++ (if tags.isEmpty then "" else "（" ++ "、".intercalate tags ++ "）")

def kindLine : CardKind → String
  | .minion spec => s!"随从 {spec.atk}/{spec.hp}"
  | .spell _ | .randomSpell _ => "法术"
  | .weapon spec => s!"武器 {spec.atk}/{spec.durability}"
  | .secret _ => "奥秘"
  | .combo b _ => kindLine b
  | .choose a _ => kindLine a

def cardLine (p : Player) (c : Card) : String :=
  let t := textOf c.name
  s!"{c.name}（{p.costOf c} 费，{kindLine c.kind}）" ++ (if t.isEmpty then "" else "：" ++ t)

def heroLine (p : Player) : String :=
  s!"英雄 {p.hero.hp} 血" ++ (if p.hero.armor > 0 then s!" {p.hero.armor} 甲" else "") ++
    ((p.weapon.map fun w => s!"，武器 {w.name} {w.atk}/{w.durability}").getD "")

/-- 动作的说明（抉择牌注明选哪一种） -/
def actionLine (s : State) (a : Action) : String :=
  match a with
  | .play i _ ch _ =>
    let isChoose := ((s.me.hand[i]?).map (·.kind.isChoose)).getD false
    describe s a ++ (if isChoose then (if ch then "（选第二种）" else "（选第一种）") else "")
  | _ => describe s a

/-- 人可以选的动作：`aiActions` 里合法的，确定性的动作结果一样的只留第一个 -/
def humanActions (s : State) : List Action := Id.run do
  let ev := ({} : Weights).eval
  let mut seen : List State := []
  let mut out : List Action := []
  for a in aiActions s do
    match s.step a with
    | some s' =>
      if !seen.contains s' then
        seen := s' :: seen
        out := out ++ [a]
    | none =>
      if (sampleChance ev ⟨1⟩ s a).isSome then out := out ++ [a]
  return out

/-- 当前局面（从轮到的人的角度） -/
def view (s : State) (myDeck oppDeck : Deck) (turn : Nat) : List String :=
  let o := s.opp
  let me := s.me
  [s!"第 {turn} 回合，你的回合（{myDeck.name}），法力 {me.avail}/{me.maxMana}" ++
      (if me.locked > 0 then s!"（过载锁住 {me.locked}）" else ""),
    s!"对手（{oppDeck.name}）：{heroLine o}，手牌 {o.hand.length} 张，牌库 {o.deck.length} 张" ++
      (if o.secrets.length + o.dormant.length > 0 then s!"，奥秘 {o.secrets.length + o.dormant.length} 个" else ""),
    "  对手场上：" ++ (if o.board.isEmpty then "（空）" else
      "，".intercalate (o.board.zipIdx.map fun (m, i) => s!"[{i}] {minionLine m}")),
    s!"你：{heroLine me}，牌库 {me.deck.length} 张" ++
      (if me.secrets.length + me.dormant.length > 0 then
        "，奥秘 " ++ "、".intercalate ((me.secrets ++ me.dormant).map (·.name)) else "") ++
      ((me.heroPower.map fun hp => s!"，英雄技能 {hp.name}（{hp.cost} 费{if me.heroPowerUsed then "，已用" else ""}）：{textOf hp.name}").getD ""),
    "  你的场上：" ++ (if me.board.isEmpty then "（空）" else
      "，".intercalate (me.board.zipIdx.map fun (m, i) => s!"[{i}] {minionLine m}")),
    "  手牌："] ++ me.hand.map (fun c => "    " ++ cardLine me c)

/-- 重放到需要人做决定的地方（或者结束）：返回（输出的行，用掉的编号数，这时的局面（轮到人时），结果） -/
structure Replay where
  lines : Array String := #[]
  used : Nat := 0
  /-- 轮到人、等人选动作时的局面、回合数、可以选的动作 -/
  waiting : Option (State × Nat × List Action) := none
  result : Option Result := none
  /-- 给出的编号有一个不合法 -/
  bad : Bool := false

def replay (mine opp : Deck) (ag : Agent) (seed : Nat) (humanFirst : Bool) (moves : List Nat)
    (cap : Nat := turnCap) : Replay := Id.run do
  let (a, b) := if humanFirst then (mine, opp) else (opp, mine)
  let (s0, g0) := setup ⟨UInt64.ofNat seed⟩ a b
  let ev := ({} : Weights).eval
  let mut s := s0
  let mut g := g0
  let mut first := true
  let mut turns := 0
  let mut moves := moves
  let mut r : Replay := {}
  -- 每个回合最多 60 个动作（防止死循环）
  for _ in [0:cap * 61 + 1] do
    if let some res := resultOf s first then
      return { r with result := some res }
    if turns ≥ cap then
      return { r with result := some .draw, lines := r.lines.push "回合数用完，平局" }
    let human := first == humanFirst
    if !human then
      let (s', g', acts) := ag.turn opp mine g s
      r := { r with lines := r.lines.push (s!"第 {turns + 1} 回合，对手（{opp.name}）：" ++
        (if acts.isEmpty then "什么也没做" else "；".intercalate (acts.map fun (x, act) => describe x act))) }
      g := g'
      if let some res := resultOf s' first then
        return { r with result := some res }
      s := s'.endTurn
      first := !first
      turns := turns + 1
    else
      let acts := humanActions s
      match moves with
      | [] => return { r with waiting := some (s, turns + 1, acts) }
      | 0 :: rest =>
        moves := rest
        r := { r with used := r.used + 1, lines := r.lines.push s!"第 {turns + 1} 回合，你：结束回合" }
        s := s.endTurn
        first := !first
        turns := turns + 1
      | k :: rest =>
        moves := rest
        match acts[k - 1]? with
        | none => return { r with bad := true, waiting := some (s, turns + 1, acts) }
        | some act =>
          match doAction ev g s act with
          | none => return { r with bad := true, waiting := some (s, turns + 1, acts) }
          | some (s', g') =>
            r := { r with used := r.used + 1, lines := r.lines.push s!"第 {turns + 1} 回合，你：{actionLine s act}" }
            s := s'
            g := g'
  return { r with result := some .draw }

def resultLine (humanFirst : Bool) : Result → String
  | .draw => "平局"
  | .firstWins => if humanFirst then "你赢了" else "你输了"
  | .secondWins => if humanFirst then "你输了" else "你赢了"

/-- 打印重放的结果；返回要不要继续（等人选动作） -/
def display (out : IO.FS.Stream) (r : Replay) (mine opp : Deck) (humanFirst : Bool) (fromLine : Nat) : IO Unit := do
  for l in r.lines.toList.drop fromLine do out.putStrLn l
  if r.bad then out.putStrLn "（这个编号不合法，请重选）"
  match r.result, r.waiting with
  | some res, _ => out.putStrLn s!"对局结束：{resultLine humanFirst res}"
  | none, some (s, t, acts) =>
    for l in view s mine opp t do out.putStrLn l
    out.putStrLn "可以做的动作："
    out.putStrLn "  0. 结束回合"
    for (a, i) in acts.zipIdx do out.putStrLn s!"  {i + 1}. {actionLine s a}"
  | none, none => pure ()

def parseMoves (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM fun x => x.trimAscii.toString.toNat?

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let (cap, args) := turnsArg args
  let interactive := args.contains "-i"
  let args := args.erase "-i"
  if args.head? == some "decks" then
    for (d, i) in pool16.zipIdx do out.putStrLn s!"{i}. {d.name}"
    return
  match (args.head? >>= String.toNat? >>= (pool16[·]?)), ((args.drop 1).head? >>= String.toNat? >>= (pool16[·]?)),
      ((args.drop 2).head? >>= agentOf), ((args.drop 3).head? >>= String.toNat?), (args.drop 4).head?,
      parseMoves ((args.drop 5).head?.getD "") with
  | some mine, some opp, some ag, some seed, some side, some moves =>
    let humanFirst := side == "first"
    let mut moves := moves
    let mut r := replay mine opp ag seed humanFirst moves cap
    display out r mine opp humanFirst 0
    if !interactive then
      if r.bad then moves := moves.take r.used
      out.putStrLn s!"动作编号：{",".intercalate (moves.take r.used |>.map toString)}"
      return
    let inp ← IO.getStdin
    let mut shown := r.lines.size
    while r.result.isNone do
      out.putStr "> "
      out.flush
      let raw ← inp.getLine
      -- 读到文件末尾时 `getLine` 返回空串
      if raw.isEmpty then break
      let line := raw.trimAscii.toString
      if line == "q" then break
      match line.toNat? with
      | none => out.putStrLn "请输入一个编号（q 退出）"
      | some k =>
        let r' := replay mine opp ag seed humanFirst (moves ++ [k]) cap
        if r'.bad then
          out.putStrLn "（这个编号不合法，请重选）"
        else
          moves := moves ++ [k]
          r := r'
          display out r mine opp humanFirst shown
          shown := r.lines.size
    out.putStrLn s!"动作编号：{",".intercalate (moves.map toString)}"
  | _, _, _, _, _, _ =>
    out.putStrLn "用法：play 我的牌组 对手的牌组 AI 种子 first|second [动作编号,…] [-i]（play decks 列出牌组）"

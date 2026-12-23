import Hearthstone.ValueModels

/-! 按名字找 AI（`simulate`、`learn` 用） -/

namespace Hearthstone.Sim

open Hearthstone.Value

/-- 名字前加 `xl-`：`findLethalAI` 没找到斩杀、对手的生命加护甲不超过 30 时，再用完整的判定（`exactLethal`），
最多试 10 万个局面（`SearchCfg.lethal`） -/
def xlAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with exact := 100000, exactHp := 30 } }

/-- 名字前加 `xr-`：和 `xl-` 一样，再加上对手的奥秘猜不准时，先找不管对手是哪个奥秘都能斩杀的打法
（`SearchCfg.robust`，最多试 10 万次动作） -/
def xrAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with exact := 100000, exactHp := 30, robust := true } }

/-- 名字前加 `xs-`：和 `xr-` 一样，但对手的奥秘猜不准、又找不到万全之策时，不走找斩杀这条捷径，照常搜索
（`SearchCfg.strict`） -/
def xsAgent (ag : Agent) : Agent :=
  { ag with cfg := { ag.cfg with exact := 100000, exactHp := 30, robust := true, strict := true } }

/-- 名字前加 `xp-`：和 `xs-` 一样，再把赌一把的打法按成功的概率打分（`SearchCfg.prob`，见 `Sim.Gamble`）：
斩杀成功的概率最大的打法（最多试 10 万次动作）当成一个候选计划；照常搜索出来的计划里在补全的局面里能斩杀的，也按成功的概率打分 -/
def xpAgent (ag : Agent) : Agent :=
  { ag with cfg := { ag.cfg with exact := 100000, exactHp := 30, robust := true, strict := true, prob := true } }

/-- 名字前加 `xd-`：和 `xs-` 一样，再加上防守（`SearchCfg.guard`）：选出的计划打完以后，对手不用手牌、不管是哪个奥秘
都能斩杀我，而别的计划不会，就换成分最高的那个 -/
def xdAgent (ag : Agent) : Agent :=
  { ag with cfg := { ag.cfg with exact := 100000, exactHp := 30, robust := true, strict := true, guard := true } }

/-- 名字前加 `xh-`（第 15 条）：对手的奥秘可能是哪几组跟着对局的经过更新（`SearchCfg.hist`，`SecretBelief.lean`）：
补全时只抽和记录对得上的，可能的世界按记录筛过。可以加在别的前缀前面（比如 `xh-xp-q-look`） -/
def xhAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with hist := true } }

/-- 名字前加 `xhd-`（第 16 条）：和 `xh-` 一样记着对手的奥秘可能是哪几组，但只在补全时用（`SearchCfg.histDet`）；
找斩杀、算斩杀概率时和不加一样，用所有可能的世界 -/
def xhdAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with hist := true, histDet := true, histLethal := false } }

/-- 名字前加 `xhl-`（第 16 条）：和 `xh-` 一样记着对手的奥秘可能是哪几组，但只在找斩杀、算斩杀概率时用
（`SearchCfg.histLethal`）；补全时和不加一样，从所有可能的奥秘里抽 -/
def xhlAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with hist := true, histDet := false, histLethal := true } }

/-- 名字前加 `xm-`（第 19 条）：盖住看不到的牌再想（`maskTurn`，见 `Sim.lean`），证明了不偷看（`NoPeek.lean`）。
要加在最前面，只用于 `Agent.thinks` 的 AI -/
def xmAgent (ag : Agent) : Agent := { ag with mask := true }

/-- 名字前加 `ph-`（第 17 条，**会偷看，只用来测量**）：补全时对手的手牌用真的（`SearchCfg.peekHand`），
牌库和奥秘照样随机抽。用来量「对手的手牌猜得准」最多值多少，不是正常的 AI -/
def phAgent (ag : Agent) : Agent := { ag with cfg := { ag.cfg with peekHand := true } }

/-- 名字前加 `pm数字-`（第 18 条，**会偷看，只用来测量**）：补全时对手的每张手牌以百分之几的机会用真的（`SearchCfg.peekMix`） -/
def pmAgent (q : Nat) (ag : Agent) : Agent := { ag with cfg := { ag.cfg with peekMix := q } }

/-- 读 `pm数字-`：返回数字和剩下的名字 -/
def pmPrefix (name : String) : Option (Nat × String) :=
  if name.startsWith "pm" then
    match (name.drop 2).toString.splitOn "-" with
    | q :: r :: rs => q.toNat?.map fun q => (q, "-".intercalate (r :: rs))
    | _ => none
  else none

/-- 两种时刻的系数都改一下 -/
def ValueModel.mapCoef (f : Array Int → Array Int) (m : ValueModel) : ValueModel :=
  { atEnd := f m.atEnd, atStart := f m.atStart }

/-- 符号不对的系数改成 0（`featureSigns`） -/
def clipSigns : ValueModel → ValueModel :=
  ValueModel.mapCoef fun a => a.zipIdx.map fun (c, i) => if c * featureSigns[i]! < 0 then 0 else c

/-- 对照实验用：第 1 代系数（`learnedModels`）的几种改法，`op` 是前缀去掉 `v` 以后的部分：
`scale<k>`：「原来的局面分」的系数乘 k/10；`drop<i>.<j>…`：这几个特征的系数改成 0；
`clip`：符号不对的系数改成 0 -/
def tweakModel (op : String) : Option (ValueModel → ValueModel) :=
  if op == "clip" then some clipSigns
  else if op.startsWith "scale" then
    ((op.drop 5).toString.toNat?).map fun k => ValueModel.mapCoef (·.modify 34 (· * k / 10))
  else if op.startsWith "drop" then
    (((op.drop 4).toString.splitOn ".").mapM String.toNat?).map fun ks =>
      ValueModel.mapCoef fun a => ks.foldl (fun a i => a.set! i 0) a
  else none

/-! ## 从文件读进来的系数

`learn … paired save=前缀` 把学出来的系数存成文本文件（`ModelSet.write`），每行用制表符分开：
`B 牌组 atEnd atStart`（每套牌的系数）或 `V 牌组 对手的牌组 atEnd atStart`（按对手分开的系数），
系数是乘过 10⁶ 的整数，用逗号分开。命令行里用 `models=名字:文件,名字:文件` 读进来，
AI 的名字前面加 `名字-` 就用这套系数（比如 `models=g1:data/models/g1-5401.full.tsv` 和 `g1-look`）。
这样新学的系数不用改代码就能用，预注册时代码可以完全固定。 -/

/-- 一套系数：每套牌的，和按对手分开的（没有的组合用每套牌的） -/
structure ModelSet where
  base : List (String × ValueModel) := []
  vs : List ((String × String) × ValueModel) := []
  deriving Inhabited

private def showInts (a : Array Int) : String := ",".intercalate (a.toList.map toString)

/-- 存成文本（格式见上） -/
def ModelSet.write (ms : ModelSet) (path : String) : IO Unit := do
  let bs := ms.base.map fun (d, m) => s!"B\t{d}\t{showInts m.atEnd}\t{showInts m.atStart}"
  let vs := ms.vs.map fun ((d, o), m) => s!"V\t{d}\t{o}\t{showInts m.atEnd}\t{showInts m.atStart}"
  IO.FS.writeFile path ("\n".intercalate (bs ++ vs) ++ "\n")

/-- 读一套系数；格式不对（比如系数的个数不是 `nFeatures`）就报错 -/
def ModelSet.load (path : String) : IO ModelSet := do
  let ints (s : String) : IO (Array Int) := do
    let xs := (s.splitOn ",").map String.toInt?
    if xs.any (·.isNone) || xs.length != nFeatures then
      throw (IO.userError s!"{path}：系数应该是 {nFeatures} 个整数")
    return (xs.filterMap id).toArray
  let mut ms : ModelSet := {}
  for l in ← IO.FS.lines path do
    match l.splitOn "\t" with
    | ["B", d, e, s] => ms := { ms with base := ms.base ++ [(d, { atEnd := ← ints e, atStart := ← ints s })] }
    | ["V", d, o, e, s] => ms := { ms with vs := ms.vs ++ [((d, o), { atEnd := ← ints e, atStart := ← ints s })] }
    | [""] => pure ()
    | _ => throw (IO.userError s!"{path}：读不懂这一行：{(l.take 40).toString}")
  return ms

/-- 从命令行参数里取出 `models=名字:文件,…`，读进来；返回读到的系数和其余的参数 -/
def modelsArg (args : List String) : IO (List (String × ModelSet) × List String) := do
  let mut sets := []
  for a in args.filter (·.startsWith "models=") do
    for kv in (a.drop 7).toString.splitOn "," do
      match kv.splitOn ":" with
      | [k, path] => sets := sets ++ [(k, ← ModelSet.load path)]
      | _ => throw (IO.userError s!"models= 的格式是 名字:文件：{kv}")
  return (sets, args.filter fun a => !a.startsWith "models=")

/-- 按名字找 AI：`greedy`、`search`、`look`，或者 `search:束宽`、`look:计划数:补全次数`，
`ahead`（`ahead:k`）是考虑对手、再让最好的 3 个（`k` 个）计划往后看自己的下一个回合；
前面加 `tuned-`（比如 `tuned-look`）就用每套牌自己调出来的权重（`tunedPlans`）；
前面加 `infer-` 或 `prior-` 就不知道对手的牌表，从十六套牌里同一个职业的两种卡组推断（`Know`、`fieldPriors`）；
前面加 `value-` 就用学出来的胜率（`learnedModels`）代替局面分；
前面加 `mvalue-` 就用按对手的卡组分开学的胜率（`matchupModels`），
`mbase-` 是对照：同一批数据上只按自己的卡组学的胜率（`matchupBase`）；
`smvalue-`、`smbase-` 是同一批数据上带符号约束学的（`signedModels`、`signedBase`）；
`vscale<k>-`、`vdrop<i>.<j>-`、`vclip-` 是第 1 代系数的几种改法（`tweakModel`，对照实验用）；
`pvalue-`、`pfull-` 是从成对的对局学的（`pairedModels`：全局特征，`pairedFull`：全部特征），
`pbase-` 是对照：同一批对局只用最后赢没赢学的（`pairedBase`）；
`sets` 里的名字加 `-`（比如 `g1-look`）用从文件读进来的系数（`ModelSet`，见上）；
`xfull-`、`xvalue-`、`xbase-` 是剥削者：同样从成对的对局学，但对手固定是 `pfull-look`
（`exploitFull`、`exploitModels`、`exploitBase`）；
`dla` 是文献里的基线：2020 年比赛冠军的动态深度前瞻（`Sim.lean` 的 `dlaTurn`），
`wdla` 是同样的搜索换成这个项目的局面评估（前面可以加 `pfull-` 等）；
`xl-` 是同样的 AI，找斩杀时再用完整的判定（`xlAgent`）；`xr-` 再加上不管对手是哪个奥秘都能斩杀的打法（`xrAgent`）；`xs-` 只在有这样的打法时才走找斩杀的捷径（`xsAgent`）；
`xp-` 再把赌一把的打法按成功的概率打分（`xpAgent`）；`xd-` 是 `xs-` 再加上防守（`xdAgent`）；
`xh-` 让对手的奥秘可能是哪几组跟着对局的经过更新（`xhAgent`）；`xhd-` 只在补全时用这个记录（`xhdAgent`），
`xhl-` 只在找斩杀时用（`xhlAgent`）；`ph-`（会偷看，只用来测量）补全时对手的手牌用真的（`phAgent`）；
`xm-` 盖住看不到的牌再想，证明了不偷看（`xmAgent`），只用于知道对手牌表、考虑对手的 AI -/
partial def agentOf (name : String) (sets : List (String × ModelSet) := []) : Option Agent :=
  match sets.find? (fun (k, _) => name.startsWith (k ++ "-")) with
  | some (k, ms) =>
    (agentOf (name.drop (k.length + 1)).toString sets).map fun ag =>
      { ag with evals := ms.base.map (fun (n, m) => (n, m.eval)), vsEvals := ms.vs.map fun (o, m) => (o, m.eval) }
  | none =>
  if name.startsWith "xl-" then (agentOf (name.drop 3).toString sets).map xlAgent
  else if name.startsWith "xr-" then (agentOf (name.drop 3).toString sets).map xrAgent
  else if name.startsWith "xs-" then (agentOf (name.drop 3).toString sets).map xsAgent
  else if name.startsWith "xp-" then (agentOf (name.drop 3).toString sets).map xpAgent
  else if name.startsWith "xd-" then (agentOf (name.drop 3).toString sets).map xdAgent
  else if name.startsWith "xh-" then (agentOf (name.drop 3).toString sets).map xhAgent
  else if name.startsWith "xhd-" then (agentOf (name.drop 4).toString sets).map xhdAgent
  else if name.startsWith "xhl-" then (agentOf (name.drop 4).toString sets).map xhlAgent
  else if name.startsWith "ph-" then (agentOf (name.drop 3).toString sets).map phAgent
  else if name.startsWith "xm-" then ((agentOf (name.drop 3).toString sets).filter Agent.thinks).map xmAgent
  else if name.startsWith "v" && (name.splitOn "-").length > 1 &&
      (tweakModel ((name.splitOn "-")[0]!.drop 1).toString).isSome then
    let f := (tweakModel ((name.splitOn "-")[0]!.drop 1).toString).get!
    (agentOf ("-".intercalate ((name.splitOn "-").drop 1)) sets).map fun ag =>
      { ag with evals := learnedModels.map fun (n, m) => (n, (f m).eval) }
  else if name.startsWith "tuned-" then
    (agentOf (name.drop 6).toString sets).map fun ag => { ag with plans := tunedPlans }
  else if name.startsWith "infer-" then
    (agentOf (name.drop 6).toString sets).map fun ag => { ag with know := .infer, field := fieldPriors }
  else if name.startsWith "value-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := learnedModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "mvalue-" then
    (agentOf (name.drop 7).toString sets).map fun ag =>
      { ag with evals := matchupBase.map (fun (n, m) => (n, m.eval)),
                vsEvals := matchupModels.map fun (k, m) => (k, m.eval) }
  else if name.startsWith "mbase-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := matchupBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "smvalue-" then
    (agentOf (name.drop 8).toString sets).map fun ag =>
      { ag with evals := signedBase.map (fun (n, m) => (n, m.eval)),
                vsEvals := signedModels.map fun (k, m) => (k, m.eval) }
  else if name.startsWith "smbase-" then
    (agentOf (name.drop 7).toString sets).map fun ag =>
      { ag with evals := signedBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pvalue-" then
    (agentOf (name.drop 7).toString sets).map fun ag =>
      { ag with evals := pairedModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pfull-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := pairedFull.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pbase-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := pairedBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xfull-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := exploitFull.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xvalue-" then
    (agentOf (name.drop 7).toString sets).map fun ag =>
      { ag with evals := exploitModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xbase-" then
    (agentOf (name.drop 6).toString sets).map fun ag =>
      { ag with evals := exploitBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "prior-" then
    (agentOf (name.drop 6).toString sets).map fun ag => { ag with know := .prior, field := fieldPriors }
  else
  match name.splitOn ":" with
  | ["greedy"] => some {}
  | ["fgreedy"] => some { fair := true }
  | ["dla"] => some { level := .dla }
  | ["wdla"] => some { level := .wdla }
  | ["search"] => some { level := .search }
  | ["search", k] => k.toNat?.map fun b => { level := .search, cfg := { beam := b } }
  | ["look"] => some { level := .look }
  | ["look", k, m] => match k.toNat?, m.toNat? with
    | some k, some m => some { level := .look, look := { plans := k, worlds := m } }
    | _, _ => none
  | ["ahead"] => some { level := .look, look := { ahead := 3 } }
  | ["ahead", t] => t.toNat?.map fun t => { level := .look, look := { ahead := t } }
  | _ => none

end Hearthstone.Sim

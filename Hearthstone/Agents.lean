import Hearthstone.ValueModels

/-! 按名字找 AI（`simulate`、`learn` 用） -/

namespace Hearthstone.Sim

open Hearthstone.Value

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

/-- 按名字找 AI：`greedy`、`search`、`look`，或者 `search:束宽`、`look:计划数:补全次数`，
`ahead`（`ahead:k`）是考虑对手、再让最好的 3 个（`k` 个）计划往后看自己的下一个回合；
前面加 `tuned-`（比如 `tuned-look`）就用每套牌自己调出来的权重（`tunedPlans`）；
前面加 `infer-` 或 `prior-` 就不知道对手的牌表，从八套牌里同一个职业的卡组推断（`Know`）；
前面加 `value-` 就用学出来的胜率（`learnedModels`）代替局面分；
前面加 `mvalue-` 就用按对手的卡组分开学的胜率（`matchupModels`），
`mbase-` 是对照：同一批数据上只按自己的卡组学的胜率（`matchupBase`）；
`smvalue-`、`smbase-` 是同一批数据上带符号约束学的（`signedModels`、`signedBase`）；
`vscale<k>-`、`vdrop<i>.<j>-`、`vclip-` 是第 1 代系数的几种改法（`tweakModel`，对照实验用）；
`pvalue-`、`pfull-` 是从成对的对局学的（`pairedModels`：全局特征，`pairedFull`：全部特征），
`pbase-` 是对照：同一批对局只用最后赢没赢学的（`pairedBase`）；
`xfull-`、`xvalue-`、`xbase-` 是剥削者：同样从成对的对局学，但对手固定是 `pfull-look`
（`exploitFull`、`exploitModels`、`exploitBase`）；
`dla` 是文献里的基线：2020 年比赛冠军的动态深度前瞻（`Sim.lean` 的 `dlaTurn`），
`wdla` 是同样的搜索换成这个项目的局面评估（前面可以加 `pfull-` 等） -/
partial def agentOf (name : String) : Option Agent :=
  if name.startsWith "v" && (name.splitOn "-").length > 1 &&
      (tweakModel ((name.splitOn "-")[0]!.drop 1).toString).isSome then
    let f := (tweakModel ((name.splitOn "-")[0]!.drop 1).toString).get!
    (agentOf ("-".intercalate ((name.splitOn "-").drop 1))).map fun ag =>
      { ag with evals := learnedModels.map fun (n, m) => (n, (f m).eval) }
  else if name.startsWith "tuned-" then
    (agentOf (name.drop 6).toString).map fun ag => { ag with plans := tunedPlans }
  else if name.startsWith "infer-" then
    (agentOf (name.drop 6).toString).map fun ag => { ag with know := .infer, field := fieldPriors }
  else if name.startsWith "value-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := learnedModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "mvalue-" then
    (agentOf (name.drop 7).toString).map fun ag =>
      { ag with evals := matchupBase.map (fun (n, m) => (n, m.eval)),
                vsEvals := matchupModels.map fun (k, m) => (k, m.eval) }
  else if name.startsWith "mbase-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := matchupBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "smvalue-" then
    (agentOf (name.drop 8).toString).map fun ag =>
      { ag with evals := signedBase.map (fun (n, m) => (n, m.eval)),
                vsEvals := signedModels.map fun (k, m) => (k, m.eval) }
  else if name.startsWith "smbase-" then
    (agentOf (name.drop 7).toString).map fun ag =>
      { ag with evals := signedBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pvalue-" then
    (agentOf (name.drop 7).toString).map fun ag =>
      { ag with evals := pairedModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pfull-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := pairedFull.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "pbase-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := pairedBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xfull-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := exploitFull.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xvalue-" then
    (agentOf (name.drop 7).toString).map fun ag =>
      { ag with evals := exploitModels.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "xbase-" then
    (agentOf (name.drop 6).toString).map fun ag =>
      { ag with evals := exploitBase.map fun (n, m) => (n, m.eval) }
  else if name.startsWith "prior-" then
    (agentOf (name.drop 6).toString).map fun ag => { ag with know := .prior, field := fieldPriors }
  else
  match name.splitOn ":" with
  | ["greedy"] => some {}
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

import Hearthstone.ValueModels

/-! 按名字找 AI（`simulate`、`learn` 用） -/

namespace Hearthstone.Sim

open Hearthstone.Value

/-- 按名字找 AI：`greedy`、`search`、`look`，或者 `search:束宽`、`look:计划数:补全次数`，
`ahead`（`ahead:k`）是考虑对手、再让最好的 3 个（`k` 个）计划往后看自己的下一个回合；
前面加 `tuned-`（比如 `tuned-look`）就用每套牌自己调出来的权重（`tunedPlans`）；
前面加 `infer-` 或 `prior-` 就不知道对手的牌表，从八套牌里同一个职业的卡组推断（`Know`）；
前面加 `value-` 就用学出来的胜率（`learnedModels`）代替局面分；
前面加 `mvalue-` 就用按对手的卡组分开学的胜率（`matchupModels`），
`mbase-` 是对照：同一批数据上只按自己的卡组学的胜率（`matchupBase`） -/
partial def agentOf (name : String) : Option Agent :=
  if name.startsWith "tuned-" then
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
  else if name.startsWith "prior-" then
    (agentOf (name.drop 6).toString).map fun ag => { ag with know := .prior, field := fieldPriors }
  else
  match name.splitOn ":" with
  | ["greedy"] => some {}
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

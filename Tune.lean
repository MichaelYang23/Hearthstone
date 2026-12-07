import Hearthstone.Sim

/-!
用自我对战调整局面分的权重：`lake exe tune [每对牌组每种先后手的局数] [轮数] [随机种子]`。

做法是**逐个坐标爬山**：
* 权重先乘 4（`Weights.scale`），这样每次能调 1/4 左右；乘一个常数不改变 AI 的任何决定
  （AI 只比较分数的大小，求平均也一样）。
* 每一轮依次试每一个权重：加一步，打不过就减一步。一步是当前值的 1/4（至少 1）。
* 「打得过」：新权重和当前权重对打，16 对牌组 A 先手、B 先手各 `n` 局（双方都用整回合搜索），
  胜率至少 52% 才换成新权重。每次对打用新的随机种子，免得调出来的权重只适合某几个种子。
* 一轮里一个权重都没换就停。

调权重用的是整回合搜索 AI（比考虑对手的 AI 快十几倍）；调完再用考虑对手的 AI、用没用过的种子单独验证。
**这一步的结果是统计结论**：胜率有抽样误差，52% 的门槛挡不住所有的偶然。
-/

open Hearthstone.Sim

/-- 权重的名字、取值和修改 -/
def fields : List (String × (Weights → Int) × (Weights → Int → Weights)) :=
  [ ("atk", (·.atk), fun w v => { w with atk := v }),
    ("hp", (·.hp), fun w v => { w with hp := v }),
    ("taunt", (·.taunt), fun w v => { w with taunt := v }),
    ("shield", (·.shield), fun w v => { w with shield := v }),
    ("windfury", (·.windfury), fun w v => { w with windfury := v }),
    ("deathrattle", (·.deathrattle), fun w v => { w with deathrattle := v }),
    ("reborn", (·.reborn), fun w v => { w with reborn := v }),
    ("lifesteal", (·.lifesteal), fun w v => { w with lifesteal := v }),
    ("poisonous", (·.poisonous), fun w v => { w with poisonous := v }),
    ("spellDamage", (·.spellDamage), fun w v => { w with spellDamage := v }),
    ("trigger", (·.trigger), fun w v => { w with trigger := v }),
    ("aura", (·.aura), fun w v => { w with aura := v }),
    ("weapon", (·.weapon), fun w v => { w with weapon := v }),
    ("hand", (·.hand), fun w v => { w with hand := v }),
    ("secret", (·.secret), fun w v => { w with secret := v }),
    ("life", (·.life), fun w v => { w with life := v }),
    ("life15", (·.life15), fun w v => { w with life15 := v }),
    ("life8", (·.life8), fun w v => { w with life8 := v }),
    ("oppLife", (·.oppLife), fun w v => { w with oppLife := v }),
    ("oppLife15", (·.oppLife15), fun w v => { w with oppLife15 := v }),
    ("oppLife8", (·.oppLife8), fun w v => { w with oppLife8 := v }) ]

def showWeights (w : Weights) : String :=
  ", ".intercalate (fields.map fun (n, get, _) => s!"{n} {get w}")

/-- 胜率（千分之几），平局算一半 -/
def permille (a b d : Nat) : Nat := (2 * a + d) * 1000 / (2 * (a + b + d))

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 100
  let rounds := ((args.drop 1).head? >>= String.toNat?).getD 3
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 9000
  let out ← IO.getStdout
  let agent (w : Weights) : Agent := { level := .search, w := w }
  let mut w : Weights := Weights.scale 4 {}
  let mut k := 0
  out.putStrLn s!"起点：{showWeights w}"
  for r in [0:rounds] do
    let mut changed := false
    for (name, get, set) in fields do
      let v := get w
      let step : Int := max 1 (v / 4)
      for dir in [1, -1] do
        let v' := v + dir * step
        if v' < 0 then continue
        let cand := set w v'
        let (a, b, d) := duel (seed + k) (agent cand) (agent w) n
        k := k + 1
        let rate := permille a b d
        let ok := rate ≥ 520
        out.putStrLn s!"第 {r + 1} 轮 {name} {v} → {v'}：{a} 胜 {b} 负 {d} 平，胜率 {rate}‰{if ok then "，换" else ""}"
        out.flush
        if ok then
          w := cand
          changed := true
          break
    out.putStrLn s!"第 {r + 1} 轮结束：{showWeights w}"
    out.flush
    if !changed then break
  out.putStrLn s!"结果：{showWeights w}"

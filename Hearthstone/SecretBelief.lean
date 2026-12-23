import Hearthstone.RobustLethal

/-!
# 对手的奥秘可能是哪几组，跟着对局的经过更新（第 15 条）

第 13、14 条的可能的世界只看对手的牌：对手还没亮出来的奥秘牌里，任何一组都算可能（`secretWorldsOf`）。
可是对局里看得到的更多：对手的一个奥秘生效以后，我方打出过随从、攻击过英雄，它都没有触发，它就不会是那几种。
第 14 条事后发现，只按张数算的斩杀概率太乐观（说 51% 的回合，换上真正的奥秘以后这回合有斩杀的只有 12%）。

这里把「对手的奥秘可能是哪几组」记在对手的 `Player.secretBelief` 里（`some ws`：只可能是 `ws` 里的某一组，按顺序），
按看到的经过更新：

* **经过一步以后**（`beliefAfter`）：把每一组可能的奥秘换进这一步之前的局面，同样走一遍。
  结果和真实的不一样（去掉对手的奥秘以后的局面不一样，或者触发了的奥秘的名字不一样），这一组就去掉；
  留下的换成走完以后还剩的奥秘。「一步」可以是一个动作（`State.step`），有随机结果的动作（用同一串随机数重做），
  或者回合结束时的触发器（`State.finishTurn`）。
* **对手又放了奥秘**（`extendBelief`）：每一组后面接上任何一组可能的新奥秘（和已有的、互相之间都不同名）。

证明了：

* `beliefAfter_sound`、`noteStep_tracks`：更新之前真正的奥秘在记着的组里，更新以后还在
  （真正的那一组换进去就是真实的局面，走一遍就是真实的结果）；
* `extendBelief_sound`：对手原来的奥秘在记着的组里、新放的奥秘都是可能的奥秘、所有的奥秘不同名时，
  真正的奥秘在接上以后的组里；
* `beliefWorlds_view`、`mem_beliefWorlds`：按记着的组筛过的可能的世界在我方看来一模一样，
  真正的奥秘（只要它在筛之前的世界里）还在里面。

所以去掉的都是不可能的组，真正的奥秘不会被去掉。

「换掉奥秘、别的不变，再走一遍」用的是真实的局面（包括看不到的手牌和牌库）。两边只有对手的奥秘不一样，
结果不一样只能是奥秘造成的。十六套牌里的奥秘触不触发只由看得到的东西决定（攻击了谁、打出了随从、
场上有没有空位、伤害是不是致命），所以实际上没有用到看不到的信息；触发了的奥秘会亮出来，名字看得到。
（第 19 条把这句话证明了，而且对效果 DSL 能写出来的所有卡牌都成立：`NoPeek.lean` 的 `beliefAfter_same`。）
-/

namespace Hearthstone.Hidden

open Hearthstone

/-! ## 经过一步以后 -/

/-- 把对手生效中的奥秘换成 `w`，别的不变 -/
def withSecrets (s : State) (w : List Secret) : State := { s with opp := { s.opp with secrets := w } }

theorem withSecrets_self (s : State) : withSecrets s s.opp.secrets = s := rfl

/-- 去掉对手生效中的奥秘（比较两个局面时，奥秘以外的部分） -/
def hideSecrets (s : State) : State := withSecrets s []

/-- 从 `before` 到 `after` 触发了（不在了）的奥秘的名字，按原来的顺序 -/
def firedNames (before after : List Secret) : List String :=
  (before.filter fun x => !after.contains x).map (·.name)

/-- 经过一步 `T`（从 `s` 到 `s'`）以后，可能的奥秘 `ws` 里还对得上的组，换成走完以后还剩的奥秘 -/
def beliefAfter (T : State → Option State) (s s' : State) (ws : List (List Secret)) : List (List Secret) :=
  ws.filterMap fun w =>
    match T (withSecrets s w) with
    | some t =>
      if hideSecrets t == hideSecrets s' && firedNames w t.opp.secrets == firedNames s.opp.secrets s'.opp.secrets
      then some t.opp.secrets else none
    | none => none

/-- **更新不会去掉真正的奥秘**：走之前对手真正的奥秘在 `ws` 里，走完以后真正剩下的奥秘在更新后的组里 -/
theorem beliefAfter_sound (T : State → Option State) (s s' : State) (ws : List (List Secret))
    (hw : s.opp.secrets ∈ ws) (hT : T s = some s') : s'.opp.secrets ∈ beliefAfter T s s' ws := by
  unfold beliefAfter
  rw [List.mem_filterMap]
  refine ⟨s.opp.secrets, hw, ?_⟩
  rw [withSecrets_self, hT]
  simp

/-- 局面里换上新的记录 -/
def setBelief (s : State) (b : Option (List (List Secret))) : State := { s with opp := { s.opp with secretBelief := b } }

/-- 记着的对得上真实：没有记，或者对手真正的奥秘在记着的组里 -/
def Tracks (s : State) : Prop := ∀ ws, s.opp.secretBelief = some ws → s.opp.secrets ∈ ws

/-- 经过一步 `T`（从 `s` 到 `s'`）以后，在 `s'` 上记下更新后的组；`s` 上没有记，`s'` 上也不记 -/
def noteStep (T : State → Option State) (s s' : State) : State :=
  match s.opp.secretBelief with
  | none => setBelief s' none
  | some ws => setBelief s' (some (beliefAfter T s s' ws))

/-- 记录对得上真实，经过一步、更新以后还对得上 -/
theorem noteStep_tracks (T : State → Option State) (s s' : State) (h : Tracks s) (hT : T s = some s') :
    Tracks (noteStep T s s') := by
  unfold noteStep
  cases hb : s.opp.secretBelief with
  | none => intro ws hws; simp [setBelief] at hws
  | some ws =>
    intro ws' hws'
    simp only [setBelief, Option.some.injEq] at hws'
    subst hws'
    exact beliefAfter_sound T s s' ws (h ws hb) hT

/-! ## 对手又放了奥秘 -/

/-- 从 `xs` 里按顺序挑出 `ys`：`ys` 的每一个都在 `xs` 里、互相不同名，`ys` 就是 `arrangements` 的一种 -/
theorem mem_arrangements : ∀ (ys xs : List Secret), (∀ y ∈ ys, y ∈ xs) →
    ys.Pairwise (fun a b => a.name ≠ b.name) → ys ∈ arrangements ys.length xs
  | [], _, _, _ => by simp [arrangements]
  | y :: ys, xs, hm, hp => by
    rw [List.pairwise_cons] at hp
    simp only [List.length_cons, arrangements, List.mem_flatMap, List.mem_map]
    refine ⟨y, hm y (by simp), ys, mem_arrangements ys _ ?_ hp.2, rfl⟩
    intro z hz
    rw [List.mem_filter]
    refine ⟨hm z (by simp [hz]), ?_⟩
    have := hp.1 z hz
    simp only [bne_iff_ne, ne_eq]
    exact fun h => this h.symm

/-- 对手生效中的奥秘从 `w` 变成 `n` 个（后面接上了新放的）：每一组后面接上任何一组可能的新奥秘
（从 `pool` 里挑，和这一组的、互相之间都不同名）。比 `n` 长的组去掉。 -/
def extendBelief (pool : List Secret) (n : Nat) (ws : List (List Secret)) : List (List Secret) :=
  ws.flatMap fun w =>
    if w.length ≤ n then
      (arrangements (n - w.length) (pool.filter fun x => !w.any (·.name == x.name))).map (w ++ ·)
    else []

/-- **接上新放的奥秘不会去掉真正的奥秘**：原来的奥秘 `w` 在记着的组里，新放的 `new` 都在 `pool` 里，
所有的奥秘不同名（规则保证同名的奥秘只能有一个），`w ++ new` 就在接上以后的组里 -/
theorem extendBelief_sound (pool : List Secret) (ws : List (List Secret)) (w new : List Secret)
    (hw : w ∈ ws) (hnew : ∀ x ∈ new, x ∈ pool) (hp : (w ++ new).Pairwise (fun a b => a.name ≠ b.name)) :
    w ++ new ∈ extendBelief pool (w ++ new).length ws := by
  unfold extendBelief
  rw [List.mem_flatMap]
  refine ⟨w, hw, ?_⟩
  rw [ite_eq_left (by simp), List.mem_map]
  refine ⟨new, ?_, rfl⟩
  rw [List.pairwise_append] at hp
  have hlen : (w ++ new).length - w.length = new.length := by simp
  rw [hlen]
  apply mem_arrangements new _ _ hp.2.1
  intro x hx
  rw [List.mem_filter]
  refine ⟨hnew x hx, ?_⟩
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  intro y hy heq
  exact hp.2.2 y hy x hx heq

/-! ## 按记录筛过的可能的世界 -/

/-- 和记录对得上的可能的世界：`secretWorldsOf` 里对手的奥秘在记着的组里的那些（顺序不变）；没有记就是全部 -/
def beliefWorlds (s : State) : List State :=
  match s.opp.secretBelief with
  | none => secretWorldsOf s
  | some ws => (secretWorldsOf s).filter fun w => ws.contains w.opp.secrets

theorem beliefWorlds_sub (s : State) : ∀ w ∈ beliefWorlds s, w ∈ secretWorldsOf s := by
  unfold beliefWorlds
  cases s.opp.secretBelief with
  | none => exact fun _ h => h
  | some ws => exact fun w h => (List.mem_filter.mp h).1

/-- 筛过的世界在我方看来一模一样（所以第 13、14 条的判定和证明都能直接用在它们上面） -/
theorem beliefWorlds_view (s : State) : ∀ w ∈ beliefWorlds s, view w = view s :=
  fun w h => view_secretWorldsOf s w (beliefWorlds_sub s w h)

/-- **筛过以后真正的奥秘还在**：筛之前有一个世界的奥秘是 `xs`（比如对手真正的奥秘），
记录对得上真实（`xs` 在记着的组里），筛过以后这个世界还在 -/
theorem mem_beliefWorlds (s : State) (w : State) (hw : w ∈ secretWorldsOf s)
    (hb : ∀ ws, s.opp.secretBelief = some ws → w.opp.secrets ∈ ws) : w ∈ beliefWorlds s := by
  unfold beliefWorlds
  cases h : s.opp.secretBelief with
  | none => exact hw
  | some ws => exact List.mem_filter.mpr ⟨hw, by simpa using hb ws h⟩

end Hearthstone.Hidden

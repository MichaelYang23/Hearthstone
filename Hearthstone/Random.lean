import Hearthstone.TurnBound

/-!
# 随机效果与「斩杀的概率」

确定性引擎（`Rules.lean`）回答的是「有没有一定能斩杀的打法」。有了随机效果，
问题变成：**用最好的打法，斩杀的概率是多少？**

这里的做法：

* `Dist α`：有限概率分布，就是一列「（概率，结果）」，概率是精确的有理数 `Rat`；
* 随机法术结算后不是得到一个局面，而是得到局面上的一个分布（`State.stepR`）；
* **发现**：随机给出几张牌，玩家看到之后再选一张。所以一步的结果是「选项列表」上的分布：
  先随机出一组选项（每个选项是选了它之后的局面），玩家再从中选最好的一个。
  普通的动作和随机法术只有一个选项；
* `winProb n s`：在局面 `s` 下、最多再做 `n` 个动作时，最优打法的斩杀概率。
  这就是期望最大化（expectimax）：轮到我选动作或者选发现的牌时取最大值，轮到随机数时取期望。

主要结论：

* `winProb_stable`：搜索深度达到回合内动作数的上界 `budget` 之后，再加深也不会改变结果。
  所以 `State.lethalProb s := winProb s.budget s` 就是这回合**精确的**最优斩杀概率；
* `winProb_nonneg`、`winProb_le_one`：它确实是一个概率；
* `State.lethalProb_of_hasLethal`：确定性引擎找得到斩杀时，概率引擎给出的概率是 1。
  也就是说，概率引擎是确定性引擎的推广。

具体的概率由 Lean 的内核精确算出（`decide +kernel`），没有浮点误差，也不是蒙特卡洛模拟。
-/

namespace Hearthstone

/-! ## 有限概率分布 -/

/-- 有限概率分布：一列「（概率，结果）」。同一个结果可以出现多次，概率相加。 -/
abbrev Dist (α : Type) := List (Rat × α)

namespace Dist

variable {α β : Type}

/-- 必然发生的结果 -/
def pure (x : α) : Dist α := [(1, x)]

/-- 在 `xs` 中等概率地选一个 -/
def uniform (xs : List α) : Dist α := xs.map fun x => (1 / (xs.length : Rat), x)

/-- 先按 `d` 抽一个结果 `x`，再按 `f x` 抽 -/
def bind (d : Dist α) (f : α → Dist β) : Dist β :=
  d.flatMap fun px => (f px.2).map fun qy => (px.1 * qy.1, qy.2)

/-- 对每个结果做同一个确定的变换 -/
def mapOut (f : α → β) (d : Dist α) : Dist β := d.map fun px => (px.1, f px.2)

/-- 期望 -/
def expect (d : Dist α) (f : α → Rat) : Rat := (d.map fun px => px.1 * f px.2).sum

/-- 「是概率分布」：每个概率非负，总和为 1 -/
def IsProb (d : Dist α) : Prop := (∀ px ∈ d, 0 ≤ px.1) ∧ (d.map Prod.fst).sum = 1

end Dist

/-! ## 随机效果 -/

/-- 能被随机效果选中的敌方角色：敌方英雄，以及生命值大于 0 的敌方随从。
（和真实游戏一样，已经受到致命伤害、但还没进行死亡结算的随从不会再被选中。） -/
def State.randomEnemyTargets (s : State) : List Target :=
  Target.hero .enemy ::
    ((List.range s.opp.board.length).filter
        (fun j => (s.opp.board[j]?).any (fun m => decide (0 < m.hp)))).map
      (Target.minion .enemy)

/-- 一枚飞弹：随机选一个敌方角色，造成 1 点伤害 -/
def State.missile (s : State) : Dist State :=
  Dist.uniform (s.randomEnemyTargets.map fun t => s.dealDamage t 1)

/-- `k` 枚飞弹，一枚一枚地结算 -/
def State.missiles : Nat → State → Dist State
  | 0, s => Dist.pure s
  | k + 1, s => s.missile.bind (State.missiles k)

def RandomEffect.resolve : RandomEffect → State → Dist State
  | .missiles k, s => s.missiles k

/-! ## 发现 -/

/-- `l` 中所有 `k` 个元素的子列表（保持原来的顺序） -/
def subsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

/-- 发现给出的选项：从候选的牌中随机给出三张不同的牌，每一组三张的概率相同；
候选不到三张时全部给出 -/
def Dist.offers {α : Type} (cs : List α) : Dist (List α) :=
  match subsets 3 cs with
  | [] => Dist.pure cs
  | o :: os => Dist.uniform (o :: os)

/-- 发现的候选牌：来源里符合条件的牌，同一张牌只算一次（真实游戏不会给出重复的选项）。
从卡池发现、复制牌库里的牌时，不考虑本身会发现的牌（否则可以无限地发现下去，一回合的动作数就没有上界了）。 -/
def State.discoverCandidates (s : State) (d : Discover) : List Card :=
  match d.source with
  | .pool => ((s.me.pool.filter d.filter.ok).filter fun c => c.discover.isNone).eraseDups
  | .deck => (s.me.deck.filter d.filter.ok).eraseDups
  | .deckCopy => ((s.me.deck.filter d.filter.ok).filter fun c => c.discover.isNone).eraseDups

/-- 选了牌 `c`：
* 从牌库发现：把它从牌库里抽出来（手牌满了就爆掉）；
* 否则：把它放进手牌（手牌满了就没了）。本身会发现的牌不放进手牌（候选里本来就没有它）。 -/
def Player.gain (p : Player) (src : DiscoverSource) (c : Card) : Player :=
  match src with
  | .deck =>
    if c ∈ p.deck then
      { p with deck := p.deck.erase c, hand := if p.hand.length < maxHand then p.hand ++ [c] else p.hand }
    else p
  | _ => if p.hand.length < maxHand && c.discover.isNone then { p with hand := p.hand ++ [c] } else p

/-- 进行一次发现：随机给出选项，每个选项是「选了这张牌之后」的局面。没有候选牌时什么也不发生。 -/
def State.discover (s : State) (d : Discover) : Dist (List State) :=
  match s.discoverCandidates d with
  | [] => Dist.pure [s]
  | c :: cs => (Dist.offers (c :: cs)).mapOut fun o => o.map fun x => { s with me := s.me.gain d.source x }

/-! ## 带随机性的一步 -/

/-- 打出一张随机法术（不指定目标）。确定性引擎不处理随机法术，这里补上，和 `State.cast` 的顺序一样：
检查法力（算上光环），支付费用；被对手的反制奥秘反制时什么也不发生；否则记下过载，结算「施放法术时」的奥秘和触发器，
加上法术伤害（多发射几枚飞弹）后结算随机效果，再对每个可能的结果结算「施放法术之后」的奥秘和触发器、
「打出三张牌」的奥秘、受伤（治疗、召唤）触发器和死亡。 -/
def State.playRandom (s : State) : Action → Option (Dist State)
  | .play i none false none =>
    match s.me.hand[i]? with
    | none => none
    | some c =>
      match c.kind with
      | .randomSpell r =>
        if s.gameOver || !decide (s.me.costOf c ≤ s.me.avail) then none
        else some (match (s.spend i c).counterspell with
          | some s' => Dist.pure s'.afterPlay.settle
          | none => Dist.mapOut (fun x => x.afterSpell.afterPlay.settle)
              ((r.boost s.me.spellDamage).resolve ((s.spend i c).owe c.overload).beforeSpell))
      | _ => none
  | _ => none

/-- 和 `State.play` 一样支付费用、结算第 `i` 张手牌 `c`（随从放在第 `p` 个位置），再结算触发器和死亡
（不检查合法性） -/
def State.playAs (s : State) (i : Nat) (c : Card) (t : Option Target) (ch : Bool) (p : Nat) : State :=
  (((s.spend i c).resolveCard c.name (s.kindOf c ch) t c.overload p).afterPlay).settle

/-- 以目标 `t`、选择 `ch` 打出第 `i` 张手牌 `c`，它会进行发现 `d`：和 `State.play` 一样检查合法性、
支付费用、结算这张牌，结算完触发器和死亡之后再进行发现（真实游戏里，发现的牌也是在这一串结算结束时
才放进手牌）。被反制的法术不会发现。 -/
def State.discoverPlay (s : State) (i : Nat) (t : Option Target) (ch : Bool) (sl : Option Nat) (c : Card)
    (d : Discover) : Option (Dist (List State)) :=
  if s.gameOver || !s.wellFormed (.play i t ch sl) || !s.canPlayAs c t ch || !s.slotOk (s.kindOf c ch) sl then none
  else if (s.kindOf c ch).isSpell && s.counterspell.isSome then some (Dist.pure [s.playAs i c t ch (s.slotPos sl)])
  else some ((s.playAs i c t ch (s.slotPos sl)).discover d)

/-- 打出一张会发现的牌（确定性引擎不打出它） -/
def State.playDiscover (s : State) : Action → Option (Dist (List State))
  | .play i t ch sl => s.me.hand[i]?.bind fun c => c.discover.bind (s.discoverPlay i t ch sl c)
  | _ => none

/-- 带随机性的一步，结果是「选项列表」上的分布：确定性引擎能执行的动作，结果是必然的，只有一个选项；
否则尝试把它当作打出一张随机法术（每个结果只有一个选项），或者打出一张会发现的牌。`none` 表示不合法。 -/
def State.stepR (s : State) (a : Action) : Option (Dist (List State)) :=
  match s.step a with
  | some s' => some (Dist.pure [s'])
  | none =>
    match s.playRandom a with
    | some d => some (d.mapOut fun x => [x])
    | none => s.playDiscover a

/-! ## 最优斩杀概率（expectimax） -/

/-- 一列数的最大值；空列表为 0（「什么都不做」的斩杀概率是 0）。 -/
def maxList (l : List Rat) : Rat := l.foldr max 0

/-- 在局面 `s` 下执行动作 `a`、之后的价值由 `v` 给出时，这个动作的价值：
对随机出的每组选项，取最好的选项，再求期望。不合法的动作价值为 0。 -/
def State.actionValue (s : State) (v : State → Rat) (a : Action) : Rat :=
  match s.stepR a with
  | some d => d.expect fun l => maxList (l.map v)
  | none => 0

/-- 最多再做 `n` 个动作时，最优打法的斩杀概率 -/
def winProb : Nat → State → Rat
  | 0, s => if s.wins then 1 else 0
  | n + 1, s => if s.wins then 1 else maxList (s.candidates.map (s.actionValue (winProb n)))

/-- 这回合的最优斩杀概率。由 `winProb_stable`，再加深搜索也不会改变它。 -/
def State.lethalProb (s : State) : Rat := winProb s.budget s

/-- 第一步执行 `a`、之后按最优打法继续时的斩杀概率。不合法的动作为 0。 -/
def State.lethalProbAfter (s : State) (a : Action) : Rat :=
  match s.stepR a with
  | some d => d.expect fun l => maxList (l.map State.lethalProb)
  | none => 0

/-! ## 关于分布的引理 -/

namespace Dist

variable {α β : Type}

theorem mem_pure {x : α} {y : Rat × α} (h : y ∈ pure x) : y = (1, x) := by
  simpa [pure] using h

theorem mem_uniform {xs : List α} {y : Rat × α} (h : y ∈ uniform xs) :
    y.1 = 1 / (xs.length : Rat) ∧ y.2 ∈ xs := by
  simp only [uniform, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨rfl, hx⟩

theorem mem_bind {d : Dist α} {f : α → Dist β} {y : Rat × β} (h : y ∈ d.bind f) :
    ∃ px ∈ d, ∃ qy ∈ f px.2, y = (px.1 * qy.1, qy.2) := by
  simp only [bind, List.mem_flatMap, List.mem_map] at h
  obtain ⟨px, hpx, qy, hqy, rfl⟩ := h
  exact ⟨px, hpx, qy, hqy, rfl⟩

theorem mem_mapOut {f : α → β} {d : Dist α} {y : Rat × β} (h : y ∈ d.mapOut f) :
    ∃ px ∈ d, y = (px.1, f px.2) := by
  simp only [mapOut, List.mem_map] at h
  obtain ⟨px, hpx, rfl⟩ := h
  exact ⟨px, hpx, rfl⟩

@[simp] theorem expect_nil (f : α → Rat) : expect [] f = 0 := rfl

@[simp] theorem expect_cons (px : Rat × α) (d : Dist α) (f : α → Rat) :
    expect (px :: d) f = px.1 * f px.2 + expect d f := by
  simp [expect]

theorem expect_pure (x : α) (f : α → Rat) : expect (pure x) f = f x := by
  simp [pure, Rat.one_mul, Rat.add_zero]

theorem expect_congr {d : Dist α} {f g : α → Rat} (h : ∀ px ∈ d, f px.2 = g px.2) :
    expect d f = expect d g := by
  induction d with
  | nil => rfl
  | cons px d ih =>
    simp only [expect_cons]
    rw [h px (List.mem_cons_self ..), ih (fun qy hq => h qy (List.mem_cons_of_mem _ hq))]

/-- 期望夹在 0 和概率总和之间（`f` 的取值在 `[0, 1]` 里时） -/
theorem expect_bounds {d : Dist α} {f : α → Rat} (hd : ∀ px ∈ d, 0 ≤ px.1)
    (hf : ∀ px ∈ d, 0 ≤ f px.2 ∧ f px.2 ≤ 1) :
    0 ≤ expect d f ∧ expect d f ≤ (d.map Prod.fst).sum := by
  induction d with
  | nil => simp
  | cons px d ih =>
    have hp := hd px (List.mem_cons_self ..)
    obtain ⟨hf0, hf1⟩ := hf px (List.mem_cons_self ..)
    obtain ⟨ih0, ih1⟩ := ih (fun qy hq => hd qy (List.mem_cons_of_mem _ hq))
      (fun qy hq => hf qy (List.mem_cons_of_mem _ hq))
    have h1 : 0 ≤ px.1 * f px.2 := Rat.mul_nonneg hp hf0
    have h2 : px.1 * f px.2 ≤ px.1 * 1 := Rat.mul_le_mul_of_nonneg_left hf1 hp
    simp only [expect_cons, List.map_cons, List.sum_cons]
    constructor <;> grind

theorem isProb_pure (x : α) : IsProb (pure x) := by
  refine ⟨fun px h => ?_, ?_⟩
  · rw [mem_pure h]; show (0 : Rat) ≤ 1; decide
  · simp [pure, Rat.add_zero]

theorem sum_const_fst (xs : List α) (c : Rat) :
    ((xs.map fun x => (c, x)).map Prod.fst).sum = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    grind

theorem isProb_uniform {xs : List α} (h : xs ≠ []) : IsProb (uniform xs) := by
  have hn : (0 : Rat) < xs.length := Rat.natCast_pos.mpr (List.length_pos_iff.mpr h)
  have hinv : 0 < (xs.length : Rat)⁻¹ := Rat.inv_pos.mpr hn
  refine ⟨fun px hpx => ?_, ?_⟩
  · rw [(mem_uniform hpx).1, Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt hinv
  · simp only [uniform, sum_const_fst]
    grind

theorem sum_fst_scale (p : Rat) (l : Dist β) :
    ((l.map fun qy => (p * qy.1, qy.2)).map Prod.fst).sum = p * (l.map Prod.fst).sum := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons qy l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Rat.mul_add]

theorem isProb_bind {d : Dist α} {f : α → Dist β} (hd : IsProb d)
    (hf : ∀ px ∈ d, IsProb (f px.2)) : IsProb (d.bind f) := by
  refine ⟨fun qy hq => ?_, ?_⟩
  · obtain ⟨px, hpx, ry, hry, rfl⟩ := mem_bind hq
    exact Rat.mul_nonneg (hd.1 px hpx) ((hf px hpx).1 ry hry)
  · rw [← hd.2]
    clear hd
    induction d with
    | nil => rfl
    | cons px d ih =>
      simp only [bind, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [sum_fst_scale, (hf px (List.mem_cons_self ..)).2, Rat.mul_one,
        ih (fun qy hq => hf qy (List.mem_cons_of_mem _ hq))]

theorem isProb_mapOut {d : Dist α} (f : α → β) (hd : IsProb d) : IsProb (d.mapOut f) := by
  refine ⟨fun qy hq => ?_, ?_⟩
  · obtain ⟨px, hpx, rfl⟩ := mem_mapOut hq
    exact hd.1 px hpx
  · have : (d.mapOut f).map Prod.fst = d.map Prod.fst := by simp [mapOut]
    rw [this]; exact hd.2

end Dist

/-! ## 随机的一步：仍然是概率分布，预算仍然严格减少 -/

/-- 随机目标都在敌方：飞弹不改变我方的任何东西 -/
theorem State.missile_me {s : State} {y : Rat × State} (h : y ∈ s.missile) : y.2.me = s.me := by
  have hy := (Dist.mem_uniform h).2
  simp only [List.mem_map] at hy
  obtain ⟨t, ht, hty⟩ := hy
  rw [← hty]
  simp only [State.randomEnemyTargets, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨j, -, rfl⟩ <;> rfl

theorem State.missile_isProb (s : State) : Dist.IsProb s.missile :=
  Dist.isProb_uniform (by simp [State.randomEnemyTargets])

theorem State.missiles_me (k : Nat) :
    ∀ (s : State) (y : Rat × State), y ∈ s.missiles k → y.2.me = s.me := by
  induction k with
  | zero => intro s y h; rw [Dist.mem_pure h]
  | succ k ih =>
    intro s y h
    obtain ⟨px, hpx, qy, hqy, rfl⟩ := Dist.mem_bind h
    rw [ih px.2 qy hqy, State.missile_me hpx]

theorem State.missiles_isProb (k : Nat) : ∀ s : State, Dist.IsProb (s.missiles k) := by
  induction k with
  | zero => intro s; exact Dist.isProb_pure s
  | succ k ih => intro s; exact Dist.isProb_bind (State.missile_isProb s) (fun px _ => ih px.2)

theorem RandomEffect.resolve_me (r : RandomEffect) (s : State) {y : Rat × State}
    (h : y ∈ r.resolve s) : y.2.me = s.me := by
  cases r with
  | missiles k => exact State.missiles_me k s y h

theorem RandomEffect.resolve_isProb (r : RandomEffect) (s : State) :
    Dist.IsProb (r.resolve s) := by
  cases r with
  | missiles k => exact State.missiles_isProb k s

theorem State.playRandom_spec {s : State} {a : Action} {d : Dist State}
    (h : s.playRandom a = some d) :
    Dist.IsProb d ∧ ∀ y ∈ d, y.2.budget < s.budget := by
  unfold State.playRandom at h
  split at h
  · rename_i i
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · rename_i r hk
        split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          have h3 := State.spend_budget hc
          have := c.weight_pos
          split
          · rename_i s' hs'
            refine ⟨Dist.isProb_pure _, fun y hy => ?_⟩
            rw [Dist.mem_pure hy]
            dsimp only
            have := ((State.counterspell_le hs').trans ((State.afterPlay_le _).trans (State.settle_le _))).budget
            omega
          · refine ⟨Dist.isProb_mapOut _ (RandomEffect.resolve_isProb _ _), fun y hy => ?_⟩
            obtain ⟨px, hpx, rfl⟩ := Dist.mem_mapOut hy
            dsimp only
            have h1 := ((State.afterSpell_le px.2).trans ((State.afterPlay_le _).trans (State.settle_le _))).budget
            have h2 : px.2.budget = ((s.spend i c).owe c.overload).beforeSpell.budget := by
              unfold State.budget; rw [RandomEffect.resolve_me _ _ hpx]
            have h4 := (((s.spend i c).owe_le c.overload).trans (State.beforeSpell_le _)).budget
            omega
      · contradiction
  · contradiction

/-! ## 发现：仍然是概率分布，预算仍然严格减少 -/

theorem Dist.offers_isProb {α : Type} (cs : List α) : Dist.IsProb (Dist.offers cs) := by
  unfold Dist.offers
  split
  · exact Dist.isProb_pure _
  · exact Dist.isProb_uniform (by simp)

/-- 选一张发现的牌，只改动手牌和牌库 -/
theorem Player.gain_shape (p : Player) (src : DiscoverSource) (c : Card) :
    (p.gain src c).board = p.board ∧ (p.gain src c).heroAttacks = p.heroAttacks ∧
      (p.gain src c).heroPowerUsed = p.heroPowerUsed := by
  unfold Player.gain
  cases src <;> simp only <;> split <;> exact ⟨rfl, rfl, rfl⟩

/-- 选一张发现的牌，牌数最多多 1：从牌库抽出来不改变牌数，其他情况多一张不会发现的牌 -/
theorem Player.gain_cards (p : Player) (src : DiscoverSource) (c : Card) :
    (p.gain src c).cards ≤ p.cards + 1 := by
  unfold Player.gain
  cases src with
  | deck =>
    dsimp only
    by_cases hc : c ∈ p.deck
    · have := weight_erase hc
      by_cases hl : p.hand.length < maxHand
      · simp only [hc, hl, ↓reduceIte, Player.cards, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · simp only [hc, hl, ↓reduceIte, Player.cards]
        omega
    · simp only [hc, ↓reduceIte]
      omega
  | pool | deckCopy =>
    simp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hw : c.weight = 1 := by simp [Card.weight, Option.isNone_iff_eq_none.mp h.2]
      unfold Player.cards
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · omega

/-- 发现给出一个概率分布，每个选项的预算最多多 5（多了一张牌） -/
theorem State.discover_spec (s : State) (d : Discover) :
    Dist.IsProb (s.discover d) ∧ ∀ y ∈ s.discover d, ∀ x ∈ y.2, x.budget ≤ s.budget + 5 := by
  unfold State.discover
  split
  · refine ⟨Dist.isProb_pure _, fun y hy x hx => ?_⟩
    rw [Dist.mem_pure hy] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    omega
  · refine ⟨Dist.isProb_mapOut _ (Dist.offers_isProb _), fun y hy x hx => ?_⟩
    obtain ⟨px, -, rfl⟩ := Dist.mem_mapOut hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    have h1 := s.me.gain_cards d.source c
    obtain ⟨h2, h3, h4⟩ := s.me.gain_shape d.source c
    show 5 * (s.me.gain d.source c).cards + potential (s.me.gain d.source c).board +
        (s.me.gain d.source c).heroBudget ≤ _
    unfold State.budget Player.heroBudget
    rw [h2, h3, h4]
    omega

/-- 打出一张牌（不进行发现）：预算至少减「5 × 这张牌的分量 - 4」 -/
theorem State.playAs_budget {s : State} {i : Nat} {c : Card} (hc : s.me.hand[i]? = some c)
    (t : Option Target) (ch : Bool) (p : Nat) : (s.playAs i c t ch p).budget + 5 * c.weight ≤ s.budget + 4 := by
  have h1 := State.spend_budget hc
  have h2 := State.resolveCard_budget (s.spend i c) c.name (s.kindOf c ch) t c.overload p
  have h3 := ((State.afterPlay_le ((s.spend i c).resolveCard c.name (s.kindOf c ch) t
    c.overload p)).trans (State.settle_le _)).budget
  unfold State.playAs
  omega

/-- 打出一张会发现的牌：结果是一个概率分布，每个选项都让预算严格减少
（这张牌算 2 张，打出它 -10；随从最多 +4；发现的牌最多 +5） -/
theorem State.discoverPlay_spec {s : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    {c : Card} {dsc : Discover} {d : Dist (List State)} (hc : s.me.hand[i]? = some c)
    (hd : c.discover = some dsc) (h : s.discoverPlay i t ch sl c dsc = some d) :
    Dist.IsProb d ∧ ∀ y ∈ d, ∀ x ∈ y.2, x.budget < s.budget := by
  unfold State.discoverPlay at h
  have h1 := State.playAs_budget hc t ch (s.slotPos sl)
  have hw : c.weight = 2 := by simp [Card.weight, hd]
  by_cases g1 : (s.gameOver || !s.wellFormed (Action.play i t ch sl) || !s.canPlayAs c t ch ||
      !s.slotOk (s.kindOf c ch) sl) = true
  · rw [ite_eq_left g1] at h; contradiction
  · rw [ite_eq_right g1] at h
    by_cases g2 : ((s.kindOf c ch).isSpell && s.counterspell.isSome) = true
    · rw [ite_eq_left g2, Option.some.injEq] at h
      subst h
      refine ⟨Dist.isProb_pure _, fun y hy x hx => ?_⟩
      rw [Dist.mem_pure hy] at hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      omega
    · rw [ite_eq_right g2, Option.some.injEq] at h
      subst h
      obtain ⟨hp, hb⟩ := State.discover_spec (s.playAs i c t ch (s.slotPos sl)) dsc
      exact ⟨hp, fun y hy x hx => by have := hb y hy x hx; omega⟩

/-- 打出会发现的牌成功，就是：手牌里确实有这张牌、它会发现 -/
theorem State.playDiscover_some {s : State} {a : Action} {d : Dist (List State)}
    (h : s.playDiscover a = some d) :
    ∃ i t ch sl c dsc, a = .play i t ch sl ∧ s.me.hand[i]? = some c ∧ c.discover = some dsc ∧
      s.discoverPlay i t ch sl c dsc = some d := by
  cases a with
  | play i t ch sl =>
    simp only [State.playDiscover] at h
    cases hc : s.me.hand[i]? with
    | none => rw [hc] at h; contradiction
    | some c =>
      cases hd : c.discover with
      | none => rw [hc] at h; simp only [Option.bind_some, hd] at h; contradiction
      | some dsc =>
        rw [hc] at h
        simp only [Option.bind_some, hd] at h
        exact ⟨i, t, ch, sl, c, dsc, rfl, hc, hd, h⟩
  | attack _ _ => simp only [State.playDiscover] at h; contradiction
  | heroAttack _ => simp only [State.playDiscover] at h; contradiction
  | heroPower _ => simp only [State.playDiscover] at h; contradiction

theorem State.playDiscover_spec {s : State} {a : Action} {d : Dist (List State)}
    (h : s.playDiscover a = some d) :
    Dist.IsProb d ∧ ∀ y ∈ d, ∀ x ∈ y.2, x.budget < s.budget := by
  obtain ⟨i, t, ch, sl, c, dsc, -, hc, hd, h⟩ := State.playDiscover_some h
  exact State.discoverPlay_spec hc hd h

/-- 带随机性的一步给出一个概率分布，而且每个可能的结果的每个选项都让预算严格减少 -/
theorem State.stepR_spec {s : State} {a : Action} {d : Dist (List State)}
    (h : s.stepR a = some d) :
    Dist.IsProb d ∧ ∀ y ∈ d, ∀ x ∈ y.2, x.budget < s.budget := by
  unfold State.stepR at h
  cases hs : s.step a with
  | some s' =>
    simp only [hs, Option.some.injEq] at h
    subst h
    refine ⟨Dist.isProb_pure _, fun y hy x hx => ?_⟩
    rw [Dist.mem_pure hy] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact State.step_budget hs
  | none =>
    simp only [hs] at h
    cases hr : s.playRandom a with
    | some d' =>
      simp only [hr, Option.some.injEq] at h
      subst h
      obtain ⟨hp, hb⟩ := State.playRandom_spec hr
      refine ⟨Dist.isProb_mapOut _ hp, fun y hy x hx => ?_⟩
      obtain ⟨px, hpx, rfl⟩ := Dist.mem_mapOut hy
      simp only [List.mem_singleton] at hx
      subst hx
      exact hb px hpx
    | none =>
      simp only [hr] at h
      exact State.playDiscover_spec h

/-! ## 最大值的引理 -/

theorem le_maxList {l : List Rat} {x : Rat} (h : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [maxList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · grind
    · have := ih h; grind

theorem maxList_bounds {l : List Rat} (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ maxList l ∧ maxList l ≤ 1 := by
  induction l with
  | nil => simp only [maxList, List.foldr_nil]; decide
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [maxList, List.foldr_cons] at ih' ⊢
    constructor <;> grind

theorem maxList_eq_zero {l : List Rat} (h : ∀ x ∈ l, x = 0) : maxList l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [maxList, List.foldr_cons] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    decide

theorem maxList_singleton {x : Rat} (h : 0 ≤ x) : maxList [x] = x := by
  simp only [maxList, List.foldr_cons, List.foldr_nil]
  grind

theorem Dist.expect_zero {α : Type} (d : Dist α) : d.expect (fun _ => 0) = 0 := by
  induction d with
  | nil => rfl
  | cons px d ih => rw [Dist.expect_cons, ih, Rat.mul_zero, Rat.add_zero]

/-- 选项列表都是空的（预算已经用完），期望就是 0 -/
theorem Dist.expect_maxList_nil {d : Dist (List State)} {v : State → Rat} (h : ∀ y ∈ d, y.2 = []) :
    d.expect (fun l => maxList (l.map v)) = 0 := by
  rw [Dist.expect_congr (g := fun _ => 0) (fun y hy => by rw [h y hy]; rfl), Dist.expect_zero]

/-! ## `winProb` 的性质 -/

theorem State.actionValue_congr {s : State} {v w : State → Rat} {a : Action}
    (h : ∀ d, s.stepR a = some d → ∀ y ∈ d, ∀ x ∈ y.2, v x = w x) :
    s.actionValue v a = s.actionValue w a := by
  unfold State.actionValue
  cases hd : s.stepR a with
  | none => rfl
  | some d =>
    apply Dist.expect_congr
    intro y hy
    rw [List.map_congr_left (h d hd y hy)]

theorem winProb_zero (s : State) : winProb 0 s = if s.wins then 1 else 0 := rfl

theorem winProb_succ (n : Nat) (s : State) :
    winProb (n + 1) s =
      if s.wins then 1 else maxList (s.candidates.map (s.actionValue (winProb n))) := rfl

/-- 预算用完以后，多搜一步不会改变结果 -/
theorem winProb_succ_eq : ∀ (n : Nat) (s : State), s.budget ≤ n → winProb (n + 1) s = winProb n s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [winProb_succ, winProb_zero]
    have : maxList (s.candidates.map (s.actionValue (winProb 0))) = 0 := by
      apply maxList_eq_zero
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      unfold State.actionValue
      cases hd : s.stepR a with
      | none => rfl
      | some d =>
        apply Dist.expect_maxList_nil
        intro y hy
        exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
          have := (State.stepR_spec hd).2 y hy x hx
          omega
    rw [this]
  | succ n ih =>
    intro s hs
    rw [winProb_succ, winProb_succ (n := n)]
    congr 2
    apply List.map_congr_left
    intro a _
    apply State.actionValue_congr
    intro d hd y hy x hx
    exact ih x (by have := (State.stepR_spec hd).2 y hy x hx; omega)

/-- **搜索深度够了就是精确的**：只要深度不小于预算，`winProb` 都等于 `lethalProb`。
所以 `lethalProb` 是这回合（任意长的打法中）最优的斩杀概率。 -/
theorem winProb_stable {s : State} {n : Nat} (h : s.budget ≤ n) : winProb n s = s.lethalProb := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, winProb_succ_eq _ s (Nat.le_add_right _ _), ih (Nat.le_add_right _ _)]

/-- 选项列表上取最好的选项，仍然在 0 和 1 之间 -/
theorem maxList_map_bounds {l : List State} {v : State → Rat} (h : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    0 ≤ maxList (l.map v) ∧ maxList (l.map v) ≤ 1 :=
  maxList_bounds fun z hz => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
    exact h w

/-- `winProb` 确实是一个概率：在 0 和 1 之间 -/
theorem winProb_bounds : ∀ (n : Nat) (s : State), 0 ≤ winProb n s ∧ winProb n s ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [winProb_zero]
    split <;> decide
  | succ n ih =>
    intro s
    rw [winProb_succ]
    split
    · decide
    · apply maxList_bounds
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      unfold State.actionValue
      cases hd : s.stepR a with
      | none => exact ⟨Rat.le_refl, by show (0 : Rat) ≤ 1; decide⟩
      | some d =>
        have hp := (State.stepR_spec hd).1
        have hb := Dist.expect_bounds (f := fun l => maxList (l.map (winProb n))) hp.1
          (fun px _ => maxList_map_bounds (l := px.2) ih)
        rw [hp.2] at hb
        exact hb

theorem winProb_nonneg (n : Nat) (s : State) : 0 ≤ winProb n s := (winProb_bounds n s).1

theorem winProb_le_one (n : Nat) (s : State) : winProb n s ≤ 1 := (winProb_bounds n s).2

/-- 一个（确定性的）斩杀序列，在概率引擎里的价值是 1 -/
theorem winProb_of_isLethal :
    ∀ (as : List Action) (n : Nat) (s : State),
      s.isLethal as = true → as.length ≤ n → winProb n s = 1 := by
  intro as
  induction as with
  | nil =>
    intro n s h _
    rw [State.isLethal_nil] at h
    cases n <;> simp [winProb_zero, winProb_succ, h]
  | cons a as ih =>
    intro n s h hlen
    cases hs : s.step a with
    | none => rw [State.isLethal_cons_none hs] at h; contradiction
    | some s' =>
      rw [State.isLethal_cons hs] at h
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hlen; omega⟩
      rw [winProb_succ]
      split
      · rfl
      · rename_i hw
        apply Rat.le_antisymm
        · have h' := winProb_le_one (k + 1) s
          simpa only [winProb_succ, hw, Bool.false_eq_true, ↓reduceIte] using h'
        · have hmem : s.actionValue (winProb k) a ∈ s.candidates.map (s.actionValue (winProb k)) :=
            List.mem_map_of_mem (State.mem_candidates hs)
          have hval : s.actionValue (winProb k) a = 1 := by
            simp only [State.actionValue, State.stepR, hs, Dist.expect_pure, List.map_cons, List.map_nil]
            rw [maxList_singleton (winProb_nonneg k s')]
            exact ih k s' h (by simp at hlen; omega)
          rw [← hval]
          exact le_maxList hmem

/-- 形式良好、选择合法的出牌动作在候选列表里 -/
theorem State.mem_candidates_play {s : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (hw : s.wellFormed (.play i t ch sl) = true) (hch : ch ∈ s.choicesAt i) (hsl : sl ∈ s.slotsAt i ch) :
    Action.play i t ch sl ∈ s.candidates := by
  simp only [State.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hi, ht⟩ := hw
  simp only [State.candidates, List.mem_append]
  left; left; left
  exact List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨ch, hch,
      List.mem_flatMap.mpr ⟨t, Target.mem_optTargets t ht, List.mem_map.mpr ⟨sl, hsl, rfl⟩⟩⟩⟩

/-- 能执行的动作（包括随机法术和会发现的牌）都在候选列表里 -/
theorem State.mem_candidates_of_stepR {s : State} {a : Action} {d : Dist (List State)}
    (h : s.stepR a = some d) : a ∈ s.candidates := by
  unfold State.stepR at h
  cases hs : s.step a with
  | some s' => exact State.mem_candidates hs
  | none =>
    simp only [hs] at h
    cases hr : s.playRandom a with
    | some d' =>
      unfold State.playRandom at hr
      split at hr
      · rename_i i
        cases hc : s.me.hand[i]? with
        | none => simp [hc] at hr
        | some c =>
          have hi : i < s.me.hand.length := (List.getElem?_eq_some_iff.mp hc).1
          have hf : false ∈ s.choicesAt i := by
            unfold State.choicesAt
            split
            · split <;> simp
            · simp
          have hn : (none : Option Nat) ∈ s.slotsAt i false := by
            unfold State.slotsAt
            split
            · split <;> simp
            · simp
          simp only [State.candidates, List.mem_append]
          left; left; left
          exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
            List.mem_flatMap.mpr ⟨false, hf, List.mem_flatMap.mpr ⟨none, List.mem_cons_self ..,
              List.mem_map.mpr ⟨none, hn, rfl⟩⟩⟩⟩
      · contradiction
    | none =>
      simp only [hr] at h
      obtain ⟨i, t, ch, sl, c, dsc, rfl, hc, -, h⟩ := State.playDiscover_some h
      unfold State.discoverPlay at h
      by_cases g1 : (s.gameOver || !s.wellFormed (Action.play i t ch sl) || !s.canPlayAs c t ch ||
          !s.slotOk (s.kindOf c ch) sl) = true
      · rw [ite_eq_left g1] at h; contradiction
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at g1
        obtain ⟨⟨⟨-, hw⟩, hp⟩, hsl⟩ := g1
        apply State.mem_candidates_play hw _ (State.mem_slotsAt hc hsl)
        unfold State.choicesAt
        rw [hc]
        simp only [State.canPlayAs, Bool.and_eq_true] at hp
        have h2 := hp.1.2
        cases ch <;> cases hk : c.kind.isChoose <;> simp_all

/-- 任何一个第一步，都不会比最优打法更好 -/
theorem State.lethalProbAfter_le (s : State) (a : Action) : s.lethalProbAfter a ≤ s.lethalProb := by
  unfold State.lethalProbAfter
  cases hd : s.stepR a with
  | none => exact winProb_nonneg _ _
  | some d =>
    obtain ⟨hp, hb⟩ := State.stepR_spec hd
    show d.expect _ ≤ _
    cases hk : s.budget with
    | zero =>
      rw [Dist.expect_maxList_nil (fun y hy => List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        have := hb y hy x hx; omega)]
      exact winProb_nonneg _ _
    | succ k =>
      have hval : d.expect (fun l => maxList (l.map State.lethalProb)) = s.actionValue (winProb k) a := by
        simp only [State.actionValue, hd]
        apply Dist.expect_congr
        intro y hy
        rw [List.map_congr_left (fun x hx => (winProb_stable (n := k) (by have := hb y hy x hx; omega)).symm)]
      rw [hval]
      unfold State.lethalProb
      rw [hk, winProb_succ]
      split
      · rw [← hval]
        have := Dist.expect_bounds (f := fun l => maxList (l.map State.lethalProb)) hp.1
          (fun y _ => maxList_map_bounds (l := y.2) (fun x => winProb_bounds _ x))
        rw [hp.2] at this
        exact this.2
      · exact le_maxList (List.mem_map_of_mem (State.mem_candidates_of_stepR hd))

/-- **概率引擎是确定性引擎的推广**：确定性引擎找得到斩杀，斩杀概率就是 1 -/
theorem State.lethalProb_of_hasLethal {s : State} (h : s.hasLethal = true) :
    s.lethalProb = 1 := by
  obtain ⟨as, has⟩ := (State.hasLethal_iff s).mp h
  exact winProb_of_isLethal as s.budget s has (State.isLethal_length_le has)

end Hearthstone

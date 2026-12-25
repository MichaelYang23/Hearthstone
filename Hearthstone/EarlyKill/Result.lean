import Hearthstone.EarlyKill.Cert.deathKnight
import Hearthstone.EarlyKill.Cert.demonHunter
import Hearthstone.EarlyKill.Cert.hunter
import Hearthstone.EarlyKill.Cert.mage
import Hearthstone.EarlyKill.Cert.paladin
import Hearthstone.EarlyKill.Cert.shaman
import Hearthstone.EarlyKill.Cert.warlock
import Hearthstone.EarlyKill.Cert.warrior
import Hearthstone.Sim

/-!
# 最早第 3 回合才能打死人（第 20 条的结论）

`no_kill_before_turn3`：八个职业（死亡骑士、恶魔猎手、猎人、法师、圣骑士、萨满、术士、战士），**不管用哪副合法的牌组**，
不管抽到什么牌、怎么打、随机结果如何，先手还是后手，什么也不做的对手在我的前两个回合都不会死。

`kill_on_turn3`：第 3 回合真的能打死，先手、后手都有具体的牌组和打法（只用中立牌，所以十一个职业都行）。

合起来：对这八个职业，「最早第几回合能打死不还手的对手」的答案**恰好是 3**。
德鲁伊、牧师、潜行者没有证出来：我们的估计太粗，不能说明它们第 2 回合能打死人。
-/

namespace Hearthstone.EarlyKill

open RealCards

/-- 证出来了的职业 -/
def proved : List HeroClass := [.deathKnight, .demonHunter, .hunter, .mage, .paladin, .shaman, .warlock, .warrior]

theorem has_cert {c : HeroClass} (h : c ∈ proved) : ∃ L, Cert (kit c) L := by
  cases c with
  | deathKnight => exact ⟨_, Cert.deathKnight.cert⟩
  | demonHunter => exact ⟨_, Cert.demonHunter.cert⟩
  | hunter => exact ⟨_, Cert.hunter.cert⟩
  | mage => exact ⟨_, Cert.mage.cert⟩
  | paladin => exact ⟨_, Cert.paladin.cert⟩
  | shaman => exact ⟨_, Cert.shaman.cert⟩
  | warlock => exact ⟨_, Cert.warlock.cert⟩
  | warrior => exact ⟨_, Cert.warrior.cert⟩
  | druid => exact absurd h (by decide)
  | priest => exact absurd h (by decide)
  | rogue => exact absurd h (by decide)

/-- **前两个回合打不死人**。`D` 是任意一副合法的牌组，`s` 是任意一个开局（先手或后手，任意的手牌和牌库顺序）。
第一个回合走到哪里（`s₁`），第二个回合走到哪里（`s₂`），对手都活着，算上「回合结束时」的效果。 -/
theorem no_kill_before_turn3 {c : HeroClass} (hc : c ∈ proved) {D : List Card} {s : State} (h : Opening c D s) :
    (∀ s₁, Moves s s₁ → 0 < s₁.finishTurn.opp.hero.hp) ∧
    (∀ s₁, Moves s s₁ → s₁.finishTurn.gameOver = false → ∀ s₂, Moves (pass s₁) s₂ → 0 < s₂.finishTurn.opp.hero.hp) := by
  obtain ⟨L, hL⟩ := has_cert hc
  exact no_early_kill hL h

/-! ## 开局的条件和模拟器的开局一样 -/

/-- 幸运币就是模拟器里的那一张 -/
theorem coin_eq : coin = Sim.coin := rfl

/-- 对手一开始的样子：30 点生命值，场上没有随从，没有奥秘，牌库里有牌 -/
structure FreshFoe (o : Player) : Prop where
  hero : o.hero = {}
  board : o.board = []
  secrets : o.secrets = [] ∧ o.dormant = []
  deck : o.deck ≠ []

/-- 先手：起手 3 张（怎么换牌都行），第一个回合开始时抽一张（`Sim.setup`） -/
theorem opening_first {c : HeroClass} {D hand deck : List Card} {o : Player} (hl : Legal c D) (h : (hand ++ deck).Perm D)
    (h3 : hand.length = 3) (h2 : 2 ≤ deck.length) (ho : FreshFoe o) :
    Opening c D { me := ({ hand, deck, heroPower := c.power } : Player).startTurn, opp := o } := by
  match deck, h2 with
  | x :: y :: deck, _ =>
    have e : ({ hand, deck := x :: y :: deck, heroPower := c.power } : Player).startTurn =
        { hand := hand ++ [x], deck := y :: deck, heroPower := c.power, mana := 1, maxMana := 1 } := by
      have l : (hand).length < maxHand := by show _ < 10; simp [h3]
      unfold Player.startTurn Player.drawOne
      simp only [ite_eq_left l]
      rfl
    rw [e]
    exact ⟨hl, .inl ⟨by show (hand ++ [x]).length ≤ 4; simp [h3], by
        show (hand ++ [x] ++ y :: deck).Perm D; rw [List.append_assoc]; exact h⟩,
      List.cons_ne_nil _ _, rfl, fun _ hx => (by cases hx), ho.hero, ho.board, ho.secrets, ho.deck⟩

/-- 后手：起手 4 张和幸运币，自己的第一个回合开始时抽一张。对手的第一个回合什么也没做 -/
theorem opening_second {c : HeroClass} {D hand deck : List Card} {o : Player} (hl : Legal c D) (h : (hand ++ deck).Perm D)
    (h4 : hand.length = 4) (h2 : 2 ≤ deck.length) (ho : FreshFoe o) :
    Opening c D { me := ({ hand := hand ++ [Sim.coin], deck, heroPower := c.power } : Player).startTurn, opp := o } := by
  match deck, h2 with
  | x :: y :: deck, _ =>
    have e : ({ hand := hand ++ [Sim.coin], deck := x :: y :: deck, heroPower := c.power } : Player).startTurn =
        { hand := hand ++ [Sim.coin] ++ [x], deck := y :: deck, heroPower := c.power, mana := 1, maxMana := 1 } := by
      have l : (hand ++ [Sim.coin]).length < maxHand := by show _ < 10; simp [h4]
      unfold Player.startTurn Player.drawOne
      simp only [ite_eq_left l]
      rfl
    rw [e]
    refine ⟨hl, .inr ⟨by show (hand ++ [Sim.coin] ++ [x]).length ≤ 6; simp [h4], ?_, by
        show coin ∈ hand ++ [Sim.coin] ++ [x]; rw [coin_eq]; simp⟩,
      List.cons_ne_nil _ _, rfl, fun _ hx => (by cases hx), ho.hero, ho.board, ho.secrets, ho.deck⟩
    show (hand ++ [Sim.coin] ++ [x] ++ y :: deck).Perm (coin :: D)
    rw [← coin_eq, List.append_assoc, List.append_assoc]
    exact List.perm_middle.trans (h.cons coin)

/-! ## 第 3 回合真的能打死 -/

/-- 依次做几个动作 -/
def run : List Action → State → Option State
  | [], s => some s
  | a :: as, s => (s.step a).bind (run as)

theorem Moves.trans {s₁ s₂ s₃ : State} (h : Moves s₁ s₂) (h' : Moves s₂ s₃) : Moves s₁ s₃ := by
  induction h' with
  | refl => exact h
  | step _ m ih => exact .step ih m

theorem moves_of_run {as : List Action} {s s' : State} (h : run as s = some s') : Moves s s' := by
  induction as generalizing s with
  | nil => obtain rfl := Option.some.inj h; exact .refl _
  | cons a as ih =>
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have m : Move s t := by
      refine ⟨a, .pure [t], ?_, (1, [t]), ?_, List.mem_singleton.mpr rfl⟩
      · unfold State.stepR; rw [ht]
      · exact List.mem_singleton.mpr rfl
    exact (Moves.step (.refl s) m).trans (ih h)

/-- 凑满 30 张的牌，用不到 -/
def filler : List Card := [bloodfenRaptor, chillwindYeti, boulderfistOgre, bloatray, argentSquire, amaniWarBear, archmage, cactusRager,
  burlyShovelfist, bogCreeper, bullDozer]

/-- 鱼人牌组：30 张，全是中立牌，每种两张 -/
def murlocs : List Card := [murlocTinyfin, grimscaleOracle, murlocTinyfin, grimscaleOracle, murlocRaider, murlocWarleader,
  murlocRaider, murlocWarleader] ++ filler ++ filler

theorem murlocs_legal (c : HeroClass) : Legal c murlocs ∧ murlocs.length = 30 := by
  refine ⟨⟨fun x hx => ?_, fun n => ?_⟩, by decide +kernel⟩
  · have : murlocs.all (fun x => HeroClass.neutral.any fun y => decide (x = y)) = true := by decide +kernel
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp this x hx)
    rw [of_decide_eq_true e]; exact List.mem_append.mpr (.inr hy)
  · by_cases h : ∃ x ∈ murlocs, x.name = n
    · obtain ⟨x, hx, rfl⟩ := h
      have : murlocs.all (fun x => Nat.ble (cnt murlocs x.name) 2) = true := by decide +kernel
      exact Nat.le_of_ble_eq_true (List.all_eq_true.mp this x hx)
    · have : cnt murlocs n = 0 := List.countP_eq_zero.mpr fun x hx => by simpa using fun e => h ⟨x, hx, e⟩
      omega

/-- 开局：手里是 `hand`，牌库是 `deck`；对手的牌库里有 26 张牌 -/
def openWith (c : HeroClass) (hand deck : List Card) : State :=
  { me := { hand, deck, heroPower := c.power, pool := c.pool, mana := 1, maxMana := 1 }
    opp := { deck := List.replicate 26 bloodfenRaptor } }

/-- 按 `A`、`B`、`C` 打三个回合，对手的生命值变成 0 -/
def kills (A B C : List Action) (s : State) : Bool :=
  match run A s with
  | none => false
  | some s₁ => match run B (pass s₁) with
    | none => false
    | some s₂ => match run C (pass s₂) with
      | none => false
      | some s₃ => s₃.opp.hero.hp == 0

/-- 对手在第 3 个回合死了 -/
def DeadOnTurn3 (s : State) : Prop :=
  ∃ s₁ s₂ s₃, Moves s s₁ ∧ Moves (pass s₁) s₂ ∧ Moves (pass s₂) s₃ ∧ s₃.opp.hero.hp = 0

theorem dead_of_kills {A B C : List Action} {s : State} (h : kills A B C s = true) : DeadOnTurn3 s := by
  unfold kills at h
  split at h
  · cases h
  · rename_i s₁ h₁
    split at h
    · cases h
    · rename_i s₂ h₂
      split at h
      · cases h
      · rename_i s₃ h₃
        exact ⟨s₁, s₂, s₃, moves_of_run h₁, moves_of_run h₂, moves_of_run h₃, by simpa using h⟩

/-- 打出第 `i` 张手牌 -/
def p (i : Nat) : Action := .play i none
/-- 第 `i` 个随从攻击敌方英雄 -/
def atk (i : Nat) : Action := .attack i (.hero .enemy)

/-- **第 3 回合能打死人**：每个职业，先手（手里 4 张牌）和后手（5 张牌和幸运币）都有一副 30 张的合法牌组和一种打法 -/
theorem kill_on_turn3 (c : HeroClass) :
    ∃ D : List Card, D.length = 30 ∧
      (∃ s, Opening c D s ∧ s.me.hand.length = 4 ∧ DeadOnTurn3 s) ∧
      (∃ s, Opening c D s ∧ coin ∈ s.me.hand ∧ s.me.hand.length = 6 ∧ DeadOnTurn3 s) := by
  obtain ⟨hl, h30⟩ := murlocs_legal c
  refine ⟨murlocs, h30, ⟨openWith c (murlocs.take 4) (murlocs.drop 4), ?_, rfl, ?_⟩,
    ⟨openWith c (coin :: murlocs.take 5) (murlocs.drop 5), ?_, List.mem_cons_self, rfl, ?_⟩⟩
  · exact ⟨hl, .inl ⟨Nat.le_refl 4, by show (murlocs.take 4 ++ murlocs.drop 4).Perm murlocs; rw [List.take_append_drop]⟩,
      by show murlocs.drop 4 ≠ []; exact List.cons_ne_nil _ _, rfl, fun x hx => hx, rfl, rfl, ⟨rfl, rfl⟩, List.cons_ne_nil _ _⟩
  · apply dead_of_kills (A := [p 0, p 0, p 0]) (B := [p 0, p 0, atk 0, atk 1, atk 2]) (C := [p 0, atk 0, atk 1, atk 2, atk 3, atk 4])
    cases c <;> decide +kernel
  · exact ⟨hl, .inr ⟨Nat.le_refl 6, by
        show (coin :: (murlocs.take 5 ++ murlocs.drop 5)).Perm (coin :: murlocs); rw [List.take_append_drop], List.mem_cons_self⟩,
      by show murlocs.drop 5 ≠ []; exact List.cons_ne_nil _ _, rfl, fun x hx => hx, rfl, rfl, ⟨rfl, rfl⟩, List.cons_ne_nil _ _⟩
  · -- 手里：幸运币、鱼人宝宝、暗鳞先知、鱼人宝宝、暗鳞先知、鱼人袭击者
    apply dead_of_kills (A := [p 0, p 0, p 0, p 0, p 0]) (B := [p 0, atk 0, atk 1, atk 2, atk 3])
      (C := [p 0, atk 0, atk 1, atk 2, atk 3, atk 4])
    cases c <;> decide +kernel

end Hearthstone.EarlyKill

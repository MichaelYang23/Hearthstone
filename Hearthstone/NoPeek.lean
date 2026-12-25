import Hearthstone.Blind
import Hearthstone.Sim

/-!
# 证明 AI 没有偷看（第 19 条）

`xm-` 的 AI（`Sim.lean` 的 `maskTurn`）先把看不到的牌盖住（`maskState`）再想。这里证明它的每一个决定只取决于看得到的东西：

* **看到的一样**（`SameInfo`）：两个局面，看得到的部分（`observe`）一样，记着的对手的奥秘一样，对手的幸运币一样，
  自己牌库里剩下的是同样几张牌（顺序可以不同），对手看不到的牌（手牌、牌库、奥秘合在一起）总共是同样几张
  （谁在手里、谁在牌库、谁是奥秘可以完全不同）。后两样是对着牌表数一数就知道的。
* `maskState_same`：看到的一样，盖住以后就是同一个局面，所以不管用什么办法想（`think` 是任意的函数），想出来的计划都一样。
* `step_same`：看到的一样的两个局面做同一个动作，只要这一步看到的事（`Glimpse`：结果里看得到的部分、自己抽到的牌、
  对手烧掉的牌、触发了的奥秘）也一样，做完以后看到的还是一样；包括更新以后的奥秘记录（第 15 条的 `noteStep`，
  它用真实的局面重做这一步，这里证明了它没有用到看不到的手牌和牌库）。
* **`maskTurn_no_peek`**：两局看到的一样、对局后面的随机数任意不同，从头打一回合：
  只要到第 `i` 个动作为止看到的事都一样，第 `i` 个动作（或者在这里结束回合）就一样。

证明的根据是 `Blind.lean`：规则引擎对所有能写出来的牌都不看手牌和牌库的内容。
-/

namespace Hearthstone

open Sim
open Hidden (withSecrets setBelief noteStep beliefAfter hideSecrets firedNames)

/-! ## 一步只看得到的部分 -/

/-- 从 `s` 到 `t`，看不到的部分变成什么样：我方手牌先变成 `h`，再抽 `k` 张，多放了奥秘 `e`；对手抽了 `l` 张，奥秘只会变少 -/
structure Became (h : List Card) (s t : State) (k l : Nat) (e : List Secret) : Prop where
  hk : k ≤ s.me.deck.length
  hl : l ≤ s.opp.deck.length
  me : t.me.hid = (Hid.mk h s.me.deck (s.me.dormant ++ e) s.me.secretBelief).pull k
  opp : t.opp.hid = s.opp.hid.pull l
  so : t.opp.secrets.Sublist s.opp.secrets

/-- `T` 在 `s` 上只看得到的部分：换掉自己的牌库、对手的手牌和牌库（张数一样），合不合法不变，结果只差看不到的部分 -/
def Alike (T : State → Option State) (hand : List Card → List Card) (s : State) : Prop :=
  (T s = none ∧ ∀ dk b y, dk.length = s.me.deck.length → y.Like s.opp.hid → T (s.redo dk b y) = none) ∨
  ∃ t k l e, T s = some t ∧ Became (hand s.me.hand) s t k l e ∧
    ∀ dk b y, dk.length = s.me.deck.length → y.Like s.opp.hid → T (s.redo dk b y) =
      some (t.put ((Hid.mk (hand s.me.hand) dk (s.me.dormant ++ e) b).pull k) (y.pull l))

/-- `T` 不看看不到的东西：在每个局面上都只看得到的部分，合不合法也不看对手的奥秘是哪几个 -/
structure Fair (T : State → Option State) (hand : List Card → List Card) : Prop where
  alike : ∀ s, Alike T hand s
  sec : ∀ s w, (T (withSecrets s w)).isSome = (T s).isSome

/-! ### 合不合法不看对手的奥秘是哪几个 -/

theorem Cond.holds_sec (c : Cond) (s : State) (w : List Secret) (t : Target) :
    c.holds (withSecrets s w) t = c.holds s t := by
  rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Scope.accepts_sec (s : State) (w : List Secret) (t : Target) :
    ∀ sc : Scope, sc.accepts (withSecrets s w) t = sc.accepts s t
  | .such b c => by simp only [Scope.accepts, Scope.accepts_sec s w t b, Cond.holds_sec]
  | .character => rfl
  | .enemyCharacter => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  | .minion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> rfl
  | .friendlyMinion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  | .enemyMinion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Effect.accepts_sec (s : State) (w : List Secret) (t : Target) :
    ∀ e : Effect, e.accepts (withSecrets s w) t = e.accepts s t
  | .target sc _ => Scope.accepts_sec s w t sc
  | .both e₁ e₂ => by simp only [Effect.accepts, Effect.accepts_sec s w t e₁, Effect.accepts_sec s w t e₂]
  | .all _ _ | .draw _ | .gainArmor _ | .summon _ _ _ | .gainMana _ => rfl

theorem Target.selectable_sec (t : Target) (s : State) (w : List Secret) (b : Bool) :
    t.selectable (withSecrets s w) b = t.selectable s b := by
  rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Effect.validTargets_sec (e : Effect) (b : Bool) (s : State) (w : List Secret) :
    e.validTargets b (withSecrets s w) = e.validTargets b s := by
  unfold Effect.validTargets
  simp only [Effect.accepts_sec, Target.selectable_sec]
  rfl

theorem Effect.targetOk_sec (e : Effect) (b : Bool) (s : State) (w : List Secret) (t : Option Target) :
    e.targetOk b (withSecrets s w) t = e.targetOk b s t := by
  cases t <;> simp only [Effect.targetOk, Effect.validTargets_sec]

theorem Effect.battlecryOk_sec (b : Option Effect) (s : State) (w : List Secret) (t : Option Target) :
    Effect.battlecryOk b (withSecrets s w) t = Effect.battlecryOk b s t := by
  cases b
  · rfl
  · exact Effect.targetOk_sec _ _ _ _ _

theorem State.canPlayAs_sec (s : State) (w : List Secret) (c : Card) (t : Option Target) (ch : Bool) :
    (withSecrets s w).canPlayAs c t ch = s.canPlayAs c t ch := by
  have h1 : (withSecrets s w).kindOf c ch = s.kindOf c ch := rfl
  have h2 : (withSecrets s w).me = s.me := rfl
  unfold State.canPlayAs
  rw [h1, h2]
  congr 1
  cases s.kindOf c ch with
  | spell e => exact Effect.targetOk_sec _ _ _ _ _
  | minion spec => simp only [Effect.battlecryOk_sec]
  | weapon spec => simp only [Effect.battlecryOk_sec]
  | _ => rfl

theorem State.wellFormed_sec (s : State) (w : List Secret) (a : Action) :
    (withSecrets s w).wellFormed a = s.wellFormed a := by
  have hv : ∀ t : Target, t.valid (withSecrets s w) = t.valid s := fun t => by
    rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  cases a <;> simp only [State.wellFormed, hv] <;> rfl

theorem isSome_ite {α : Type} (b : Bool) (x : α) : (if b = true then some x else none).isSome = b := by
  cases b <;> rfl

theorem State.stepCore_sec (s : State) (w : List Secret) (a : Action) :
    ((withSecrets s w).stepCore a).isSome = (s.stepCore a).isSome := by
  have hm : (withSecrets s w).me = s.me := rfl
  cases a with
  | play i t ch sl =>
    simp only [State.stepCore, State.play, hm]
    cases s.me.hand[i]? with
    | none => rfl
    | some c =>
      have h1 : (withSecrets s w).canPlay c t ch = s.canPlay c t ch := by
        unfold State.canPlay; rw [State.canPlayAs_sec]
      have h2 : (withSecrets s w).slotOk ((withSecrets s w).kindOf c ch) sl = s.slotOk (s.kindOf c ch) sl := rfl
      simp only [h1, h2, isSome_ite]
  | attack i d =>
    simp only [State.stepCore, State.attack, hm]
    cases s.me.board[i]? with
    | none => rfl
    | some m =>
      simp only [isSome_ite]
      rcases d with ⟨side⟩ | ⟨side, j⟩ <;> cases side <;> rfl
  | heroAttack d =>
    simp only [State.stepCore, State.heroAttack, isSome_ite]
    rcases d with ⟨side⟩ | ⟨side, j⟩ <;> cases side <;> rfl
  | heroPower t =>
    simp only [State.stepCore, State.heroPower, hm]
    cases s.me.heroPower with
    | none => rfl
    | some hp =>
      simp only [isSome_ite]
      unfold State.heroPowerOk
      cases hp.effect with
      | none => rfl
      | some e => simp only [Effect.targetOk_sec]; rfl

theorem State.step_sec (s : State) (w : List Secret) (a : Action) :
    ((withSecrets s w).step a).isSome = (s.step a).isSome := by
  unfold State.step
  rw [State.wellFormed_sec, show (withSecrets s w).gameOver = s.gameOver from rfl]
  split
  · rfl
  · simp only [Option.isSome_map, State.stepCore_sec]

/-- **做一个动作不看看不到的东西** -/
theorem State.step_fair (a : Action) : Fair (fun s => s.step a) a.handAfter where
  alike s := by
    rcases s.step_alike a with h | ⟨t, k, l, e, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨t, k, l, e, h1, ⟨h2.hk, h2.hl, h2.me, h2.opp, h2.so⟩, h3⟩
  sec s w := State.step_sec s w a

/-- 回合结束时的触发器不看看不到的东西 -/
theorem State.finishTurn_fair : Fair (fun s => some s.finishTurn) id where
  alike s := by
    obtain ⟨k, l, h⟩ := State.finishTurn_blind s
    have h1 : s.finishTurn.me.hid = (Hid.mk s.me.hand s.me.deck (s.me.dormant ++ []) s.me.secretBelief).pull k := by
      rw [List.append_nil]; exact h.me_hid
    refine .inr ⟨s.finishTurn, k, l, [], rfl, ⟨h.hk, h.hl, h1, h.opp_hid, h.so⟩, fun dk b y hd hy => ?_⟩
    have h2 := h.eq ⟨s.me.hand, dk, s.me.dormant, b⟩ y ⟨rfl, hd⟩ hy
    rw [List.append_nil]
    exact congrArg some h2
  sec _ _ := by simp only [Option.isSome_some]

/-! ### 随机法术 -/

/-- 打出一枚飞弹以后继续：目标是 `o` -/
def missileFrom (f : State → State) (o : Option Target) (s : State) : State :=
  match o with
  | some t => f (s.dealDamage t 1)
  | none => s

theorem missileFrom_blind {f : State → State} (hf : Blind f) (o : Option Target) : Blind (missileFrom f o) := by
  cases o with
  | none => exact .id
  | some t => exact (State.dealDamage_blind t 1).comp hf

theorem missilesWith_succ (below : Rng → Nat → Nat × Rng) (targets : State → List Target) (k : Nat) (g : Rng) (s : State) :
    (missilesWith below targets (k + 1) g s).1 =
      missileFrom (fun x => (missilesWith below targets k (below g (targets s).length).2 x).1)
        (targets s)[(below g (targets s).length).1]? s := by
  simp only [missilesWith]
  cases (targets s)[(below g (targets s).length).1]? <;> rfl

theorem missilesWith_blind (below : Rng → Nat → Nat × Rng) (targets : State → List Target)
    (ht : ∀ s x y, targets (s.put x y) = targets s) (k : Nat) :
    ∀ g : Rng, Blind fun s => (missilesWith below targets k g s).1 := by
  induction k with
  | zero => intro g; exact .id
  | succ k ih =>
    intro g
    have h := Blind.dep targets ht
      (F := fun ts s => missileFrom (fun x => (missilesWith below targets k (below g ts.length).2 x).1)
        ts[(below g ts.length).1]? s) fun ts => missileFrom_blind (ih _) _
    simpa only [missilesWith_succ] using h

theorem State.randomEnemyTargets_put (s : State) (x y : Hid) : (s.put x y).randomEnemyTargets = s.randomEnemyTargets := rfl

theorem sampleEffect_blind (g : Rng) (e : RandomEffect) : Blind fun s => (sampleEffect g e s).1 := by
  cases e with
  | missiles k => exact missilesWith_blind Rng.below State.randomEnemyTargets State.randomEnemyTargets_put k g

/-- 法术被反制了（`f`，从用掉那个奥秘以后的局面开始）或者没有（`g`） -/
def onCounter (f g : State → State) (s : State) : State :=
  match s.counterspell with
  | some t => f t
  | none => g s

theorem Blind.counter {f g : State → State} (hf : Blind f) (hg : Blind g) :
    Blind (onCounter f g) := by
  intro s
  unfold onCounter
  cases hc : s.counterspell with
  | none =>
    obtain ⟨k, l, h⟩ := hg s
    refine ⟨k, l, h.hk, h.hl, fun x y hx hy => ?_, ?_, ?_⟩
    · simp only [State.counterspell_put, hc, Option.map_none]; exact h.eq x y hx hy
    · simp only [hc]; exact h.sm
    · simp only [hc]; exact h.so
  | some t =>
    obtain ⟨k, l, h⟩ := hf t
    have ht : t.me.hid = s.me.hid ∧ t.opp.hid = s.opp.hid := by
      unfold State.counterspell at hc
      split at hc
      · cases hc; exact ⟨rfl, rfl⟩
      · exact absurd hc (by simp)
    have h1 := h.hk; have h2 := h.hl
    rw [show t.me.deck = s.me.deck from congrArg Hid.deck ht.1] at h1
    rw [show t.opp.deck = s.opp.deck from congrArg Hid.deck ht.2] at h2
    refine ⟨k, l, h1, h2, fun x y hx hy => ?_, ?_, ?_⟩
    · simp only [State.counterspell_put, hc, Option.map_some]
      exact h.eq x y (ht.1 ▸ hx) (ht.2 ▸ hy)
    · simp only [hc]; exact (State.counterspell_secrets hc).1 ▸ h.sm
    · simp only [hc]; exact h.so.trans (State.counterspell_secrets hc).2.2

/-- 打出随机法术的整个结算（从已经付了费用、牌离开手牌的局面开始） -/
def randomOut (g : Rng) (r : RandomEffect) (ov : Nat) : State → State :=
  onCounter (fun t => t.afterPlay.settle)
    fun u => ((sampleEffect g r (u.owe ov).beforeSpell).1).afterSpell.afterPlay.settle

theorem randomOut_blind (g : Rng) (r : RandomEffect) (ov : Nat) : Blind (randomOut g r ov) := by
  have h0 : Blind fun t : State => t.afterPlay.settle := (State.afterPlay_blind.comp State.settle_blind :)
  have h1 : Blind fun u : State => (u.owe ov).beforeSpell := ((State.owe_blind ov).comp State.beforeSpell_blind :)
  have h2 : Blind fun u : State => (sampleEffect g r (u.owe ov).beforeSpell).1 := (h1.comp (sampleEffect_blind g r) :)
  have h3 : Blind fun u : State => ((sampleEffect g r (u.owe ov).beforeSpell).1).afterSpell := (h2.comp State.afterSpell_blind :)
  have h4 : Blind fun u : State => ((sampleEffect g r (u.owe ov).beforeSpell).1).afterSpell.afterPlay.settle := (h3.comp h0 :)
  exact Blind.counter h0 h4

theorem seededPlay_eq (r : UInt64) (i : Nat) (s : State) :
    seededPlay r (.play i none false none) s = (s.me.hand[i]?).bind fun c =>
      match c.kind with
      | .randomSpell e => if s.gameOver || !decide (s.me.costOf c ≤ s.me.avail) then none
          else some (randomOut ⟨r⟩ (e.boost s.me.spellDamage) c.overload (s.spend i c))
      | _ => none := by
  simp only [seededPlay, samplePlayRandom]
  cases s.me.hand[i]? with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases c.kind <;> try rfl
    rename_i e
    simp only
    split
    · rfl
    · cases hc : (s.spend i c).counterspell with
      | some t => simp only [randomOut, onCounter, hc, Option.map_some]
      | none =>
        simp only [randomOut, onCounter, hc]
        cases hE : sampleEffect ⟨r⟩ (e.boost s.me.spellDamage) ((s.spend i c).owe c.overload).beforeSpell with
        | mk x g' => simp only [Option.map_some]

theorem seededPlay_none (r : UInt64) (a : Action) (h : ∀ i, a ≠ .play i none false none) (s : State) :
    seededPlay r a s = none := by
  unfold seededPlay samplePlayRandom
  split
  · exact absurd rfl (h _)
  · rfl

/-- 手牌的第 `i` 张是不是能打出的随机法术 -/
def seedOk (s : State) (i : Nat) : Bool :=
  match s.me.hand[i]? with
  | some c => match c.kind with
    | .randomSpell _ => !(s.gameOver || !decide (s.me.costOf c ≤ s.me.avail))
    | _ => false
  | none => false

theorem seededPlay_isSome (r : UInt64) (i : Nat) (s : State) :
    (seededPlay r (.play i none false none) s).isSome = seedOk s i := by
  rw [seededPlay_eq]
  unfold seedOk
  cases s.me.hand[i]? with
  | none => simp only [Option.bind_none, Option.isSome_none]
  | some c =>
    simp only [Option.bind_some]
    cases c.kind with
    | randomSpell e =>
      simp only
      cases (s.gameOver || !decide (s.me.costOf c ≤ s.me.avail)) <;> simp
    | _ => simp only [Option.isSome_none]

/-- **打出随机法术不看看不到的东西**（随机数 `r` 给定时） -/
theorem seededPlay_fair (r : UInt64) (a : Action) : Fair (seededPlay r a) a.handAfter := by
  by_cases ha : ∃ i, a = .play i none false none
  · obtain ⟨i, rfl⟩ := ha
    constructor
    · intro s
      have hs := seededPlay_eq r i s
      have hr : ∀ dk b y, seededPlay r (.play i none false none) (s.redo dk b y) = _ := fun dk b y =>
        seededPlay_eq r i (s.redo dk b y)
      have e1 : ∀ dk b y, (s.redo dk b y).me.hand = s.me.hand := fun _ _ _ => rfl
      have e2 : ∀ dk b y, (s.redo dk b y).gameOver = s.gameOver := fun _ _ _ => rfl
      have e3 : ∀ dk b y c, (s.redo dk b y).me.costOf c = s.me.costOf c := fun _ _ _ _ => rfl
      have e4 : ∀ dk b y, (s.redo dk b y).me.avail = s.me.avail := fun _ _ _ => rfl
      have e5 : ∀ dk b y, (s.redo dk b y).me.spellDamage = s.me.spellDamage := fun _ _ _ => rfl
      simp only [e1, e2, e3, e4, e5] at hr
      cases hc : s.me.hand[i]? with
      | none =>
        rw [hc] at hs
        exact .inl ⟨hs, fun dk b y _ _ => by rw [hr, hc]; rfl⟩
      | some c =>
        simp only [hc, Option.bind_some] at hs hr
        cases hk : c.kind with
        | randomSpell e =>
          simp only [hk] at hs hr
          by_cases hg : (s.gameOver || !decide (s.me.costOf c ≤ s.me.avail)) = true
          · rw [ite_eq_left hg] at hs
            exact .inl ⟨hs, fun dk b y _ _ => by rw [hr, ite_eq_left hg]⟩
          · rw [ite_eq_right hg] at hs
            obtain ⟨k, l, h⟩ := randomOut_blind ⟨r⟩ (e.boost s.me.spellDamage) c.overload (s.spend i c)
            have h1 : (randomOut ⟨r⟩ (e.boost s.me.spellDamage) c.overload (s.spend i c)).me.hid =
                (Hid.mk (s.me.hand.eraseIdx i) s.me.deck (s.me.dormant ++ []) s.me.secretBelief).pull k := by
              rw [List.append_nil]; exact h.me_hid
            refine .inr ⟨_, k, l, [], hs, ⟨h.hk, h.hl, h1, h.opp_hid, h.so⟩, fun dk b y hd hy => ?_⟩
            have h2 := h.eq ⟨s.me.hand.eraseIdx i, dk, s.me.dormant, b⟩ y ⟨rfl, hd⟩ hy
            rw [hr, ite_eq_right hg, List.append_nil]
            exact congrArg some h2
        | _ =>
          simp only [hk] at hs hr
          exact .inl ⟨hs, fun dk b y _ _ => hr dk b y⟩
    · intro s w
      rw [seededPlay_isSome, seededPlay_isSome]
      rfl
  · have hn := seededPlay_none r a fun i h => ha ⟨i, h⟩
    exact ⟨fun s => .inl ⟨hn s, fun _ _ _ _ _ => hn _⟩, fun s w => by rw [hn, hn]⟩

/-- 随机法术合不合法不看随机数 -/
theorem seededPlay_legal (r r' : UInt64) (a : Action) (s : State) :
    (seededPlay r a s).isSome = (seededPlay r' a s).isSome := by
  by_cases ha : ∃ i, a = .play i none false none
  · obtain ⟨i, rfl⟩ := ha
    rw [seededPlay_isSome, seededPlay_isSome]
  · have hn := fun r => seededPlay_none r a fun i h => ha ⟨i, h⟩
    rw [hn, hn]

/-! ## 看到的一样 -/

/-- 对手触发了（不在了）的奥秘 -/
def fired (s s' : State) : List Secret := s.opp.secrets.filter fun x => !s'.opp.secrets.contains x

/-- 从 `s` 到 `s'` 这一步看到的事 -/
structure Glimpse where
  /-- 结果里看得到的部分（`observe`） -/
  seen : State × Nat × Nat × Nat × Nat
  /-- 自己从牌库里抽到的牌（手牌满了烧掉的也看得到） -/
  drawn : List Card
  /-- 对手因为手牌满了烧掉的牌（会亮出来） -/
  burned : List Card
  /-- 触发了的对手的奥秘（会亮出来） -/
  fired : List Secret

def glimpse (s s' : State) : Glimpse where
  seen := observe s'
  drawn := s.me.deck.take (s.me.deck.length - s'.me.deck.length)
  burned := (s.opp.deck.take (s.opp.deck.length - s'.opp.deck.length)).drop (s'.opp.hand.length - s.opp.hand.length)
  fired := fired s s'

/-- 两个局面对我方来说看到的一样（对手的牌表是 `oppDeck`） -/
structure SameInfo (oppDeck : Deck) (s t : State) : Prop where
  /-- 看得到的部分一样 -/
  obs : observe s = observe t
  /-- 记着的对手的奥秘可能是哪几组一样（它是从以前看到的算出来的） -/
  belief : s.opp.secretBelief = t.opp.secretBelief
  /-- 对手手里的幸运币一样 -/
  coins : s.opp.hand.filter isCoin = t.opp.hand.filter isCoin
  /-- 自己的牌库里剩下的是同样几张牌，顺序可以不同 -/
  deck : s.me.deck.Perm t.me.deck
  /-- 对手看不到的牌（手牌、牌库、奥秘）总共是同样几张，在哪里可以不同 -/
  pool : (hiddenPool oppDeck s).Perm (hiddenPool oppDeck t)

/-- 对局里的局面都有的性质：对手的牌库里没有幸运币，生效中的奥秘没有两个一样的 -/
structure Proper (s : State) : Prop where
  noCoin : ∀ c ∈ s.opp.deck, isCoin c = false
  nodup : s.opp.secrets.Nodup

theorem SameInfo.symm {d : Deck} {s t : State} (h : SameInfo d s t) : SameInfo d t s :=
  ⟨h.obs.symm, h.belief.symm, h.coins.symm, h.deck.symm, h.pool.symm⟩

/-- 去掉所有看不到的部分 -/
def skin (s : State) : State :=
  { me := { s.me with hand := [], deck := [], dormant := [], secretBelief := none }
    opp := { s.opp with hand := [], deck := [], secrets := [], dormant := [], secretBelief := none } }

theorem observe_me {s t : State} (h : observe s = observe t) (dk : List Card) (b : Option (List (List Secret))) :
    { s.me with deck := dk, secretBelief := b } = { t.me with deck := dk, secretBelief := b } :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => { x.1.me with deck := dk, secretBelief := b }) h

theorem observe_opp {s t : State} (h : observe s = observe t) (hd dk : List Card) (sc dm : List Secret)
    (b : Option (List (List Secret))) :
    { s.opp with hand := hd, deck := dk, secrets := sc, dormant := dm, secretBelief := b } =
      { t.opp with hand := hd, deck := dk, secrets := sc, dormant := dm, secretBelief := b } :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat =>
    { x.1.opp with hand := hd, deck := dk, secrets := sc, dormant := dm, secretBelief := b }) h

theorem observe_deck {s t : State} (h : observe s = observe t) : s.me.deck.length = t.me.deck.length :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.2.1) h
theorem observe_oppHand {s t : State} (h : observe s = observe t) : s.opp.hand.length = t.opp.hand.length :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.2.2.1) h
theorem observe_oppDeck {s t : State} (h : observe s = observe t) : s.opp.deck.length = t.opp.deck.length :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.2.2.2.1) h
theorem observe_secrets {s t : State} (h : observe s = observe t) : s.opp.secrets.length = t.opp.secrets.length :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.2.2.2.2) h
theorem observe_hand {s t : State} (h : observe s = observe t) : s.me.hand = t.me.hand :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.1.me.hand) h
theorem observe_dormant {s t : State} (h : observe s = observe t) : s.me.dormant = t.me.dormant :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.1.me.dormant) h
theorem observe_over {s t : State} (h : observe s = observe t) : s.gameOver = t.gameOver :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => x.1.gameOver) h
theorem observe_skin {s t : State} (h : observe s = observe t) : skin s = skin t :=
  congrArg (fun x : State × Nat × Nat × Nat × Nat => skin x.1) h

theorem observe_like {s t : State} (h : observe s = observe t) : t.opp.hid.Like s.opp.hid :=
  ⟨(observe_oppHand h).symm, (observe_oppDeck h).symm⟩

/-- 看得到的部分一样的两个局面，换上同样的奥秘以后只差看不到的手牌和牌库 -/
theorem observe_redo {s t : State} (h : observe s = observe t) (w : List Secret) :
    withSecrets t w = (withSecrets s w).redo t.me.deck t.me.secretBelief t.opp.hid := by
  have h1 := observe_me h t.me.deck t.me.secretBelief
  have h2 := observe_opp h t.opp.hand t.opp.deck w t.opp.dormant t.opp.secretBelief
  show State.mk _ _ = State.mk _ _
  congr 1
  · exact h1.symm
  · exact h2.symm

/-! ### 盖住以后是同一个局面 -/

theorem canonCards_perm (ref : List Card) {l m : List Card} (h : l.Perm m) : canonCards ref l = canonCards ref m := by
  unfold canonCards
  simp only [h.count_eq, h.length_eq]

/-- 盖住以后的局面只由看得到的部分、记录、幸运币和排好的牌决定 -/
def maskOf (me opp : Player) (coins : List Card) (n m : Nat) (dk pool : List Card) : State :=
  let (secs, rest) := pickSecrets m pool
  { me := { me with deck := dk, secretBelief := none }
    opp := { opp with
      hand := coins ++ rest.take n
      deck := rest.drop n
      secrets := secs.map Card.toSecret ++ List.replicate (m - secs.length) blankCard.toSecret
      dormant := [] } }

theorem maskState_eq (myDeck oppDeck : Deck) (s : State) : maskState myDeck oppDeck s =
    maskOf { s.me with deck := [], secretBelief := none }
      { s.opp with hand := [], deck := [], secrets := [], dormant := [], secretBelief := s.opp.secretBelief }
      (s.opp.hand.filter isCoin) (s.opp.hand.length - (s.opp.hand.filter isCoin).length) s.opp.secrets.length
      (canonCards myDeck.cards s.me.deck) (canonCards oppDeck.cards (hiddenPool oppDeck s)) := rfl

/-- **看到的一样，盖住以后就是同一个局面** -/
theorem maskState_same (myDeck : Deck) {oppDeck : Deck} {s t : State} (h : SameInfo oppDeck s t) :
    maskState myDeck oppDeck s = maskState myDeck oppDeck t := by
  rw [maskState_eq, maskState_eq, observe_me h.obs [] none, observe_opp h.obs [] [] [] [] s.opp.secretBelief, h.belief,
    h.coins, observe_oppHand h.obs, observe_secrets h.obs, canonCards_perm _ h.deck, canonCards_perm _ h.pool]

/-! ### 奥秘记录的更新不看看不到的手牌和牌库 -/

theorem hideSecrets_eq (s : State) : hideSecrets s = (skin s).put s.me.hid s.opp.hid := rfl

/-- 两个只差看不到的部分的局面 `s`、`t` 上做同一步：假设的奥秘走出来是 `u`、`u'`，真实的走出来是 `s'`、`t'`。
真实的看起来一样时，`u` 和 `s'` 对得上（只差奥秘），`u'` 和 `t'` 就对得上 -/
theorem hide_transfer {h : List Card} {dm : List Secret} {Ds Dt : List Card} {bs bt : Option (List (List Secret))}
    {Os Ot : Hid} {u u' s' t' : State} {ku lu k l k' l' : Nat} {eu e e' : List Secret}
    (hD : Dt.length = Ds.length) (hO : Ot.Like Os)
    (hku : ku ≤ Ds.length) (hlu : lu ≤ Os.deck.length) (hk : k ≤ Ds.length) (hl : l ≤ Os.deck.length)
    (hk' : k' ≤ Dt.length) (hl' : l' ≤ Ot.deck.length)
    (u1 : u.me.hid = (Hid.mk h Ds (dm ++ eu) bs).pull ku) (u2 : u.opp.hid = Os.pull lu)
    (v1 : u'.me.hid = (Hid.mk h Dt (dm ++ eu) bt).pull ku) (v2 : u'.opp.hid = Ot.pull lu)
    (hs : skin u = skin u')
    (s1 : s'.me.hid = (Hid.mk h Ds (dm ++ e) bs).pull k) (s2 : s'.opp.hid = Os.pull l)
    (t1 : t'.me.hid = (Hid.mk h Dt (dm ++ e') bt).pull k') (t2 : t'.opp.hid = Ot.pull l')
    (ho : observe s' = observe t') (hh : hideSecrets u = hideSecrets s') : hideSecrets u' = hideSecrets t' := by
  have du : u.me.deck = Ds.drop ku := congrArg Hid.deck u1
  have ds : s'.me.deck = Ds.drop k := congrArg Hid.deck s1
  have dt : t'.me.deck = Dt.drop k' := congrArg Hid.deck t1
  have ou : u.opp.deck = Os.deck.drop lu := congrArg Hid.deck u2
  have os : s'.opp.deck = Os.deck.drop l := congrArg Hid.deck s2
  have ot : t'.opp.deck = Ot.deck.drop l' := congrArg Hid.deck t2
  have mu : u.me.dormant = dm ++ eu := congrArg Hid.dormant u1
  have ms : s'.me.dormant = dm ++ e := congrArg Hid.dormant s1
  have mt : t'.me.dormant = dm ++ e' := congrArg Hid.dormant t1
  have a1 : u.me.deck.length = s'.me.deck.length :=
    (congrArg (fun x : State => x.me.deck.length) hh : (hideSecrets u).me.deck.length = (hideSecrets s').me.deck.length)
  have a2 : u.opp.deck.length = s'.opp.deck.length :=
    (congrArg (fun x : State => x.opp.deck.length) hh : (hideSecrets u).opp.deck.length = (hideSecrets s').opp.deck.length)
  have a3 : u.me.dormant = s'.me.dormant :=
    (congrArg (fun x : State => x.me.dormant) hh : (hideSecrets u).me.dormant = (hideSecrets s').me.dormant)
  have b1 := observe_deck ho
  have b2 := observe_oppDeck ho
  have b3 := observe_dormant ho
  have hO2 := hO.2
  rw [du, ds, List.length_drop, List.length_drop] at a1
  rw [ou, os, List.length_drop, List.length_drop] at a2
  rw [mu, ms] at a3
  rw [ds, dt, List.length_drop, List.length_drop] at b1
  rw [os, ot, List.length_drop, List.length_drop] at b2
  rw [ms, mt] at b3
  have c1 : ku = k' := by omega
  have c2 : lu = l' := by omega
  have c3 : dm ++ eu = dm ++ e' := a3.trans b3
  have hs2 : skin u = skin s' := (congrArg skin hh : skin (hideSecrets u) = skin (hideSecrets s'))
  rw [hideSecrets_eq, hideSecrets_eq, v1, v2, t1, t2, c1, c2, c3, ← hs, hs2, observe_skin ho]

theorem filterMap_same {α β : Type} {f g : α → Option β} (l : List α) (h : ∀ a, f a = g a) : l.filterMap f = l.filterMap g := by
  rw [show f = g from funext h]

/-- **更新奥秘记录只用到看得到的东西**：两个局面看得到的部分一样，做同一步，看到的事也一样，
从同样的记录 `ws` 更新出来的记录就一样 -/
theorem beliefAfter_same {T : State → Option State} {hand : List Card → List Card} (hT : ∀ s, Alike T hand s)
    {s t s' t' : State} (ho : observe s = observe t) (hs : T s = some s') (ht : T t = some t')
    (ho' : observe s' = observe t') (hf : fired s s' = fired t t') (ws : List (List Secret)) :
    beliefAfter T s s' ws = beliefAfter T t t' ws := by
  unfold beliefAfter
  apply filterMap_same
  intro w
  have hD := (observe_deck ho).symm
  have hO := observe_like ho
  have e1 := observe_redo ho w
  -- 真实的两步
  obtain ⟨k, l, e, B⟩ : ∃ k l e, Became (hand s.me.hand) s s' k l e := by
    rcases hT s with ⟨h, _⟩ | ⟨x, k, l, e, h, B, _⟩
    · rw [h] at hs; cases hs
    · rw [h] at hs; cases hs; exact ⟨k, l, e, B⟩
  obtain ⟨k', l', e', B'⟩ : ∃ k l e, Became (hand s.me.hand) t t' k l e := by
    rcases hT t with ⟨h, _⟩ | ⟨x, k, l, e, h, B, _⟩
    · rw [h] at ht; cases ht
    · rw [h] at ht; cases ht; rw [observe_hand ho]; exact ⟨k, l, e, B⟩
  have B'me := B'.me
  rw [← observe_dormant ho] at B'me
  have hn : firedNames s.opp.secrets s'.opp.secrets = firedNames t.opp.secrets t'.opp.secrets :=
    congrArg (List.map Secret.name) hf
  -- 假设的奥秘 `w`
  rcases hT (withSecrets s w) with ⟨n1, n2⟩ | ⟨u, ku, lu, eu, hu, U, R⟩
  · rw [n1, e1, n2 _ _ _ hD hO]
  · have hu' := R t.me.deck t.me.secretBelief t.opp.hid hD hO
    rw [← e1] at hu'
    rw [hu, hu']
    simp only
    rw [hn]
    have key : (hideSecrets u == hideSecrets s') =
        (hideSecrets (u.put ((Hid.mk (hand (withSecrets s w).me.hand) t.me.deck ((withSecrets s w).me.dormant ++ eu)
          t.me.secretBelief).pull ku) (t.opp.hid.pull lu)) == hideSecrets t') := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · exact hide_transfer hD hO U.hk U.hl B.hk B.hl B'.hk B'.hl U.me U.opp rfl rfl rfl B.me B.opp B'me B'.opp ho'
      · exact hide_transfer hD.symm ⟨hO.1.symm, hO.2.symm⟩ (hD ▸ U.hk) (hO.2 ▸ U.hl) B'.hk B'.hl B.hk B.hl
          rfl rfl U.me U.opp rfl B'me B'.opp B.me B.opp ho'.symm
    rw [← key]
    rfl

/-! ### 做一步以后看到的还是一样 -/

theorem noteStep_belief (T : State → Option State) (s s' : State) :
    (noteStep T s s').opp.secretBelief = s.opp.secretBelief.map (beliefAfter T s s') := by
  unfold noteStep; cases s.opp.secretBelief <;> rfl

theorem noteStep_shape (T : State → Option State) (s s' : State) : ∃ b, noteStep T s s' = setBelief s' b := by
  unfold noteStep; cases s.opp.secretBelief with
  | none => exact ⟨_, rfl⟩
  | some ws => exact ⟨_, rfl⟩

theorem glimpse_setBelief (s s' : State) (b : Option (List (List Secret))) : glimpse s (setBelief s' b) = glimpse s s' := rfl

/-- 没有重复时，变少了的列表加上去掉的那些，就是原来的列表 -/
theorem count_sublist {α : Type} [BEq α] [LawfulBEq α] {l m : List α} (h : m.Sublist l) (hn : l.Nodup) (a : α) :
    l.count a = m.count a + (l.filter fun x => !m.contains x).count a := by
  by_cases ha : a ∈ m
  · have h1 : (l.filter fun x => !m.contains x).count a = 0 := by
      apply List.count_eq_zero_of_not_mem
      simp [List.mem_filter, ha]
    have h2 := h.count_le a
    have h3 := List.nodup_iff_count.mp hn a
    have h4 := List.count_pos_iff.mpr ha
    omega
  · have h1 : (l.filter fun x => !m.contains x).count a = l.count a := by
      rw [List.count_filter]; simp [ha]
    rw [h1, List.count_eq_zero_of_not_mem ha, Nat.zero_add]

/-- 一步以前对手看不到的牌，就是一步以后看不到的牌，加上这一步亮出来的（烧掉的牌、触发了的奥秘） -/
theorem hiddenPool_step (oppDeck : Deck) {s s' : State} {l : Nat} (hl : l ≤ s.opp.deck.length)
    (h : s'.opp.hid = s.opp.hid.pull l) (so : s'.opp.secrets.Sublist s.opp.secrets) (hp : Proper s) :
    s'.opp.hand.filter isCoin = s.opp.hand.filter isCoin ∧
    (hiddenPool oppDeck s).Perm
      (hiddenPool oppDeck s' ++ ((glimpse s s').burned ++ (glimpse s s').fired.filterMap (secretCard oppDeck))) := by
  have h1 : s'.opp.hand = s.opp.hand ++ (s.opp.deck.take l).take (maxHand - s.opp.hand.length) := congrArg Hid.hand h
  have h2 : s'.opp.deck = s.opp.deck.drop l := congrArg Hid.deck h
  have hc : ∀ c ∈ (s.opp.deck.take l).take (maxHand - s.opp.hand.length), isCoin c = false := fun c hc =>
    hp.noCoin c (List.mem_of_mem_take (List.mem_of_mem_take hc))
  have f1 : ((s.opp.deck.take l).take (maxHand - s.opp.hand.length)).filter isCoin = [] := by
    rw [List.filter_eq_nil_iff]; intro c h; simp [hc c h]
  have f2 : ((s.opp.deck.take l).take (maxHand - s.opp.hand.length)).filter (fun c => !isCoin c) =
      (s.opp.deck.take l).take (maxHand - s.opp.hand.length) := by
    rw [List.filter_eq_self]; intro c h; simp [hc c h]
  constructor
  · rw [h1, List.filter_append, f1, List.append_nil]
  · have hb : (glimpse s s').burned = (s.opp.deck.take l).drop (maxHand - s.opp.hand.length) := by
      show (s.opp.deck.take (s.opp.deck.length - s'.opp.deck.length)).drop (s'.opp.hand.length - s.opp.hand.length) = _
      rw [h1, h2, List.length_drop, List.length_append, List.length_take, List.length_take,
        show s.opp.deck.length - (s.opp.deck.length - l) = l by omega,
        show s.opp.hand.length + min (maxHand - s.opp.hand.length) (min l s.opp.deck.length) - s.opp.hand.length =
          min (maxHand - s.opp.hand.length) l by omega]
      by_cases hm : maxHand - s.opp.hand.length ≤ l
      · rw [Nat.min_eq_left hm]
      · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    have hsec : s.opp.secrets.Perm (s'.opp.secrets ++ (glimpse s s').fired) := by
      rw [List.perm_iff_count]
      intro a
      rw [List.count_append]
      exact count_sublist so hp.nodup a
    have hsec2 := hsec.filterMap (secretCard oppDeck)
    rw [List.filterMap_append] at hsec2
    rw [hb]
    unfold hiddenPool
    rw [h1, h2, List.filter_append, f2]
    have hd : s.opp.deck = (s.opp.deck.take l).take (maxHand - s.opp.hand.length) ++
        ((s.opp.deck.take l).drop (maxHand - s.opp.hand.length) ++ s.opp.deck.drop l) := by
      rw [← List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [List.perm_iff_count] at hsec2 ⊢
    intro a
    have e1 := hsec2 a
    have e2 := congrArg (List.count a) hd
    simp only [List.count_append] at e1 e2 ⊢
    omega

theorem Became.proper {h : List Card} {s t : State} {k l : Nat} {e : List Secret} (B : Became h s t k l e) (hp : Proper s) :
    Proper t := by
  have h2 : t.opp.deck = s.opp.deck.drop l := congrArg Hid.deck B.opp
  exact ⟨fun c hc => hp.noCoin c (List.mem_of_mem_drop (h2 ▸ hc)), hp.nodup.sublist B.so⟩

/-- **做一步以后看到的还是一样**：看到的一样的两个局面做同一步 `T`，这一步看到的事也一样，
做完、更新了奥秘记录以后，看到的还是一样 -/
theorem step_same {T : State → Option State} {hand : List Card → List Card} (hT : Fair T hand) {oppDeck : Deck}
    {s t s' t' : State} (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t) (hs : T s = some s') (ht : T t = some t')
    (hg : glimpse s s' = glimpse t t') :
    SameInfo oppDeck (noteStep T s s') (noteStep T t t') ∧ Proper (noteStep T s s') ∧ Proper (noteStep T t t') := by
  obtain ⟨k, l, e, B⟩ : ∃ k l e, Became (hand s.me.hand) s s' k l e := by
    rcases hT.alike s with ⟨h, _⟩ | ⟨x, k, l, e, h, B, _⟩
    · rw [h] at hs; cases hs
    · rw [h] at hs; cases hs; exact ⟨k, l, e, B⟩
  obtain ⟨k', l', e', B'⟩ : ∃ k l e, Became (hand t.me.hand) t t' k l e := by
    rcases hT.alike t with ⟨h, _⟩ | ⟨x, k, l, e, h, B, _⟩
    · rw [h] at ht; cases ht
    · rw [h] at ht; cases ht; exact ⟨k, l, e, B⟩
  have ho' : observe s' = observe t' := congrArg Glimpse.seen hg
  have hf : fired s s' = fired t t' := congrArg Glimpse.fired hg
  obtain ⟨c1, p1⟩ := hiddenPool_step oppDeck B.hl B.opp B.so ps
  obtain ⟨c2, p2⟩ := hiddenPool_step oppDeck B'.hl B'.opp B'.so pt
  have hb : (noteStep T s s').opp.secretBelief = (noteStep T t t').opp.secretBelief := by
    rw [noteStep_belief, noteStep_belief, h.belief]
    congr 1
    funext ws
    exact beliefAfter_same hT.alike h.obs hs ht ho' hf ws
  have d1 : s'.me.deck = s.me.deck.drop k := congrArg Hid.deck B.me
  have d2 : t'.me.deck = t.me.deck.drop k' := congrArg Hid.deck B'.me
  have g1 : s.me.deck.take k = t.me.deck.take k' := by
    have := congrArg Glimpse.drawn hg
    simp only [glimpse, d1, d2, List.length_drop] at this
    rwa [show s.me.deck.length - (s.me.deck.length - k) = k by have := B.hk; omega,
      show t.me.deck.length - (t.me.deck.length - k') = k' by have := B'.hk; omega] at this
  obtain ⟨b1, n1⟩ := noteStep_shape T s s'
  obtain ⟨b2, n2⟩ := noteStep_shape T t t'
  refine ⟨⟨?_, hb, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [n1, n2]; exact ho'
  · rw [n1, n2]
    show s'.opp.hand.filter isCoin = t'.opp.hand.filter isCoin
    rw [c1, c2, h.coins]
  · rw [n1, n2]
    show s'.me.deck.Perm t'.me.deck
    rw [d1, d2]
    have hd := h.deck
    rw [← List.take_append_drop k s.me.deck, ← List.take_append_drop k' t.me.deck, g1] at hd
    exact (List.perm_append_left_iff _).mp hd
  · rw [n1, n2]
    show (hiddenPool oppDeck s').Perm (hiddenPool oppDeck t')
    have h3 := (p1.symm.trans h.pool).trans p2
    rw [hg] at h3
    exact (List.perm_append_right_iff _).mp h3
  · rw [n1]; exact ⟨(B.proper ps).noCoin, (B.proper ps).nodup⟩
  · rw [n2]; exact ⟨(B'.proper pt).noCoin, (B'.proper pt).nodup⟩

/-- 看到的一样的两个局面上，同一步要么都合法，要么都不合法 -/
theorem legal_same {T : State → Option State} {hand : List Card → List Card} (hT : Fair T hand) {s t : State}
    (h : observe s = observe t) : (T s).isSome = (T t).isSome := by
  have e := observe_redo h t.opp.secrets
  have e' : withSecrets t t.opp.secrets = t := rfl
  rw [e'] at e
  have hD := (observe_deck h).symm
  have hO := observe_like h
  rw [← hT.sec s t.opp.secrets]
  rcases hT.alike (withSecrets s t.opp.secrets) with ⟨n1, n2⟩ | ⟨u, k, l, e1, hu, _, R⟩
  · rw [n1, e, n2 _ _ _ hD hO]
  · have := R _ t.me.secretBelief _ hD hO
    rw [← e] at this
    rw [hu, this]; rfl

/-- `noteAct`、`noteSeeded` 就是 `noteStep`（没有记录时也一样） -/
theorem note_eq {T : State → Option State} {hand : List Card → List Card} (hT : Fair T hand) {s s' : State}
    (hs : T s = some s') : (if s.opp.secretBelief.isSome then noteStep T s s' else s') = noteStep T s s' := by
  split
  · rfl
  · rename_i hb
    have hb : s.opp.secretBelief = none := by simpa using hb
    have hb' : s'.opp.secretBelief = none := by
      rcases hT.alike s with ⟨h, _⟩ | ⟨x, k, l, e, h, B, _⟩
      · rw [h] at hs; cases hs
      · rw [h] at hs; cases hs
        exact (congrArg Hid.belief B.opp).trans hb
    unfold noteStep
    rw [hb]
    show s' = setBelief s' none
    rw [← hb']
    rfl

/-! ## 整个回合 -/

/-- 执行时的一步看到的事：做了什么，随机法术的随机数，和 `Glimpse` -/
def MStep.sees (m : MStep) : Action × Option UInt64 × Glimpse := (m.act, m.seed, glimpse m.before m.after)

/-- 两串动作：只要到某一步为止看到的事都一样，下一步做什么（或者就此结束）就一样 -/
inductive Agree : List MStep → List MStep → Prop
  | nil : Agree [] []
  | cons {a b : MStep} {l m : List MStep} : a.act = b.act → (MStep.sees a = MStep.sees b → Agree l m) → Agree (a :: l) (b :: m)

/-- `Agree` 按第几步说的样子 -/
theorem Agree.next {l m : List MStep} (h : Agree l m) : ∀ i : Nat,
    (l.take i).map MStep.sees = (m.take i).map MStep.sees → (l[i]?).map MStep.act = (m[i]?).map MStep.act := by
  induction h with
  | nil => intro i _; rfl
  | cons ha _ ih =>
    intro i hi
    cases i with
    | zero => simp [ha]
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.cons.injEq] at hi
      simpa using ih hi.1 i hi.2

/-- 执行一个计划，需要重新想时接着做 `K` -/
def execThen (K : Rng → State → List MStep) (plan : List Action) (g : Rng) (s d : State) : List MStep :=
  let r := maskExec plan g s d
  r.2.2.1 ++ if r.2.2.2 then K r.2.1 r.1 else []

theorem maskTurn_succ (think : Think) (mask : State → State) (fuel : Nat) (ga g : Rng) (s : State) :
    (maskTurn think mask (fuel + 1) ga g s).2.2 =
      if s.gameOver then [] else
        execThen (fun g' s' => (maskTurn think mask fuel (think ga (mask s)).2.2.2 g' s').2.2) (think ga (mask s)).1 g s
          (think ga (mask s)).2.1 := by
  rw [maskTurn]
  cases s.gameOver
  · simp only [Bool.false_eq_true, ite_false, execThen]
    cases (maskExec (think ga (mask s)).1 g s (think ga (mask s)).2.1).2.2.2 <;> simp
  · simp only [ite_true]

theorem glimpse_seen {a b : MStep} (h : MStep.sees a = MStep.sees b) :
    a.seed = b.seed ∧ glimpse a.before a.after = glimpse b.before b.after :=
  ⟨congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩

theorem noteAct_eq {s s' : State} {a : Action} (h : s.step a = some s') :
    noteAct s a s' = noteStep (fun x => x.step a) s s' := note_eq (State.step_fair a) h

theorem noteSeeded_eq {s s' : State} {a : Action} {r : UInt64} (h : seededPlay r a s = some s') :
    noteSeeded r a s s' = noteStep (seededPlay r a) s s' := note_eq (seededPlay_fair r a) h

/-- 真的做了 `a`（`T` 是 `a` 的结算）以后，两边接着做的事 `l`、`m` 合得上，加上这一步也合得上 -/
theorem Agree.step {T : State → Option State} {hand : List Card → List Card} (hT : Fair T hand) {oppDeck : Deck}
    {s t s' t' : State} (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t) (hs : T s = some s') (ht : T t = some t')
    {a : Action} {r : Option UInt64} {l m : List MStep}
    (hl : observe s' = observe t' → SameInfo oppDeck (noteStep T s s') (noteStep T t t') → Proper (noteStep T s s') →
      Proper (noteStep T t t') → Agree l m) :
    Agree (⟨s, a, r, noteStep T s s'⟩ :: l) (⟨t, a, r, noteStep T t t'⟩ :: m) := by
  refine .cons rfl fun hv => ?_
  have hg := (glimpse_seen hv).2
  obtain ⟨b1, n1⟩ := noteStep_shape T s s'
  obtain ⟨b2, n2⟩ := noteStep_shape T t t'
  simp only [n1, n2, glimpse_setBelief] at hg
  obtain ⟨h1, h2, h3⟩ := step_same hT ps pt h hs ht hg
  exact hl (congrArg Glimpse.seen hg) h1 h2 h3

/-- **执行同一个计划**：两个局面看到的一样，执行同一个计划，只要看到的事都一样，每一步就都一样 -/
theorem maskExec_agree {oppDeck : Deck} {K : Rng → State → List MStep}
    (hK : ∀ g g' s t, Proper s → Proper t → SameInfo oppDeck s t → Agree (K g s) (K g' t)) :
    ∀ (plan : List Action) (g g' : Rng) (s t d : State), Proper s → Proper t → SameInfo oppDeck s t →
      Agree (execThen K plan g s d) (execThen K plan g' t d)
  | [], _, _, _, _, _, _, _, _ => .nil
  | a :: rest, g, g', s, t, d, ps, pt, h => by
    have leg : (s.step a).isSome = (t.step a).isSome := legal_same (State.step_fair a) h.obs
    cases hs : s.step a with
    | some s' =>
      cases ht : t.step a with
      | none => rw [hs, ht] at leg; cases leg
      | some t' =>
        have e1 := noteAct_eq hs
        have e2 := noteAct_eq ht
        cases hd : d.step a with
        | none =>
          have := Agree.step (State.step_fair a) ps pt h hs ht (a := a) (r := none) fun _ h1 h2 h3 =>
            hK g g' _ _ h2 h3 h1
          simpa only [execThen, maskExec, hs, ht, hd, e1, e2, ite_true, List.cons_append, List.nil_append] using this
        | some d' =>
          have := Agree.step (State.step_fair a) ps pt h hs ht (a := a) (r := none)
            (l := if observe s' == observe d' then execThen K rest g (noteStep (fun x => x.step a) s s') d'
              else K g (noteStep (fun x => x.step a) s s'))
            (m := if observe t' == observe d' then execThen K rest g' (noteStep (fun x => x.step a) t t') d'
              else K g' (noteStep (fun x => x.step a) t t')) fun ho h1 h2 h3 => by
              rw [ho]
              split
              · exact maskExec_agree hK rest g g' _ _ d' h2 h3 h1
              · exact hK g g' _ _ h2 h3 h1
          simp only [execThen, maskExec, hs, ht, hd, e1, e2]
          cases c1 : (observe s' == observe d') <;> cases c2 : (observe t' == observe d') <;>
            simpa only [c1, c2, execThen, ite_true, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append] using this
    | none =>
      cases ht : t.step a with
      | some t' => rw [hs, ht] at leg; cases leg
      | none =>
        have leg1 := legal_same (seededPlay_fair g.next.1 a) h.obs
        have leg2 := seededPlay_legal g.next.1 g'.next.1 a t
        cases hs2 : seededPlay g.next.1 a s with
        | none =>
          cases ht2 : seededPlay g'.next.1 a t with
          | some t' => rw [hs2] at leg1; rw [ht2, ← leg1] at leg2; cases leg2
          | none =>
            simpa only [execThen, maskExec, hs, ht, hs2, ht2, ite_true, List.nil_append] using hK g.next.2 g'.next.2 s t ps pt h
        | some s' =>
          cases ht2 : seededPlay g'.next.1 a t with
          | none => rw [hs2] at leg1; rw [ht2, ← leg1] at leg2; cases leg2
          | some t' =>
            simp only [execThen, maskExec, hs, ht, hs2, ht2, ite_true, List.cons_append, List.nil_append]
            refine .cons rfl fun hv => ?_
            have hr : g.next.1 = g'.next.1 := Option.some.inj (glimpse_seen hv).1
            rw [← hr] at ht2 hv ⊢
            rw [noteSeeded_eq hs2, noteSeeded_eq ht2] at hv ⊢
            have := Agree.step (seededPlay_fair g.next.1 a) ps pt h hs2 ht2 (a := a) (r := some g.next.1) fun _ h1 h2 h3 =>
              hK g.next.2 g'.next.2 _ _ h2 h3 h1
            cases this with
            | cons _ h => exact h hv

/-- **没有偷看（一个回合）**：两个局面看到的一样（对手手里、牌库里、奥秘里各是哪几张，自己的牌库怎么排，都可以不同），
AI 自己的随机数 `ga` 一样，对局的随机数 `g`、`g'` 任意。不管 AI 怎么想（`think` 是任意的函数），
只要到某一步为止看到的事都一样，它的下一个动作就一样，包括在哪里结束回合 -/
theorem maskTurn_agree (think : Think) (myDeck oppDeck : Deck) : ∀ (fuel : Nat) (ga g g' : Rng) (s t : State),
    Proper s → Proper t → SameInfo oppDeck s t →
      Agree (maskTurn think (maskState myDeck oppDeck) fuel ga g s).2.2
        (maskTurn think (maskState myDeck oppDeck) fuel ga g' t).2.2
  | 0, _, _, _, _, _, _, _, _ => .nil
  | fuel + 1, ga, g, g', s, t, ps, pt, h => by
    rw [maskTurn_succ, maskTurn_succ, maskState_same myDeck h, observe_over h.obs]
    split
    · exact .nil
    · exact maskExec_agree (fun g g' s t ps pt h => maskTurn_agree think myDeck oppDeck fuel _ g g' s t ps pt h) _ g g' s t _ ps pt h

/-- 同上，写成「第 `i` 个动作」 -/
theorem maskTurn_no_peek (think : Think) (myDeck oppDeck : Deck) (fuel : Nat) (ga g g' : Rng) {s t : State}
    (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t) (i : Nat)
    (hi : ((maskTurn think (maskState myDeck oppDeck) fuel ga g s).2.2.take i).map MStep.sees =
      ((maskTurn think (maskState myDeck oppDeck) fuel ga g' t).2.2.take i).map MStep.sees) :
    ((maskTurn think (maskState myDeck oppDeck) fuel ga g s).2.2[i]?).map MStep.act =
      ((maskTurn think (maskState myDeck oppDeck) fuel ga g' t).2.2[i]?).map MStep.act :=
  (maskTurn_agree think myDeck oppDeck fuel ga g g' s t ps pt h).next i hi

/-! ## 用在 `Agent` 上 -/

/-- 轮到自己时整理奥秘记录，只用到看得到的东西 -/
theorem prepBelief_same {oppDeck : Deck} {s t : State} (h : SameInfo oppDeck s t) :
    SameInfo oppDeck (prepBelief oppDeck s) (prepBelief oppDeck t) := by
  refine ⟨h.obs, ?_, h.coins, h.deck, h.pool⟩
  simp only [prepBelief, setBelief, h.belief, observe_secrets h.obs]

theorem prepBelief_proper (oppDeck : Deck) {s : State} (h : Proper s) : Proper (prepBelief oppDeck s) := ⟨h.noCoin, h.nodup⟩

/-- 回合结束时更新奥秘记录，只用到看得到的东西：结束时的触发器看到的事一样，更新以后看到的还是一样 -/
theorem noteFinish_same {oppDeck : Deck} {s t : State} (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t)
    (hg : glimpse s s.finishTurn = glimpse t t.finishTurn) : SameInfo oppDeck (noteFinish s) (noteFinish t) := by
  have hb := (step_same State.finishTurn_fair ps pt h rfl rfl hg).1.belief
  unfold noteFinish
  rw [h.belief, observe_over h.obs]
  split
  · exact ⟨h.obs, hb, h.coins, h.deck, h.pool⟩
  · exact h

/-- **`xm-` 的 AI 没有偷看**：两个局面看到的一样，AI 从对局的随机数里抽到的那个数一样，后面的随机数任意 -/
theorem Agent.turnMasked_agree (ag : Agent) (myDeck oppDeck : Deck) {g g' : Rng} (hg : g.next.1 = g'.next.1) {s t : State}
    (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t) :
    Agree (ag.turnMasked myDeck oppDeck g s).2.2 (ag.turnMasked myDeck oppDeck g' t).2.2 := by
  show Agree (maskTurn _ _ 20 ⟨g.next.1⟩ g.next.2 s).2.2 (maskTurn _ _ 20 ⟨g'.next.1⟩ g'.next.2 t).2.2
  rw [hg]
  exact maskTurn_agree _ myDeck oppDeck 20 _ _ _ s t ps pt h

/-- `Agent.turn` 记下的动作（`xm-` 时）就是 `Agent.turnMasked` 的 -/
theorem Agent.turn_acts (ag : Agent) (hm : ag.mask = true) (myDeck oppDeck : Deck) (g : Rng) (s : State) :
    (ag.turn myDeck oppDeck g s).2.2.map (·.2) =
      (ag.turnMasked myDeck oppDeck g (if ag.cfg.hist then prepBelief oppDeck s else s)).2.2.map MStep.act := by
  simp only [Agent.turn, hm, ite_true, List.map_map]
  rfl

/-- **第一个动作**：看到的一样，`xm-` 的 AI（`Agent.turn`，对局程序用的就是它）的第一个动作就一样，
包括一个动作也不做就结束回合。对手手里到底是什么牌，对它没有任何影响 -/
theorem Agent.turn_first (ag : Agent) (hm : ag.mask = true) (myDeck oppDeck : Deck) {g g' : Rng}
    (hg : g.next.1 = g'.next.1) {s t : State} (ps : Proper s) (pt : Proper t) (h : SameInfo oppDeck s t) :
    ((ag.turn myDeck oppDeck g s).2.2.map (·.2))[0]? = ((ag.turn myDeck oppDeck g' t).2.2.map (·.2))[0]? := by
  rw [Agent.turn_acts ag hm, Agent.turn_acts ag hm, List.getElem?_map, List.getElem?_map]
  split
  · exact (Agent.turnMasked_agree ag myDeck oppDeck hg (prepBelief_proper _ ps) (prepBelief_proper _ pt)
      (prepBelief_same h)).next 0 (by simp only [List.take_zero, List.map_nil])
  · exact (Agent.turnMasked_agree ag myDeck oppDeck hg ps pt h).next 0 (by simp only [List.take_zero, List.map_nil])

/-! 十六套牌里没有幸运币，也没有发现牌（`xm-` 不支持发现牌） -/

#guard pool16.length == 16
#guard pool16.all fun d => d.cards.all fun c => !isCoin c && c.discover.isNone

end Hearthstone

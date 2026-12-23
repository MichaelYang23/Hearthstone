import Hearthstone.Rules

/-!
# 规则引擎不看牌的内容

「AI 没有偷看」（`NoPeek.lean`）要用到规则引擎的一条性质：做一步以后，场面、英雄、奥秘变成什么样，
**和看不到的牌是哪几张没有关系**。引擎里只有抽牌（`Player.drawOne`）会碰牌库，而且只看牌库空不空、手牌满不满，
然后把最上面的几张原样移到手里（满了就爆掉）；没有哪个效果会看手牌或者牌库里是什么牌。

这里把它写成一个性质 `Blind f`，对效果 DSL 的解释函数和引擎的每个操作各证明一次，所以对这个 DSL 能写出来的**所有卡牌**都成立，
不只是十六套牌：

* `Hid` 是一方的手牌、牌库、还没生效的奥秘和 AI 的记录；`Player.put` 把它们换掉，别的不变；
* `Blind f`：对每个局面，存在 `k`、`l`，不管双方的手牌和牌库换成什么（只要张数一样），
  `f` 的结果都是「原来的结果，换上从新的牌库里抽了 `k`（`l`）张以后的手牌和牌库」（`Hid.pull`）。
  另外 `f` 只会让生效中的奥秘变少，不会变多。
* `State.step_alike`：一个动作，把对手的手牌、牌库换掉，把自己牌库的顺序（或者内容）换掉，合不合法不变，
  结果除了抽到的牌以外也不变。
-/

namespace Hearthstone

/-! ## 看不到的部分 -/

/-- 一方的手牌、牌库、还没生效的奥秘，和对手对这一方奥秘的记录（引擎不读它） -/
structure Hid where
  hand : List Card
  deck : List Card
  dormant : List Secret
  belief : Option (List (List Secret))

def Player.hid (p : Player) : Hid := ⟨p.hand, p.deck, p.dormant, p.secretBelief⟩

/-- 换掉一方看不到的部分 -/
def Player.put (p : Player) (x : Hid) : Player :=
  { p with hand := x.hand, deck := x.deck, dormant := x.dormant, secretBelief := x.belief }

def State.put (s : State) (x y : Hid) : State := { me := s.me.put x, opp := s.opp.put y }

theorem Player.put_hid (p : Player) : p.put p.hid = p := rfl
theorem State.put_hid (s : State) : s.put s.me.hid s.opp.hid = s := rfl
@[simp] theorem Player.put_put (p : Player) (x y : Hid) : (p.put x).put y = p.put y := rfl
@[simp] theorem Player.hid_put (p : Player) (x : Hid) : (p.put x).hid = x := rfl
@[simp] theorem State.put_put (s : State) (x y x' y' : Hid) : (s.put x y).put x' y' = s.put x' y' := rfl
@[simp] theorem State.put_me (s : State) (x y : Hid) : (s.put x y).me = s.me.put x := rfl
@[simp] theorem State.put_opp (s : State) (x y : Hid) : (s.put x y).opp = s.opp.put y := rfl

/-- 手牌和牌库的张数一样 -/
def Hid.Like (x y : Hid) : Prop := x.hand.length = y.hand.length ∧ x.deck.length = y.deck.length

theorem Hid.Like.refl (x : Hid) : x.Like x := ⟨rfl, rfl⟩

/-- 从牌库上面抽 `k` 张：手牌满 10 张以后抽到的爆掉 -/
def Hid.pull (k : Nat) (x : Hid) : Hid :=
  { x with hand := x.hand ++ (x.deck.take k).take (maxHand - x.hand.length), deck := x.deck.drop k }

@[simp] theorem Hid.pull_zero (x : Hid) : x.pull 0 = x := by simp [Hid.pull]

theorem Hid.pull_pull (j k : Nat) (x : Hid) : (x.pull j).pull k = x.pull (j + k) := by
  obtain ⟨h, d, dm, b⟩ := x
  simp only [Hid.pull, Hid.mk.injEq, List.drop_drop, and_true, List.append_assoc, List.append_cancel_left_eq,
    List.length_append, List.length_take]
  rw [List.take_add, List.take_append]
  congr 1
  simp only [List.length_take]
  by_cases hj : min j d.length ≤ maxHand - h.length
  · congr 1; omega
  · rw [show maxHand - (h.length + min (maxHand - h.length) (min j d.length)) = 0 by omega,
      show maxHand - h.length - min j d.length = 0 by omega]

theorem Hid.Like.pull {x y : Hid} (h : x.Like y) (k : Nat) : (x.pull k).Like (y.pull k) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp [Hid.pull, h1, h2]
  · simp [Hid.pull, h2]

/-! ## 对一方做的事 -/

/-- 对一方做的事 `f` 不看手牌和牌库的内容：结果只差抽了 `k` 张牌；生效中的奥秘只会变少 -/
def PBlind (f : Player → Player) : Prop :=
  ∀ p, ∃ k, k ≤ p.deck.length ∧ (∀ x : Hid, x.Like p.hid → f (p.put x) = (f p).put (x.pull k)) ∧
    (f p).secrets.Sublist p.secrets

theorem PBlind.comp {f g : Player → Player} (hf : PBlind f) (hg : PBlind g) : PBlind fun p => g (f p) := by
  intro p
  obtain ⟨j, hj, ej, sj⟩ := hf p
  obtain ⟨k, hk, ek, sk⟩ := hg (f p)
  have hh : (f p).hid = p.hid.pull j := by
    have := ej p.hid (Hid.Like.refl _)
    rw [Player.put_hid] at this
    rw [this, Player.hid_put]
  have hd : (f p).deck = p.deck.drop j := congrArg Hid.deck hh
  refine ⟨j + k, ?_, fun x hx => ?_, sk.trans sj⟩
  · rw [hd, List.length_drop] at hk; omega
  · show g (f (p.put x)) = _
    rw [ej x hx, ek (x.pull j) (by rw [hh]; exact hx.pull j), Hid.pull_pull]

/-- 不碰手牌、牌库的操作 -/
theorem PBlind.still {f : Player → Player} (h : ∀ p x, f (p.put x) = (f p).put x)
    (hs : ∀ p, (f p).secrets.Sublist p.secrets) : PBlind f :=
  fun p => ⟨0, Nat.zero_le _, fun x _ => by rw [h, Hid.pull_zero], hs p⟩

theorem PBlind.id : PBlind fun p => p := .still (fun _ _ => rfl) fun _ => List.Sublist.refl _

/-- 参数从看得到的部分算出来 -/
theorem PBlind.dep {α : Type} (a : Player → α) (ha : ∀ p x, a (p.put x) = a p) {F : α → Player → Player}
    (h : ∀ a, PBlind (F a)) : PBlind fun p => F (a p) p := by
  intro p
  obtain ⟨k, hk, ek, sk⟩ := h (a p) p
  exact ⟨k, hk, fun x hx => by show F (a (p.put x)) _ = _; rw [ha]; exact ek x hx, sk⟩

theorem PBlind.foldl {α : Type} {g : Player → α → Player} (h : ∀ a, PBlind (g · a)) :
    ∀ l : List α, PBlind fun p => l.foldl g p
  | [] => .id
  | a :: l => (h a).comp (PBlind.foldl h l)

theorem Player.damageHero_put (p : Player) (x : Hid) (n : Nat) : (p.put x).damageHero n = (p.damageHero n).put x := by
  by_cases h : p.hero.fatal n = true <;> cases h2 : p.secrets.find? Secret.blocksFatal <;>
    simp [Player.damageHero, Player.put, h, h2]

theorem Player.damageHero_secrets (p : Player) (n : Nat) : (p.damageHero n).secrets.Sublist p.secrets := by
  unfold Player.damageHero
  split
  · split
    · exact List.erase_sublist
    · exact List.Sublist.refl _
  · exact List.Sublist.refl _

theorem Player.damageHero_blind (n : Nat) : PBlind (·.damageHero n) :=
  .still (fun p x => p.damageHero_put x n) fun p => p.damageHero_secrets n

theorem Hit.onPlayer_blind (h : Hit) : PBlind h.onPlayer := by
  cases h
  case damage n => exact Player.damageHero_blind n
  all_goals exact .still (fun _ _ => rfl) fun _ => List.Sublist.refl _

theorem Hit.onPlayerAll_blind (hits : List Hit) : PBlind (Hit.onPlayerAll hits) :=
  PBlind.foldl (g := fun p (x : Hit) => x.onPlayer p) (fun x => x.onPlayer_blind) hits

theorem Player.drawOne_nil {p : Player} (h : p.deck = []) :
    p.drawOne = { p with fatigue := p.fatigue + 1 }.damageHero (p.fatigue + 1) := by
  unfold Player.drawOne; rw [h]

theorem Player.drawOne_cons {p : Player} {c : Card} {rest : List Card} (h : p.deck = c :: rest) :
    p.drawOne = if p.hand.length < maxHand then { p with deck := rest, hand := p.hand ++ [c] } else { p with deck := rest } := by
  unfold Player.drawOne; rw [h]

theorem Player.drawOne_blind : PBlind Player.drawOne := by
  intro p
  cases hd : p.deck with
  | nil =>
    refine ⟨0, Nat.zero_le _, fun x hx => ?_, ?_⟩
    · have hx2 : (p.put x).deck = [] := by
        have := hx.2
        simp only [Player.hid, hd, List.length_nil] at this
        exact List.length_eq_zero_iff.mp this
      rw [Player.drawOne_nil hx2, Player.drawOne_nil hd, Hid.pull_zero]
      exact Player.damageHero_put { p with fatigue := p.fatigue + 1 } x _
    · rw [Player.drawOne_nil hd]
      exact Player.damageHero_secrets { p with fatigue := p.fatigue + 1 } _
  | cons c rest =>
    refine ⟨1, by simp, fun x hx => ?_, ?_⟩
    · obtain ⟨h, d, dm, b⟩ := x
      obtain ⟨h1, h2⟩ := hx
      simp only [Player.hid, hd, List.length_cons] at h1 h2
      cases d with
      | nil => simp at h2
      | cons c' rest' =>
        rw [Player.drawOne_cons hd, Player.drawOne_cons (p := p.put _) (c := c') (rest := rest') rfl]
        simp only [Player.put, Hid.pull, h1]
        by_cases hl : p.hand.length < maxHand
        · rw [ite_eq_left hl, ite_eq_left hl]
          rw [show (List.take 1 (c' :: rest')) = [c'] by simp, List.take_of_length_le (by simp; omega)]
          rfl
        · rw [ite_eq_right hl, ite_eq_right hl, show maxHand - p.hand.length = 0 by omega]
          simp
    · rw [Player.drawOne_cons hd]
      split <;> exact List.Sublist.refl _

theorem Player.drawN_blind : ∀ n : Nat, PBlind (·.drawN n)
  | 0 => .id
  | n + 1 => Player.drawOne_blind.comp (Player.drawN_blind n)

theorem Player.summonToken_blind (t : Token) : PBlind (·.summonToken t) := by
  refine .still (fun p x => ?_) (fun p => ?_)
  · by_cases h : p.board.length < maxBoard <;> simp [Player.summonToken, Player.put, h]
  · unfold Player.summonToken
    split <;> exact List.Sublist.refl _

theorem Player.summonTokens_blind (t : Token) : ∀ n : Nat, PBlind (·.summonTokens t n)
  | 0 => .id
  | n + 1 => (Player.summonToken_blind t).comp (Player.summonTokens_blind t n)

theorem Player.hitAll_blind (a b : Bool) (hits : List Hit) : PBlind (·.hitAll a b hits) := by
  have h1 : PBlind fun p => if a then Hit.onPlayerAll hits p else p := by
    cases a
    · exact .id
    · exact Hit.onPlayerAll_blind hits
  have h2 : PBlind fun q : Player => { q with board := if b then q.board.map (Hit.onMinionAll hits) else q.board } :=
    .still (fun _ _ => rfl) fun _ => List.Sublist.refl _
  exact h1.comp h2

theorem Player.rebornOne_blind (m : Minion) : PBlind (·.rebornOne m) := by
  refine .still (fun p x => ?_) (fun p => ?_)
  · cases hr : m.reborn with
    | none => simp [Player.rebornOne, hr]
    | some spec => by_cases h : p.board.length < maxBoard <;> simp [Player.rebornOne, hr, Player.put, h]
  · unfold Player.rebornOne
    split
    · split <;> exact List.Sublist.refl _
    · exact List.Sublist.refl _

/-! ## 对局面做的事 -/

/-- 对局面做的事 `f` 在局面 `s` 上：我方抽 `k` 张，对手抽 `l` 张，别的都和看不到的牌无关；双方生效中的奥秘只会变少 -/
structure Moves (f : State → State) (s : State) (k l : Nat) : Prop where
  hk : k ≤ s.me.deck.length
  hl : l ≤ s.opp.deck.length
  eq : ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid → f (s.put x y) = (f s).put (x.pull k) (y.pull l)
  sm : (f s).me.secrets.Sublist s.me.secrets
  so : (f s).opp.secrets.Sublist s.opp.secrets

/-- 对局面做的事 `f` 不看双方手牌和牌库的内容 -/
def Blind (f : State → State) : Prop := ∀ s, ∃ k l, Moves f s k l

theorem Moves.me_hid {f : State → State} {s : State} {k l : Nat} (h : Moves f s k l) :
    (f s).me.hid = s.me.hid.pull k := by
  have := h.eq s.me.hid s.opp.hid (Hid.Like.refl _) (Hid.Like.refl _)
  rw [State.put_hid] at this
  rw [this]; rfl

theorem Moves.opp_hid {f : State → State} {s : State} {k l : Nat} (h : Moves f s k l) :
    (f s).opp.hid = s.opp.hid.pull l := by
  have := h.eq s.me.hid s.opp.hid (Hid.Like.refl _) (Hid.Like.refl _)
  rw [State.put_hid] at this
  rw [this]; rfl

theorem Moves.comp {f g : State → State} {s : State} {k l k' l' : Nat} (hf : Moves f s k l)
    (hg : Moves g (f s) k' l') : Moves (fun s => g (f s)) s (k + k') (l + l') := by
  have h1 : (f s).me.deck = s.me.deck.drop k := congrArg Hid.deck hf.me_hid
  have h2 : (f s).opp.deck = s.opp.deck.drop l := congrArg Hid.deck hf.opp_hid
  have hk := hf.hk; have hl := hf.hl
  have hk' := hg.hk; have hl' := hg.hl
  rw [h1, List.length_drop] at hk'
  rw [h2, List.length_drop] at hl'
  refine ⟨by omega, by omega, fun x y hx hy => ?_, hg.sm.trans hf.sm, hg.so.trans hf.so⟩
  show g (f (s.put x y)) = _
  rw [hf.eq x y hx hy, hg.eq _ _ (by rw [hf.me_hid]; exact hx.pull k) (by rw [hf.opp_hid]; exact hy.pull l),
    Hid.pull_pull, Hid.pull_pull]

theorem Blind.comp {f g : State → State} (hf : Blind f) (hg : Blind g) : Blind fun s => g (f s) := by
  intro s
  obtain ⟨k, l, h1⟩ := hf s
  obtain ⟨k', l', h2⟩ := hg (f s)
  exact ⟨_, _, h1.comp h2⟩

/-- 不碰手牌、牌库的操作 -/
theorem Blind.still {f : State → State} (h : ∀ s x y, f (s.put x y) = (f s).put x y)
    (hm : ∀ s, (f s).me.secrets.Sublist s.me.secrets) (ho : ∀ s, (f s).opp.secrets.Sublist s.opp.secrets) : Blind f :=
  fun s => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, fun x y _ _ => by rw [h, Hid.pull_zero, Hid.pull_zero], hm s, ho s⟩

theorem Blind.id : Blind fun s => s :=
  .still (fun _ _ _ => rfl) (fun _ => List.Sublist.refl _) fun _ => List.Sublist.refl _

/-- 参数从看得到的部分算出来 -/
theorem Blind.dep {α : Type} (a : State → α) (ha : ∀ s x y, a (s.put x y) = a s) {F : α → State → State}
    (h : ∀ a, Blind (F a)) : Blind fun s => F (a s) s := by
  intro s
  obtain ⟨k, l, hk, hl, e, h1, h2⟩ := h (a s) s
  exact ⟨k, l, hk, hl, fun x y hx hy => by show F (a (s.put x y)) _ = _; rw [ha]; exact e x y hx hy, h1, h2⟩

theorem Blind.foldl {α : Type} {g : State → α → State} (h : ∀ a, Blind (g · a)) :
    ∀ l : List α, Blind fun s => l.foldl g s
  | [] => .id
  | a :: l => (h a).comp (Blind.foldl h l)

theorem Blind.me {f : Player → Player} (h : PBlind f) : Blind fun s => { s with me := f s.me } := by
  intro s
  obtain ⟨k, hk, e, hs⟩ := h s.me
  exact ⟨k, 0, hk, Nat.zero_le _, fun x y hx _ => by
    show State.mk (f (s.me.put x)) (s.opp.put y) = _
    rw [e x hx, Hid.pull_zero]; rfl, hs, List.Sublist.refl _⟩

theorem Blind.opp {f : Player → Player} (h : PBlind f) : Blind fun s => { s with opp := f s.opp } := by
  intro s
  obtain ⟨k, hk, e, hs⟩ := h s.opp
  exact ⟨0, k, Nat.zero_le _, hk, fun x y _ hy => by
    show State.mk (s.me.put x) (f (s.opp.put y)) = _
    rw [e y hy, Hid.pull_zero]; rfl, List.Sublist.refl _, hs⟩

theorem Blind.both {f g : Player → Player} (hf : PBlind f) (hg : PBlind g) :
    Blind fun s => { me := f s.me, opp := g s.opp } :=
  (Blind.me hf).comp (Blind.opp hg)

theorem Blind.modify (side : Side) {f : Player → Player} (h : PBlind f) : Blind (·.modifyPlayer side f) := by
  cases side
  · exact .me h
  · exact .opp h

theorem Blind.swap {f : State → State} (h : Blind f) : Blind fun s => (f s.swap).swap := by
  intro s
  obtain ⟨k, l, hk, hl, e, h1, h2⟩ := h s.swap
  exact ⟨l, k, hl, hk, fun x y hx hy => by
    show (f (s.swap.put y x)).swap = _
    rw [e y x hy hx]; rfl, h2, h1⟩

/-- 只改场上随从的操作 -/
theorem PBlind.board (f : List Minion → List Minion) : PBlind fun p => { p with board := f p.board } :=
  .still (fun _ _ => rfl) fun _ => List.Sublist.refl _

/-- 改场上第 `i` 个随从 -/
theorem PBlind.at (f : Minion → Minion) (i : Nat) : PBlind fun p => { p with board := updateAt f p.board i } :=
  .board (updateAt f · i)

theorem State.dealDamage_blind (t : Target) (n : Nat) : Blind (·.dealDamage t n) := by
  cases t
  case hero side => exact .modify side (Player.damageHero_blind n)
  case minion side i => exact .modify side (.at _ i)

theorem State.hitTarget_blind (t : Target) (hits : List Hit) : Blind (·.hitTarget t hits) := by
  cases t
  case hero side => exact .modify side (Hit.onPlayerAll_blind hits)
  case minion side i => exact .modify side (.at _ i)

theorem State.hitGroup_blind (g : Group) (hits : List Hit) : Blind (·.hitGroup g hits) :=
  .both (Player.hitAll_blind _ _ _) (Player.hitAll_blind _ _ _)

/-- **效果 DSL 的每一个效果都不看手牌和牌库的内容** -/
theorem Effect.apply_blind : ∀ (e : Effect) (t : Option Target), Blind (e.apply t)
  | .target _ hits, t => by
    cases t
    · exact .id
    · exact State.hitTarget_blind _ hits
  | .all g hits, _ => State.hitGroup_blind g hits
  | .draw n, _ => .me (Player.drawN_blind n)
  | .gainArmor n, _ => .me (f := fun p => { p with hero := { p.hero with armor := p.hero.armor + n } })
      (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)
  | .summon n tk opp, _ => by
    cases opp
    · exact .me (Player.summonTokens_blind tk n)
    · exact .opp (Player.summonTokens_blind tk n)
  | .gainMana n, _ => .me (f := fun p => { p with bonus := p.bonus + n })
      (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)
  | .both e₁ e₂, t => (Effect.apply_blind e₁ t).comp (Effect.apply_blind e₂ t)

theorem Effect.applyAs_blind (side : Side) (e : Effect) : Blind (e.applyAs side) := by
  cases side
  · exact e.apply_blind none
  · exact (e.apply_blind none).swap

theorem Effect.applyOpt_blind (b : Option Effect) (t : Option Target) : Blind (Effect.applyOpt b t) := by
  cases b
  · exact .id
  · exact Effect.apply_blind _ t

/-! ### 触发器 -/

theorem State.react_blind (side : Side) (i : Nat) (r : Reaction) : Blind (·.react side i r) := by
  cases r
  case gain a h => exact .modify side (.at _ i)
  case gainTemp a => exact .modify side (.at _ i)
  case draw n => exact Effect.applyAs_blind side _
  case gainArmor n => exact Effect.applyAs_blind side _
  case hero mine hits => exact Effect.applyAs_blind side _
  case summon n t => exact Effect.applyAs_blind side _
  case area g hits => exact Effect.applyAs_blind side _

theorem State.reactN_blind (side : Side) (i : Nat) (r : Reaction) : ∀ k : Nat, Blind (·.reactN side i r k)
  | 0 => .id
  | k + 1 => (State.react_blind side i r).comp (State.reactN_blind side i r k)

theorem State.player_put (s : State) (x y : Hid) (side : Side) :
    ((s.put x y).player side).board = (s.player side).board := by cases side <;> rfl

theorem State.player_put_hero (s : State) (x y : Hid) (side : Side) :
    ((s.put x y).player side).hero = (s.player side).hero := by cases side <;> rfl

theorem State.fireAt_blind (side : Side) (ev : Event) (i : Nat) : Blind (·.fireAt side ev i) := by
  refine Blind.dep (fun s : State => (s.player side).board[i]?) (fun s x y => by rw [State.player_put])
    (F := fun o s => match o with
      | some m => match m.trigger with
        | some tr => if tr.event = ev ∧ 0 < m.hp then s.react side i tr.reaction else s
        | none => s
      | none => s) fun o => ?_
  cases o with
  | none => exact .id
  | some m =>
    simp only
    cases m.trigger with
    | none => exact .id
    | some tr =>
      simp only
      split
      · exact State.react_blind side i _
      · exact .id

theorem State.fireEventN_blind (side : Side) (ev : Event) (n : Nat) : Blind (·.fireEventN side ev n) :=
  Blind.foldl (g := fun x i => x.fireAt side ev i) (State.fireAt_blind side ev) _

theorem State.fireEvent_blind (side : Side) (ev : Event) : Blind (·.fireEvent side ev) :=
  Blind.dep (fun s => (s.player side).board.length) (fun s x y => by rw [State.player_put])
    (F := fun n s => s.fireEventN side ev n) (State.fireEventN_blind side ev)

theorem State.fireEventExcept_blind (side : Side) (ev : Event) (p n : Nat) : Blind (·.fireEventExcept side ev p n) :=
  Blind.foldl (g := fun x i => x.fireAt side ev i) (State.fireAt_blind side ev) _

/-- 计数类触发器：`o` 是原来的局面里这个位置上的随从 -/
def fireOpt (side : Side) (count : Minion → Event → Nat) (quiet : Bool) (i : Nat) (o : Option Minion) (s : State) : State :=
  match o with
  | some m =>
    match m.trigger with
    | some tr =>
      if tr.reaction.counted && (!quiet || tr.reaction.quiet) then s.reactN side i tr.reaction (count m tr.event)
      else s
    | none => s
  | none => s

theorem fireOpt_blind (side : Side) (count : Minion → Event → Nat) (quiet : Bool) (i : Nat) (o : Option Minion) :
    Blind (fireOpt side count quiet i o) := by
  cases o with
  | none => exact .id
  | some m =>
    unfold fireOpt
    simp only
    cases m.trigger with
    | none => exact .id
    | some tr =>
      simp only
      split
      · exact State.reactN_blind side i _ _
      · exact .id

theorem State.fireCountAt_eq (s₀ : State) (side : Side) (count : Minion → Event → Nat) (quiet : Bool) (s : State) (i : Nat) :
    s₀.fireCountAt side count quiet s i = fireOpt side count quiet i ((s₀.player side).board[i]?) s := rfl

/-- 双方计数类触发器的结算，只用到双方的场面 -/
def fireBoards (count : Side → Minion → Event → Nat) (quiet : Bool) (b : List Minion × List Minion) (s : State) : State :=
  (List.range b.2.length).foldl (fun x i => fireOpt .enemy (count .enemy) quiet i (b.2[i]?) x)
    ((List.range b.1.length).foldl (fun x i => fireOpt .friendly (count .friendly) quiet i (b.1[i]?) x) s)

theorem State.fireCounted_eq (s : State) (count : Side → Minion → Event → Nat) (quiet : Bool) :
    s.fireCounted count quiet = fireBoards count quiet (s.me.board, s.opp.board) s := rfl

theorem fireBoards_blind (count : Side → Minion → Event → Nat) (quiet : Bool) (b : List Minion × List Minion) :
    Blind (fireBoards count quiet b) :=
  (Blind.foldl (g := fun x i => fireOpt .friendly (count .friendly) quiet i (b.1[i]?) x)
    (fun i => fireOpt_blind _ _ _ i _) _).comp
  (Blind.foldl (g := fun x i => fireOpt .enemy (count .enemy) quiet i (b.2[i]?) x)
    (fun i => fireOpt_blind _ _ _ i _) _)

/-- 次数从看得到的部分算出来的计数类触发器 -/
theorem State.fireCounted_blind (count : State → Side → Minion → Event → Nat) (quiet : Bool)
    (hc : ∀ s x y, count (s.put x y) = count s) : Blind fun s => s.fireCounted (count s) quiet := by
  have := Blind.dep (fun s : State => (count s, (s.me.board, s.opp.board))) (fun s x y => by rw [hc]; rfl)
    (F := fun a s => fireBoards a.1 quiet a.2 s) (fun a => fireBoards_blind a.1 quiet a.2)
  exact this

theorem Player.clearDamage_blind : PBlind Player.clearDamage := .board _
theorem Player.clearFresh_blind : PBlind Player.clearFresh := .board _
theorem Player.clearHeal_blind : PBlind Player.clearHeal := .still (fun _ _ => rfl) fun _ => List.Sublist.refl _

theorem Blind.ite {c : State → Prop} [∀ s, Decidable (c s)] (hc : ∀ s x y, c (s.put x y) = c s) {f g : State → State}
    (hf : Blind f) (hg : Blind g) : Blind fun s => if c s then f s else g s := by
  intro s
  by_cases h : c s
  · obtain ⟨k, l, hk, hl, e, h1, h2⟩ := hf s
    refine ⟨k, l, hk, hl, fun x y hx hy => ?_, by simpa only [ite_eq_left h] using h1, by simpa only [ite_eq_left h] using h2⟩
    have h' : c (s.put x y) := by rw [hc]; exact h
    simp only [ite_eq_left h, ite_eq_left h']
    exact e x y hx hy
  · obtain ⟨k, l, hk, hl, e, h1, h2⟩ := hg s
    refine ⟨k, l, hk, hl, fun x y hx hy => ?_, by simpa only [ite_eq_right h] using h1, by simpa only [ite_eq_right h] using h2⟩
    have h' : ¬ c (s.put x y) := by rw [hc]; exact h
    simp only [ite_eq_right h, ite_eq_right h']
    exact e x y hx hy

theorem State.fireDamage_blind : Blind State.fireDamage :=
  Blind.ite (c := fun s => dmgCount s.me.board + dmgCount s.opp.board = 0) (fun _ _ _ => rfl) .id
    ((State.fireCounted_blind State.damageCount false fun s x y => by
        funext side m ev; cases ev <;> cases side <;> rfl).comp
      (Blind.both Player.clearDamage_blind Player.clearDamage_blind))

theorem State.fireHeal_blind : Blind State.fireHeal :=
  Blind.ite (c := fun s => s.characterHeals = 0) (fun _ _ _ => rfl) .id
    ((State.fireCounted_blind State.healCountFor true fun s x y => by
        funext side m ev; cases ev <;> rfl).comp
      (Blind.both Player.clearHeal_blind Player.clearHeal_blind))

theorem State.fireSummon_blind : Blind State.fireSummon :=
  Blind.ite (c := fun s => freshCount s.me.board + freshCount s.opp.board = 0) (fun _ _ _ => rfl) .id
    ((State.fireCounted_blind State.summonCountFor true fun s x y => by
        funext side m ev; cases ev <;> cases side <;> rfl).comp
      (Blind.both Player.clearFresh_blind Player.clearFresh_blind))

theorem State.firePending_blind : Blind State.firePending :=
  (State.fireDamage_blind.comp State.fireHeal_blind).comp State.fireSummon_blind

theorem State.fireDeaths_blind (nm no : Nat) : Blind (·.fireDeaths nm no) :=
  State.fireCounted_blind (fun _ => State.deathCountFor nm no) true fun _ _ _ => rfl

/-! ### 死亡结算 -/

theorem State.fireDeathrattle_blind (side : Side) (m : Minion) : Blind (·.fireDeathrattle side m) := by
  unfold State.fireDeathrattle
  cases m.deathrattle with
  | none => exact .id
  | some e => exact Effect.applyAs_blind side e

theorem State.fireAll_blind (side : Side) : ∀ l : List Minion, Blind (·.fireAll side l)
  | [] => .id
  | m :: ms => (State.fireDeathrattle_blind side m).comp (State.fireAll_blind side ms)

theorem State.rebornAll_blind (side : Side) (l : List Minion) : Blind (·.rebornAll side l) :=
  .modify side (PBlind.foldl (g := Player.rebornOne) Player.rebornOne_blind l)

theorem Player.removeDead_blind : PBlind Player.removeDead := .board _

theorem State.deathRound_blind : Blind State.deathRound := by
  refine Blind.dep (fun s : State => (s.me.board.filter Minion.isDead, s.opp.board.filter Minion.isDead)) (fun _ _ _ => rfl)
    (F := fun d s => (((((({ me := s.me.removeDead, opp := s.opp.removeDead } : State).fireDeaths d.1.length d.2.length
    ).fireAll .friendly d.1).fireAll .enemy d.2).rebornAll .friendly d.1).rebornAll .enemy d.2).firePending) fun d => ?_
  exact (((((Blind.both Player.removeDead_blind Player.removeDead_blind).comp (State.fireDeaths_blind _ _)).comp
    (State.fireAll_blind _ _)).comp (State.fireAll_blind _ _)).comp (State.rebornAll_blind _ _)).comp
    (State.rebornAll_blind _ _) |>.comp State.firePending_blind

theorem State.resolveDeaths_blind : ∀ n : Nat, Blind (State.resolveDeaths n)
  | 0 => .id
  | n + 1 => Blind.ite (c := fun s => s.hasDead = true) (fun _ _ _ => rfl)
      (State.deathRound_blind.comp (State.resolveDeaths_blind n)) .id

theorem State.cleanup_blind : Blind State.cleanup :=
  Blind.dep State.deathMeasure (fun _ _ _ => rfl) (F := State.resolveDeaths) State.resolveDeaths_blind

theorem State.settle_blind : Blind State.settle := State.firePending_blind.comp State.cleanup_blind

/-! ### 奥秘 -/

/-- 同时带着攻击目标的操作 -/
def Blind2 (f : State × Target → State × Target) : Prop :=
  ∀ s d, ∃ k l, Moves (fun s => (f (s, d)).1) s k l ∧
    ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid → (f (s.put x y, d)).2 = (f (s, d)).2

theorem Blind2.comp {f g : State × Target → State × Target} (hf : Blind2 f) (hg : Blind2 g) :
    Blind2 fun p => g (f p) := by
  intro s d
  obtain ⟨k, l, h1, t1⟩ := hf s d
  obtain ⟨k', l', h2, t2⟩ := hg (f (s, d)).1 (f (s, d)).2
  have key : ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid →
      f (s.put x y, d) = ((f (s, d)).1.put (x.pull k) (y.pull l), (f (s, d)).2) := fun x y hx hy =>
    Prod.ext (h1.eq x y hx hy) (t1 x y hx hy)
  have lk : ∀ x : Hid, x.Like s.me.hid → (x.pull k).Like (f (s, d)).1.me.hid := fun x hx => by
    rw [h1.me_hid]; exact hx.pull k
  have ll : ∀ y : Hid, y.Like s.opp.hid → (y.pull l).Like (f (s, d)).1.opp.hid := fun y hy => by
    rw [h1.opp_hid]; exact hy.pull l
  have hk := h1.hk; have hl := h1.hl
  have hk' := h2.hk; have hl' := h2.hl
  rw [show (f (s, d)).1.me.deck = s.me.deck.drop k from congrArg Hid.deck h1.me_hid, List.length_drop] at hk'
  rw [show (f (s, d)).1.opp.deck = s.opp.deck.drop l from congrArg Hid.deck h1.opp_hid, List.length_drop] at hl'
  refine ⟨k + k', l + l', ⟨by omega, by omega, fun x y hx hy => ?_, h2.sm.trans h1.sm, h2.so.trans h1.so⟩, fun x y hx hy => ?_⟩
  · show (g (f (s.put x y, d))).1 = _
    rw [key x y hx hy, h2.eq _ _ (lk x hx) (ll y hy), Hid.pull_pull, Hid.pull_pull]
  · show (g (f (s.put x y, d))).2 = _
    rw [key x y hx hy, t2 _ _ (lk x hx) (ll y hy)]

theorem Blind2.foldl {α : Type} {g : State × Target → α → State × Target} (h : ∀ a, Blind2 (g · a)) :
    ∀ l : List α, Blind2 fun p => l.foldl g p
  | [] => fun s _ => ⟨0, 0, (Blind.id s).elim fun _ h => h.elim fun _ _ =>
      ⟨Nat.zero_le _, Nat.zero_le _, fun x y _ _ => by simp, List.Sublist.refl _, List.Sublist.refl _⟩, fun _ _ _ _ => rfl⟩
  | a :: l => (h a).comp (Blind2.foldl h l)

theorem State.destroy_blind (t : Target) : Blind (·.destroy t) := by
  cases t
  case hero side => exact .id
  case minion side i => exact .modify side (.at _ i)

/-- 奥秘效果的局面部分 -/
theorem State.secretEffect_blind (a : SecretAction) (it : Option Target) (d : Target) :
    Blind fun s => (s.secretEffect a it d).1 := by
  cases a
  case redirect tk => exact .opp (Player.summonToken_blind tk)
  case destroyIt => cases it with
    | none => exact .id
    | some t => exact State.destroy_blind t
  case damageIt n =>
    cases it with
    | none => exact .id
    | some t =>
      exact Blind.dep (fun s : State => n + s.opp.spellDamage) (fun _ _ _ => rfl)
        (F := fun k s => s.dealDamage t k) (State.dealDamage_blind t)
  case effect e =>
    exact Blind.dep (fun s : State => s.opp.spellDamage) (fun _ _ _ => rfl)
      (F := fun k s => (e.boost k).applyAs .enemy s) fun k => Effect.applyAs_blind _ _
  case counter => exact .id
  case preventFatal => exact .id

/-- 奥秘效果的攻击目标部分 -/
theorem State.secretEffect_target (s : State) (a : SecretAction) (it : Option Target) (d : Target) (x y : Hid) :
    ((s.put x y).secretEffect a it d).2 = (s.secretEffect a it d).2 := by
  cases a <;> cases it <;> rfl

theorem PBlind.eraseSecret (x : Secret) : PBlind fun p => { p with secrets := p.secrets.erase x } :=
  .still (fun _ _ => rfl) fun _ => List.erase_sublist

theorem State.springSecret_blind (x : Secret) (it : Option Target) :
    Blind2 fun p => p.1.springSecret x it p.2 := by
  intro s d
  obtain ⟨k, l, h⟩ := ((Blind.opp (PBlind.eraseSecret x)).comp (State.secretEffect_blind x.action it d)) s
  exact ⟨k, l, h, fun a b _ _ => State.secretEffect_target { s with opp := { s.opp with secrets := s.opp.secrets.erase x } } _ _ _ a b⟩

theorem Target.alive_put (t : Target) (s : State) (x y : Hid) : t.alive (s.put x y) = t.alive s := by
  rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem State.secretReady_put (s : State) (x : Secret) (it : Option Target) (a b : Hid) :
    (s.put a b).secretReady x it = s.secretReady x it := by
  unfold State.secretReady
  simp only [Target.alive_put]
  rfl

theorem Blind2.ite {c : State × Target → Prop} [∀ p, Decidable (c p)]
    (hc : ∀ s d x y, c (s.put x y, d) = c (s, d)) {f : State × Target → State × Target} (hf : Blind2 f) :
    Blind2 fun p => if c p then f p else p := by
  intro s d
  by_cases h : c (s, d)
  · obtain ⟨k, l, ⟨hk, hl, e, h1, h2⟩, t⟩ := hf s d
    refine ⟨k, l, ⟨hk, hl, fun x y hx hy => ?_, by simpa only [ite_eq_left h] using h1, by simpa only [ite_eq_left h] using h2⟩,
      fun x y hx hy => ?_⟩
    · have h' : c (s.put x y, d) := by rw [hc]; exact h
      simp only [ite_eq_left h, ite_eq_left h']; exact e x y hx hy
    · have h' : c (s.put x y, d) := by rw [hc]; exact h
      simp only [ite_eq_left h, ite_eq_left h']; exact t x y hx hy
  · refine ⟨0, 0, ⟨Nat.zero_le _, Nat.zero_le _, fun x y hx hy => ?_, by simp only [ite_eq_right h]; exact List.Sublist.refl _,
      by simp only [ite_eq_right h]; exact List.Sublist.refl _⟩, fun x y hx hy => ?_⟩
    · have h' : ¬ c (s.put x y, d) := by rw [hc]; exact h
      simp only [ite_eq_right h, ite_eq_right h', Hid.pull_zero]
    · have h' : ¬ c (s.put x y, d) := by rw [hc]; exact h
      simp only [ite_eq_right h, ite_eq_right h']

theorem State.fireSecrets_blind (f : Secret → Bool) (it : Option Target) :
    Blind2 fun p => p.1.fireSecrets f it p.2 := by
  intro s d
  have h := Blind2.foldl (g := fun (acc : State × Target) x =>
    if acc.1.opp.secrets.contains x && acc.1.secretReady x it then acc.1.springSecret x it acc.2 else acc)
    (fun x => Blind2.ite (fun s d a b => by
      show ((s.opp.secrets.contains x && (s.put a b).secretReady x it) = true) = _
      rw [State.secretReady_put]) (State.springSecret_blind x it)) (s.opp.secrets.filter f) s d
  obtain ⟨k, l, ⟨hk, hl, e, h1, h2⟩, t⟩ := h
  exact ⟨k, l, ⟨hk, hl, e, h1, h2⟩, t⟩

theorem State.fireSecretsOn_blind (tr : SecretTrigger) (it : Option Target) : Blind (·.fireSecretsOn tr it) := by
  intro s
  obtain ⟨k, l, h, _⟩ := State.fireSecrets_blind (fun x => x.trigger == tr) it s (.hero .enemy)
  exact ⟨k, l, h⟩

theorem State.attackSecrets_blind (a d : Target) (b : Bool) (s : State) : ∃ k l,
    Moves (fun s => (s.attackSecrets a d b).1) s k l ∧
    ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid → ((s.put x y).attackSecrets a d b).2 = (s.attackSecrets a d b).2 :=
  State.fireSecrets_blind (fun x => x.trigger.onAttack b d) (some a) s d

theorem State.beforeSpell_blind : Blind State.beforeSpell :=
  (State.fireSecretsOn_blind .spellCast none).comp (State.fireEvent_blind .friendly .castSpell)

theorem State.afterSpell_blind : Blind State.afterSpell :=
  (State.fireSecretsOn_blind .afterSpell none).comp (State.fireEvent_blind .friendly .afterSpell)

theorem State.counterspell_put (s : State) (x y : Hid) :
    (s.put x y).counterspell = s.counterspell.map (·.put x y) := by
  unfold State.counterspell
  simp only [State.put_opp, Player.put]
  split <;> rfl

theorem State.counterspell_secrets {s t : State} (h : s.counterspell = some t) :
    t.me = s.me ∧ t.opp.hid = s.opp.hid ∧ t.opp.secrets.Sublist s.opp.secrets := by
  unfold State.counterspell at h
  split at h
  · cases h; exact ⟨rfl, rfl, List.erase_sublist⟩
  · cases h

/-- 施放法术：法术本身的效果不看手牌和牌库的内容，整个过程也不看 -/
theorem State.cast_blind {body : State → State} (hb : Blind body) : Blind (·.cast body) := by
  intro s
  cases hc : s.counterspell with
  | some t =>
    refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, fun x y _ _ => ?_, ?_, ?_⟩
    · unfold State.cast
      rw [State.counterspell_put, hc]; simp
    · unfold State.cast; rw [hc]; rw [(State.counterspell_secrets hc).1]; exact List.Sublist.refl _
    · unfold State.cast; rw [hc]; exact (State.counterspell_secrets hc).2.2
  | none =>
    obtain ⟨k, l, hk, hl, e, h1, h2⟩ := ((State.beforeSpell_blind.comp hb).comp State.afterSpell_blind) s
    refine ⟨k, l, hk, hl, fun x y hx hy => ?_, ?_, ?_⟩
    · unfold State.cast
      rw [State.counterspell_put, hc]
      exact e x y hx hy
    · unfold State.cast; rw [hc]; exact h1
    · unfold State.cast; rw [hc]; exact h2

/-! ### 武器、出牌、攻击、英雄技能 -/

theorem State.destroyWeapon_blind : Blind State.destroyWeapon := by
  refine Blind.dep (fun s : State => s.me.weapon) (fun _ _ _ => rfl)
    (F := fun o s => match o with
      | some w => Effect.applyOpt w.deathrattle none { s with me := { s.me with weapon := none } }
      | none => s) fun o => ?_
  cases o with
  | none => exact .id
  | some w =>
    exact (Blind.me (f := fun p => { p with weapon := none }) (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)).comp
      (Effect.applyOpt_blind _ _)

theorem State.equip_blind (w : Weapon) : Blind (·.equip w) :=
  State.destroyWeapon_blind.comp
    (Blind.me (f := fun p => { p with weapon := some w }) (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _))

theorem State.owe_blind (n : Nat) : Blind (·.owe n) :=
  .me (f := fun p => { p with overload := p.overload + n }) (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)

theorem State.summonAt_blind (p : Nat) (m : Minion) : Blind (·.summonAt p m) :=
  .me (f := fun q => { q with board := q.board.take p ++ m :: q.board.drop p })
    (.board fun b => b.take p ++ m :: b.drop p)

/-- 打出一张牌（不是奥秘）的结算 -/
theorem State.resolveCard_blind (name : String) (k : CardKind) (hk : ∀ x, k ≠ .secret x) (t : Option Target) (ov p : Nat) :
    Blind (·.resolveCard name k t ov p) := by
  cases k
  case spell e =>
    exact Blind.dep (fun s : State => s.me.spellDamage) (fun _ _ _ => rfl)
      (F := fun n s => s.cast fun x => ((e.boost n).apply t x).owe ov)
      fun n => State.cast_blind ((Effect.apply_blind _ t).comp (State.owe_blind ov))
  case minion spec =>
    exact Blind.dep (fun s : State => s.me.board.length) (fun _ _ _ => rfl)
      (F := fun n s => (((Effect.applyOpt spec.battlecry (t.map (Target.shift p)) (s.summonAt p (Minion.ofSpec name spec))
        ).fireSecretsOn .minionPlayed (some (.minion .friendly p))
        ).fireEventExcept .friendly .played p n).owe ov)
      fun n => (((State.summonAt_blind p _).comp (Effect.applyOpt_blind _ _)).comp (State.fireSecretsOn_blind _ _)).comp
        (State.fireEventExcept_blind _ _ _ _) |>.comp (State.owe_blind ov)
  case weapon spec =>
    exact ((Effect.applyOpt_blind _ _).comp (State.equip_blind _)).comp (State.owe_blind ov)
  case secret x => exact absurd rfl (hk x)
  case randomSpell r => exact .id
  case combo b c => exact .id
  case choose a b => exact .id

theorem State.afterPlay_blind : Blind State.afterPlay :=
  Blind.ite (c := fun s => s.me.cardsPlayed = 3) (fun _ _ _ => rfl) (State.fireSecretsOn_blind _ _) .id

theorem State.strikeMinion_blind (side : Side) (i n : Nat) (p : Bool) : Blind (·.strikeMinion side i n p) :=
  .modify side (.at _ i)

theorem State.lifesteal_blind (side : Side) (has : Bool) (n : Nat) : Blind (·.lifesteal side has n) := by
  cases has
  · exact .id
  · exact .modify side (f := fun p => { p with hero := p.hero.heal n })
      (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)

theorem State.combat_blind (m : Minion) (ai : Nat) (d : Target) : Blind (·.combat m ai d) := by
  have hero : Blind fun s => (s.dealDamage (.hero .enemy) m.atk).lifesteal .friendly m.lifesteal m.atk :=
    (State.dealDamage_blind _ _).comp (State.lifesteal_blind _ _ _)
  cases d
  case hero side => cases side <;> exact hero
  case minion side j =>
    cases side
    · exact hero
    · have h := Blind.dep (fun s : State => (s.opp.board[j]?).map (s.opp.boosted j)) (fun _ _ _ => rfl)
        (F := fun o s => match o with
          | none => s
          | some e => ((((s.strikeMinion .enemy j m.atk m.poisonous).strikeMinion .friendly ai e.atk e.poisonous
              ).lifesteal .friendly m.lifesteal (e.damageDealt m.atk)
              ).lifesteal .enemy e.lifesteal (m.damageDealt e.atk)))
        (fun o => by
          cases o with
          | none => exact .id
          | some e => exact (((State.strikeMinion_blind _ _ _ _).comp (State.strikeMinion_blind _ _ _ _)).comp
              (State.lifesteal_blind _ _ _)).comp (State.lifesteal_blind _ _ _))
      rw [show (fun s : State => s.combat m ai (.minion .enemy j)) = _ from ?_]
      · exact h
      · funext s
        cases hb : s.opp.board[j]? <;> simp [State.combat, hb]

theorem State.markAttacked_blind (i : Nat) : Blind (·.markAttacked i) :=
  .me (.at (fun m : Minion => { m with attacks := m.attacks + 1, stealth := false }) i)

/-- 攻击的后半段：奥秘触发完（攻击目标是 `d`）以后 -/
def State.strikeBack (m : Minion) (ai : Nat) (d : Target) (s : State) : State :=
  let s₁ := s.firePending
  if (Target.minion .friendly ai).alive s₁ then
    let s₂ := s₁.fireAt .friendly .attacks ai
    if d.alive s₂ then s₂.combat (s₂.me.boosted ai ((s₂.me.board[ai]?).getD m)) ai d else s₂
  else s₁

theorem State.strikeBack_blind (m : Minion) (ai : Nat) (d : Target) : Blind (State.strikeBack m ai d) := by
  have h2 : Blind fun s₂ : State => if d.alive s₂ then s₂.combat (s₂.me.boosted ai ((s₂.me.board[ai]?).getD m)) ai d else s₂ :=
    Blind.ite (c := fun s => d.alive s = true) (fun s x y => by rw [Target.alive_put])
      (Blind.dep (fun s : State => s.me.boosted ai ((s.me.board[ai]?).getD m)) (fun _ _ _ => rfl)
        (F := fun m s => s.combat m ai d) fun m => State.combat_blind m ai d) .id
  have h1 : Blind fun s₁ : State => if (Target.minion .friendly ai).alive s₁ then
      (let s₂ := s₁.fireAt .friendly .attacks ai
       if d.alive s₂ then s₂.combat (s₂.me.boosted ai ((s₂.me.board[ai]?).getD m)) ai d else s₂) else s₁ :=
    Blind.ite (c := fun s => (Target.minion .friendly ai).alive s = true) (fun s x y => by rw [Target.alive_put])
      ((State.fireAt_blind _ _ _).comp h2) .id
  exact State.firePending_blind.comp h1

/-- 先做 `f`（会给出攻击目标），再按这个目标做 `F` -/
theorem Blind.target {f : State → State × Target} {F : Target → State → State}
    (hf : ∀ s, ∃ k l, Moves (fun s => (f s).1) s k l ∧
      ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid → (f (s.put x y)).2 = (f s).2)
    (hF : ∀ d, Blind (F d)) : Blind fun s => F (f s).2 (f s).1 := by
  intro s
  obtain ⟨k, l, h1, t⟩ := hf s
  obtain ⟨k', l', h2⟩ := hF (f s).2 (f s).1
  have hc := Moves.comp (f := fun s => (f s).1) (g := F (f s).2) h1 h2
  exact ⟨_, _, hc.hk, hc.hl, fun x y hx hy => by
    show F (f (s.put x y)).2 _ = _
    rw [t x y hx hy]; exact hc.eq x y hx hy, hc.sm, hc.so⟩

theorem State.doAttack_eq (s : State) (m : Minion) (ai : Nat) (d : Target) :
    s.doAttack m ai d = State.strikeBack m ai ((s.markAttacked ai).attackSecrets (.minion .friendly ai) d true).2
      ((s.markAttacked ai).attackSecrets (.minion .friendly ai) d true).1 := by
  simp only [State.doAttack, State.strikeBack]

theorem State.doAttack_blind (m : Minion) (ai : Nat) (d : Target) : Blind (·.doAttack m ai d) := by
  have h := Blind.target (f := fun s => s.attackSecrets (.minion .friendly ai) d true)
    (F := fun d s => State.strikeBack m ai d s) (State.attackSecrets_blind _ _ _) (State.strikeBack_blind m ai)
  have h2 := (State.markAttacked_blind ai).comp h
  simpa only [State.doAttack_eq] using h2

theorem State.heroCombat_blind (d : Target) : Blind (·.heroCombat d) := by
  have hero : Blind fun s => (s.dealDamage (.hero .enemy) s.me.heroAtk).lifesteal .friendly
      (s.me.weaponHas Weapon.lifesteal) s.me.heroAtk :=
    Blind.dep (fun s : State => (s.me.heroAtk, s.me.weaponHas Weapon.lifesteal)) (fun _ _ _ => rfl)
      (F := fun a s => (s.dealDamage (.hero .enemy) a.1).lifesteal .friendly a.2 a.1)
      fun a => (State.dealDamage_blind _ _).comp (State.lifesteal_blind _ _ _)
  cases d
  case hero side => cases side <;> exact hero
  case minion side j =>
    cases side
    · exact hero
    · have h := Blind.dep (fun s : State => ((s.opp.board[j]?).map (s.opp.boosted j), s.me.heroAtk,
          (s.me.weaponHas Weapon.immuneAttacking || s.me.hero.immune), s.me.weaponHas Weapon.poisonous,
          s.me.weaponHas Weapon.lifesteal)) (fun _ _ _ => rfl)
        (F := fun a s => match a.1 with
          | none => s
          | some e =>
            ((((s.strikeMinion .enemy j a.2.1 a.2.2.2.1).dealDamage (.hero .friendly) (if a.2.2.1 then 0 else e.atk)
              ).lifesteal .friendly a.2.2.2.2 (e.damageDealt a.2.1)
              ).lifesteal .enemy e.lifesteal (if a.2.2.1 then 0 else e.atk)))
        (fun a => by
          obtain ⟨o, a, b, c, e⟩ := a
          cases o with
          | none => exact .id
          | some m => exact (((State.strikeMinion_blind _ _ _ _).comp (State.dealDamage_blind _ _)).comp
              (State.lifesteal_blind _ _ _)).comp (State.lifesteal_blind _ _ _))
      rw [show (fun s : State => s.heroCombat (.minion .enemy j)) = _ from ?_]
      · exact h
      · funext s
        cases hb : s.opp.board[j]? <;> simp [State.heroCombat, hb]

theorem State.wearWeapon_blind : Blind State.wearWeapon := by
  refine Blind.dep (fun s : State => s.me.weapon) (fun _ _ _ => rfl)
    (F := fun o s => match o with
      | some w => if w.durability ≤ 1 then s.destroyWeapon
          else { s with me := { s.me with weapon := some { w with durability := w.durability - 1 } } }
      | none => s) fun o => ?_
  cases o with
  | none => exact .id
  | some w =>
    simp only
    split
    · exact State.destroyWeapon_blind
    · exact .me (f := fun p => { p with weapon := some { w with durability := w.durability - 1 } })
        (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)

/-- 英雄攻击的后半段：奥秘触发完（攻击目标是 `d`）以后 -/
def State.heroStrike (d : Target) (s : State) : State :=
  let s₁ := s.firePending
  if (Target.hero .friendly).alive s₁ && d.alive s₁ then
    ((s₁.heroCombat d).wearWeapon).fireEvent .friendly .heroAttacks
  else s₁

theorem State.heroStrike_blind (d : Target) : Blind (State.heroStrike d) := by
  have h1 : Blind fun s₁ : State => if (Target.hero .friendly).alive s₁ && d.alive s₁ then
      ((s₁.heroCombat d).wearWeapon).fireEvent .friendly .heroAttacks else s₁ :=
    Blind.ite (c := fun s => ((Target.hero .friendly).alive s && d.alive s) = true)
      (fun s x y => by rw [Target.alive_put, Target.alive_put])
      (((State.heroCombat_blind d).comp State.wearWeapon_blind).comp (State.fireEvent_blind _ _)) .id
  exact State.firePending_blind.comp h1

theorem State.doHeroAttack_blind (d : Target) : Blind (·.doHeroAttack d) :=
  Blind.target (f := fun s => s.attackSecrets (.hero .friendly) d false) (F := State.heroStrike)
    (State.attackSecrets_blind _ _ _) State.heroStrike_blind

theorem State.markHeroAttacked_blind : Blind State.markHeroAttacked :=
  .me (f := fun p => { p with heroAttacks := p.heroAttacks + 1 }) (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)

theorem State.useHeroPower_blind (hp : HeroPower) (t : Option Target) : Blind (·.useHeroPower hp t) := by
  have h1 : Blind fun s : State => { s with me := { s.me.pay hp.cost with heroPowerUsed := true } } :=
    .me (f := fun p => { p.pay hp.cost with heroPowerUsed := true }) (.still (fun _ _ => rfl) fun _ => List.Sublist.refl _)
  have h2 : Blind fun s : State => match hp.equip with
      | some w => s.equip w
      | none => s := by
    cases hp.equip with
    | none => exact .id
    | some w => exact State.equip_blind w
  exact (h1.comp h2).comp (Effect.applyOpt_blind _ _)

theorem State.finishTurn_blind : Blind State.finishTurn :=
  Blind.ite (c := fun s => s.gameOver = true) (fun _ _ _ => rfl) .id
    ((State.fireEvent_blind _ _).comp State.settle_blind)

/-! ## 合不合法也不看牌的内容 -/

theorem Cond.holds_put (c : Cond) (s : State) (x y : Hid) (t : Target) : c.holds (s.put x y) t = c.holds s t := by
  rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Scope.accepts_put (s : State) (x y : Hid) (t : Target) : ∀ sc : Scope, sc.accepts (s.put x y) t = sc.accepts s t
  | .such b c => by simp only [Scope.accepts, Scope.accepts_put s x y t b, Cond.holds_put]
  | .character => rfl
  | .enemyCharacter => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  | .minion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> rfl
  | .friendlyMinion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  | .enemyMinion => by rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Effect.accepts_put (s : State) (x y : Hid) (t : Target) : ∀ e : Effect, e.accepts (s.put x y) t = e.accepts s t
  | .target sc _ => Scope.accepts_put s x y t sc
  | .both e₁ e₂ => by simp only [Effect.accepts, Effect.accepts_put s x y t e₁, Effect.accepts_put s x y t e₂]
  | .all _ _ | .draw _ | .gainArmor _ | .summon _ _ _ | .gainMana _ => rfl

theorem Target.selectable_put (t : Target) (s : State) (x y : Hid) (b : Bool) :
    t.selectable (s.put x y) b = t.selectable s b := by
  rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl

theorem Effect.validTargets_put (e : Effect) (b : Bool) (s : State) (x y : Hid) :
    e.validTargets b (s.put x y) = e.validTargets b s := by
  unfold Effect.validTargets
  simp only [Effect.accepts_put, Target.selectable_put]
  rfl

theorem Effect.targetOk_put (e : Effect) (b : Bool) (s : State) (x y : Hid) (t : Option Target) :
    e.targetOk b (s.put x y) t = e.targetOk b s t := by
  cases t <;> simp only [Effect.targetOk, Effect.validTargets_put]

theorem Effect.battlecryOk_put (b : Option Effect) (s : State) (x y : Hid) (t : Option Target) :
    Effect.battlecryOk b (s.put x y) t = Effect.battlecryOk b s t := by
  cases b
  · rfl
  · exact Effect.targetOk_put _ _ _ _ _ _

theorem State.canPlayAs_put (s : State) (x y : Hid) (hx : x.dormant = s.me.dormant) (c : Card) (t : Option Target)
    (ch : Bool) : (s.put x y).canPlayAs c t ch = s.canPlayAs c t ch := by
  have h1 : (s.put x y).kindOf c ch = s.kindOf c ch := rfl
  have h2 : (s.put x y).me.costOf c = s.me.costOf c := rfl
  have h3 : (s.put x y).me.avail = s.me.avail := rfl
  unfold State.canPlayAs
  rw [h1, h2, h3]
  congr 1
  cases s.kindOf c ch with
  | spell e => exact Effect.targetOk_put _ _ _ _ _ _
  | minion spec => simp only [Effect.battlecryOk_put]; rfl
  | weapon spec => simp only [Effect.battlecryOk_put]
  | secret z => simp only [Player.canAddSecret, State.put_me, Player.put, hx]
  | _ => rfl

/-! ## 一步 -/

/-- 后面再接上几个还没生效的奥秘 -/
def Hid.add (e : List Secret) (x : Hid) : Hid := { x with dormant := x.dormant ++ e }

@[simp] theorem Hid.add_nil (x : Hid) : x.add [] = x := by simp [Hid.add]

theorem Hid.add_pull (e : List Secret) (k : Nat) (x : Hid) : (x.add e).pull k = (x.pull k).add e := rfl

/-- 和 `Moves` 一样，只是我方可能多放了奥秘 `e`（打出奥秘牌） -/
structure Acts (f : State → State) (s : State) (k l : Nat) (e : List Secret) : Prop where
  hk : k ≤ s.me.deck.length
  hl : l ≤ s.opp.deck.length
  eq : ∀ x y : Hid, x.Like s.me.hid → y.Like s.opp.hid → f (s.put x y) = (f s).put ((x.pull k).add e) (y.pull l)
  sm : (f s).me.secrets.Sublist s.me.secrets
  so : (f s).opp.secrets.Sublist s.opp.secrets

theorem Moves.acts {f : State → State} {s : State} {k l : Nat} (h : Moves f s k l) : Acts f s k l [] :=
  ⟨h.hk, h.hl, fun x y hx hy => by rw [Hid.add_nil]; exact h.eq x y hx hy, h.sm, h.so⟩

theorem Acts.me_hid {f : State → State} {s : State} {k l : Nat} {e : List Secret} (h : Acts f s k l e) :
    (f s).me.hid = (s.me.hid.pull k).add e := by
  have := h.eq s.me.hid s.opp.hid (Hid.Like.refl _) (Hid.Like.refl _)
  rw [State.put_hid] at this
  rw [this]; rfl

theorem Acts.opp_hid {f : State → State} {s : State} {k l : Nat} {e : List Secret} (h : Acts f s k l e) :
    (f s).opp.hid = s.opp.hid.pull l := by
  have := h.eq s.me.hid s.opp.hid (Hid.Like.refl _) (Hid.Like.refl _)
  rw [State.put_hid] at this
  rw [this]; rfl

theorem Acts.comp {f g : State → State} {s : State} {k l : Nat} {e : List Secret} (hf : Acts f s k l e)
    (hg : Blind g) : ∃ k l, Acts (fun s => g (f s)) s k l e := by
  obtain ⟨k', l', h2⟩ := hg (f s)
  have h1 : (f s).me.deck = s.me.deck.drop k := congrArg Hid.deck hf.me_hid
  have h3 : (f s).opp.deck = s.opp.deck.drop l := congrArg Hid.deck hf.opp_hid
  have hk := hf.hk; have hl := hf.hl
  have hk' := h2.hk; have hl' := h2.hl
  rw [h1, List.length_drop] at hk'
  rw [h3, List.length_drop] at hl'
  refine ⟨k + k', l + l', by omega, by omega, fun x y hx hy => ?_, h2.sm.trans hf.sm, h2.so.trans hf.so⟩
  show g (f (s.put x y)) = _
  rw [hf.eq x y hx hy, h2.eq _ _ (by rw [hf.me_hid]; exact hx.pull k) (by rw [hf.opp_hid]; exact hy.pull l),
    Hid.add_pull, Hid.pull_pull, Hid.pull_pull]

/-- 打出一张奥秘牌的结算：没被反制就多一个还没生效的奥秘 -/
theorem State.resolveSecret_acts (name : String) (z : Secret) (t : Option Target) (ov p : Nat) (s : State) :
    ∃ k l e, Acts (·.resolveCard name (.secret z) t ov p) s k l e ∧ (e = [] ∨ e = [z]) := by
  cases hc : s.counterspell with
  | some u =>
    refine ⟨0, 0, [], ⟨Nat.zero_le _, Nat.zero_le _, fun x y _ _ => ?_, ?_, ?_⟩, .inl rfl⟩
    · simp only [State.resolveCard, State.cast, State.counterspell_put, hc, Option.map_some, Hid.pull_zero, Hid.add_nil]
    · simp only [State.resolveCard, State.cast, hc, (State.counterspell_secrets hc).1]; exact List.Sublist.refl _
    · simp only [State.resolveCard, State.cast, hc]; exact (State.counterspell_secrets hc).2.2
  | none =>
    obtain ⟨k, l, h1⟩ := State.beforeSpell_blind s
    have h2 : Acts (fun s => ({ s.beforeSpell with me := { s.beforeSpell.me with
        dormant := s.beforeSpell.me.dormant ++ [z] } } : State)) s k l [z] := by
      refine ⟨h1.hk, h1.hl, fun x y hx hy => ?_, h1.sm, h1.so⟩
      show ({ (s.put x y).beforeSpell with me := _ } : State) = _
      rw [h1.eq x y hx hy]; rfl
    obtain ⟨k', l', h3⟩ := h2.comp ((State.owe_blind ov).comp State.afterSpell_blind)
    refine ⟨k', l', [z], ⟨h3.hk, h3.hl, fun x y hx hy => ?_, ?_, ?_⟩, .inr rfl⟩
    · simp only [State.resolveCard, State.cast, State.counterspell_put, hc, Option.map_none]
      exact h3.eq x y hx hy
    · simp only [State.resolveCard, State.cast, hc]; exact h3.sm
    · simp only [State.resolveCard, State.cast, hc]; exact h3.so

/-- 做动作 `a` 以后，手牌里去掉打出的那张 -/
def Action.handAfter (a : Action) (hand : List Card) : List Card :=
  match a with
  | .play i _ _ _ => hand.eraseIdx i
  | _ => hand

/-- 一步（合法时）从 `s` 到 `t`，看不到的部分变成什么样：我方抽了 `k` 张、多放了奥秘 `e`，对手抽了 `l` 张 -/
structure StepHid (s : State) (a : Action) (t : State) (k l : Nat) (e : List Secret) : Prop where
  hk : k ≤ s.me.deck.length
  hl : l ≤ s.opp.deck.length
  me : t.me.hid = (Hid.mk (a.handAfter s.me.hand) s.me.deck (s.me.dormant ++ e) s.me.secretBelief).pull k
  opp : t.opp.hid = s.opp.hid.pull l
  sm : t.me.secrets.Sublist s.me.secrets
  so : t.opp.secrets.Sublist s.opp.secrets
  secret : e = [] ∨ ∃ i tg ch sl c z, a = .play i tg ch sl ∧ s.me.hand[i]? = some c ∧ s.kindOf c ch = .secret z ∧ e = [z]

/-- 动作 `a` 结算以前，换掉看不到的部分（我方的手牌不换） -/
def State.redo (s : State) (dk : List Card) (b : Option (List (List Secret))) (y : Hid) : State :=
  s.put ⟨s.me.hand, dk, s.me.dormant, b⟩ y

theorem State.wellFormed_redo (s : State) (dk : List Card) (b : Option (List (List Secret))) (y : Hid) (a : Action) :
    (s.redo dk b y).wellFormed a = s.wellFormed a := by
  have hv : ∀ t : Target, t.valid (s.redo dk b y) = t.valid s := fun t => by
    rcases t with ⟨side⟩ | ⟨side, i⟩ <;> cases side <;> rfl
  cases a <;> simp only [State.wellFormed, hv] <;> rfl

/-- `f` 是这个动作的结算（从已经付了费用、打出的牌离开手牌的局面 `u` 开始） -/
theorem StepHid.of_acts {s u : State} {a : Action} {f : State → State} {k l : Nat} {e : List Secret}
    (h : Acts f u k l e) (hm : u.me.hid = Hid.mk (a.handAfter s.me.hand) s.me.deck s.me.dormant s.me.secretBelief)
    (ho : u.opp.hid = s.opp.hid) (h1 : u.me.secrets = s.me.secrets) (h2 : u.opp.secrets = s.opp.secrets)
    (he : e = [] ∨ ∃ i tg ch sl c z, a = .play i tg ch sl ∧ s.me.hand[i]? = some c ∧ s.kindOf c ch = .secret z ∧ e = [z]) :
    StepHid s a (f u) k l e := by
  have hd : u.me.deck = s.me.deck := congrArg Hid.deck hm
  have hd' : u.opp.deck = s.opp.deck := congrArg Hid.deck ho
  exact ⟨hd ▸ h.hk, hd' ▸ h.hl, by rw [h.me_hid, hm]; rfl, by rw [h.opp_hid, ho], h1 ▸ h.sm, h2 ▸ h.so, he⟩

/-- 动作 `a` 在换掉看不到的部分以后还是同一回事：要么都不合法，要么结果只差看不到的部分 -/
def StepAlike (s : State) (a : Action) : Prop :=
  (s.step a = none ∧ ∀ dk b y, dk.length = s.me.deck.length → y.Like s.opp.hid → (s.redo dk b y).step a = none) ∨
  ∃ t k l e, s.step a = some t ∧ StepHid s a t k l e ∧
    ∀ dk b y, dk.length = s.me.deck.length → y.Like s.opp.hid → (s.redo dk b y).step a =
      some (t.put ((Hid.mk (a.handAfter s.me.hand) dk (s.me.dormant ++ e) b).pull k) (y.pull l))

theorem State.step_eq {s : State} {a : Action} (hg : ¬ (s.gameOver || !s.wellFormed a) = true) :
    s.step a = (s.stepCore a).map State.settle := by unfold State.step; rw [ite_eq_right hg]

theorem State.step_redo_eq {s : State} {a : Action} (hg : ¬ (s.gameOver || !s.wellFormed a) = true)
    (dk : List Card) (b : Option (List (List Secret))) (y : Hid) :
    (s.redo dk b y).step a = ((s.redo dk b y).stepCore a).map State.settle := by
  unfold State.step
  rw [State.wellFormed_redo, show (s.redo dk b y).gameOver = s.gameOver from rfl, ite_eq_right hg]

/-- 不出牌的动作：合法条件是 `ok`，结算是 `f` -/
theorem StepAlike.of_blind {s : State} {a : Action} (hg : ¬ (s.gameOver || !s.wellFormed a) = true)
    (hh : a.handAfter s.me.hand = s.me.hand) (ok : State → Bool) (f : State → State) (hf : Blind f)
    (ho : ∀ x y, ok (s.put x y) = ok s) (h1 : s.stepCore a = if ok s = true then some (f s) else none)
    (h2 : ∀ dk b y, (s.redo dk b y).stepCore a = if ok (s.redo dk b y) = true then some (f (s.redo dk b y)) else none) :
    StepAlike s a := by
  by_cases hok : ok s = true
  · obtain ⟨k, l, h⟩ := (hf.comp State.settle_blind) s
    refine .inr ⟨(f s).settle, k, l, [], ?_,
      StepHid.of_acts (u := s) (f := fun s => (f s).settle) h.acts (by rw [hh]; rfl) rfl rfl rfl (.inl rfl),
      fun dk b y hd hy => ?_⟩
    · rw [State.step_eq hg, h1, ite_eq_left hok]; rfl
    · rw [State.step_redo_eq hg, h2, ite_eq_left (by unfold State.redo; rw [ho]; exact hok), hh, List.append_nil]
      exact congrArg some (h.eq _ _ ⟨rfl, hd⟩ hy)
  · refine .inl ⟨by rw [State.step_eq hg, h1, ite_eq_right hok]; rfl, fun dk b y _ _ => ?_⟩
    rw [State.step_redo_eq hg, h2, ite_eq_right (by unfold State.redo; rw [ho]; exact hok)]; rfl

theorem State.attackOk_put (s : State) (x y : Hid) (m : Minion) (d : Target) :
    (s.put x y).attackOk m d = s.attackOk m d := by
  rcases d with ⟨side⟩ | ⟨side, j⟩ <;> cases side <;> rfl

theorem State.heroAttackOk_put (s : State) (x y : Hid) (d : Target) :
    (s.put x y).heroAttackOk d = s.heroAttackOk d := by
  rcases d with ⟨side⟩ | ⟨side, j⟩ <;> cases side <;> rfl

theorem State.heroPowerOk_put (s : State) (x y : Hid) (hp : HeroPower) (t : Option Target) :
    (s.put x y).heroPowerOk hp t = s.heroPowerOk hp t := by
  unfold State.heroPowerOk
  cases hp.effect with
  | none => rfl
  | some e => simp only [Effect.targetOk_put]; rfl

theorem State.step_attack_alike {s : State} {i : Nat} {d : Target}
    (hg : ¬ (s.gameOver || !s.wellFormed (.attack i d)) = true) : StepAlike s (.attack i d) := by
  cases hb : s.me.board[i]? with
  | none =>
    refine .of_blind hg rfl (fun _ => false) (fun s => s) .id (fun _ _ => rfl) ?_ fun dk b y => ?_
    · simp [State.stepCore, State.attack, hb]
    · have : (s.redo dk b y).me.board[i]? = none := hb
      simp [State.stepCore, State.attack, this]
  | some m =>
    refine .of_blind hg rfl (fun s => s.attackOk (s.me.boosted i m) d) (·.doAttack m i d) (State.doAttack_blind m i d)
      (fun x y => State.attackOk_put s x y _ d) ?_ fun dk b y => ?_
    · simp only [State.stepCore, State.attack, hb]
    · have : (s.redo dk b y).me.board[i]? = some m := hb
      simp only [State.stepCore, State.attack, this]

theorem State.step_heroAttack_alike {s : State} {d : Target}
    (hg : ¬ (s.gameOver || !s.wellFormed (.heroAttack d)) = true) : StepAlike s (.heroAttack d) := by
  have hf := State.markHeroAttacked_blind.comp (State.doHeroAttack_blind d)
  refine .of_blind hg rfl (fun s => s.heroAttackOk d) _ hf (fun x y => State.heroAttackOk_put s x y d) ?_ fun _ _ _ => ?_
  all_goals simp only [State.stepCore, State.heroAttack]

theorem State.step_heroPower_alike {s : State} {t : Option Target}
    (hg : ¬ (s.gameOver || !s.wellFormed (.heroPower t)) = true) : StepAlike s (.heroPower t) := by
  cases hb : s.me.heroPower with
  | none =>
    refine .of_blind hg rfl (fun _ => false) (fun s => s) .id (fun _ _ => rfl) ?_ fun dk b y => ?_
    · simp [State.stepCore, State.heroPower, hb]
    · have : (s.redo dk b y).me.heroPower = none := hb
      simp [State.stepCore, State.heroPower, this]
  | some hp =>
    refine .of_blind hg rfl (fun s => s.heroPowerOk hp t) (·.useHeroPower hp t) (State.useHeroPower_blind hp t)
      (fun x y => State.heroPowerOk_put s x y hp t) ?_ fun dk b y => ?_
    · simp only [State.stepCore, State.heroPower, hb]
    · have : (s.redo dk b y).me.heroPower = some hp := hb
      simp only [State.stepCore, State.heroPower, this]

/-- 打出一张牌的整个结算（从已经付了费用、牌离开手牌的局面开始） -/
def State.playOut (name : String) (k : CardKind) (t : Option Target) (ov p : Nat) (u : State) : State :=
  (u.resolveCard name k t ov p).afterPlay.settle

theorem State.playOut_acts (name : String) (kd : CardKind) (t : Option Target) (ov p : Nat) (u : State) :
    ∃ k l e, Acts (State.playOut name kd t ov p) u k l e ∧ (e = [] ∨ ∃ z, kd = .secret z ∧ e = [z]) := by
  have ht := State.afterPlay_blind.comp State.settle_blind
  by_cases hk : ∃ z, kd = .secret z
  · obtain ⟨z, rfl⟩ := hk
    obtain ⟨k, l, e, h1, h2⟩ := State.resolveSecret_acts name z t ov p u
    obtain ⟨k', l', h3⟩ := h1.comp ht
    exact ⟨k', l', e, h3, h2.imp_right fun h => ⟨z, rfl, h⟩⟩
  · obtain ⟨k, l, h1⟩ := ((State.resolveCard_blind name kd (fun z hz => hk ⟨z, hz⟩) t ov p).comp ht) u
    exact ⟨k, l, [], h1.acts, .inl rfl⟩

theorem State.step_play_alike {s : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (hg : ¬ (s.gameOver || !s.wellFormed (.play i t ch sl)) = true) : StepAlike s (.play i t ch sl) := by
  cases hc : s.me.hand[i]? with
  | none =>
    refine .inl ⟨by rw [State.step_eq hg]; simp [State.stepCore, State.play, hc], fun dk b y _ _ => ?_⟩
    have : (s.redo dk b y).me.hand[i]? = none := hc
    rw [State.step_redo_eq hg]; simp [State.stepCore, State.play, this]
  | some c =>
    have hc' : ∀ dk b y, (s.redo dk b y).me.hand[i]? = some c := fun _ _ _ => hc
    have hok : ∀ dk b y, ((s.redo dk b y).canPlay c t ch && (s.redo dk b y).slotOk ((s.redo dk b y).kindOf c ch) sl) =
        (s.canPlay c t ch && s.slotOk (s.kindOf c ch) sl) := fun dk b y => by
      unfold State.canPlay State.redo
      rw [State.canPlayAs_put s _ _ rfl]; rfl
    by_cases h : (s.canPlay c t ch && s.slotOk (s.kindOf c ch) sl) = true
    · obtain ⟨k, l, e, hA, he⟩ := State.playOut_acts c.name (s.kindOf c ch) t c.overload (s.slotPos sl) (s.spend i c)
      have he' : e = [] ∨ ∃ i' tg ch' sl' c' z, Action.play i t ch sl = .play i' tg ch' sl' ∧
          s.me.hand[i']? = some c' ∧ s.kindOf c' ch' = .secret z ∧ e = [z] :=
        he.imp_right fun ⟨z, hz, h⟩ => ⟨i, t, ch, sl, c, z, rfl, hc, hz, h⟩
      refine .inr ⟨State.playOut c.name (s.kindOf c ch) t c.overload (s.slotPos sl) (s.spend i c), k, l, e, ?_,
        StepHid.of_acts hA rfl rfl rfl rfl he', fun dk b y hd hy => ?_⟩
      · rw [State.step_eq hg]; simp only [State.stepCore, State.play, hc, h, ite_true, Option.map_some, State.playOut]
      · have h3 := hA.eq ⟨s.me.hand.eraseIdx i, dk, s.me.dormant, b⟩ y ⟨rfl, hd⟩ hy
        have h4 : (s.redo dk b y).spend i c = (s.spend i c).put ⟨s.me.hand.eraseIdx i, dk, s.me.dormant, b⟩ y := rfl
        have h5 : (s.redo dk b y).kindOf c ch = s.kindOf c ch := rfl
        have h6 : (s.redo dk b y).slotPos sl = s.slotPos sl := rfl
        rw [State.step_redo_eq hg]
        simp only [State.stepCore, State.play, hc', hok, h, ite_true, Option.map_some]
        rw [h4, h5, h6]
        exact congrArg some h3
    · refine .inl ⟨by rw [State.step_eq hg]; simp [State.stepCore, State.play, hc, h], fun dk b y _ _ => ?_⟩
      rw [State.step_redo_eq hg]; simp [State.stepCore, State.play, hc', hok, h]

/-- **一步只看得到的部分**：把对手的手牌、牌库（`y`）和自己的牌库（`dk`）换成别的，只要张数一样，
动作 `a` 合不合法不变；合法时结果也不变，除了看不到的部分换成从新的牌库里抽了同样多张的样子 -/
theorem State.step_alike (s : State) (a : Action) : StepAlike s a := by
  by_cases hg : (s.gameOver || !s.wellFormed a) = true
  · refine .inl ⟨by unfold State.step; rw [ite_eq_left hg], fun dk b y _ _ => ?_⟩
    unfold State.step
    rw [State.wellFormed_redo, show (s.redo dk b y).gameOver = s.gameOver from rfl, ite_eq_left hg]
  · cases a with
    | play i t ch sl => exact State.step_play_alike hg
    | attack i d => exact State.step_attack_alike hg
    | heroAttack d => exact State.step_heroAttack_alike hg
    | heroPower t => exact State.step_heroPower_alike hg

end Hearthstone

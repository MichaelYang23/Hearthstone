import YuGiOh.TurnBound

/-!
# 游戏王：规则定理

`Rules.lean` 把规则写成了一个可执行的函数 `State.step`。这个文件证明这个函数确实满足游戏王规则书里的
那些「一句话规则」。这些定理不是对某几个局面测试出来的，而是对**所有**局面、**所有**动作序列成立：

* **通常召唤每回合最多一次**（`State.run_normalSummons_le_one`）：任何合法的动作序列里，
  通常召唤和盖放加起来最多一次；这回合已经通常召唤过的话，一次也没有。
* **解放的数量**（`State.summon_tributes`）：通常召唤或盖放一只 `L` 星怪兽，送去墓地的解放怪兽
  正好是 `tributesFor L` 只（4 星以下 0 只，5～6 星 1 只，7 星以上 2 只），之后自己场上的怪兽数是
  原来的数目减去解放的数目再加 1。
* **先攻的第一个回合不能战斗**（`State.firstTurn_no_attack`）：任何合法的动作序列里都没有攻击。
* **怪兽区最多 5 只**（`State.run_monsters_le`）：一开始双方都不超过 5 只的话，怎么打都不会超过。
* **卡不会凭空出现或消失**（`State.run_cards`）：双方手卡、卡组、场上、墓地的卡的总数不变。
* **战斗伤害**：攻击守备表示的怪兽，没有贯穿就不给对方造成战斗伤害（`State.battle_defense_no_damage`），
  有贯穿时造成攻击力超过守备力的数值（`State.battle_piercing_damage`）；
  攻击表示的怪兽之间，攻击力高的一方破坏对方并造成差值的伤害（`State.battle_attack_damage`）；
  对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击（`State.direct_attack_cond`）。
-/

namespace YuGiOh

/-! ## 列表小引理 -/

theorem length_updateAt {α : Type} (f : α → α) : ∀ (l : List α) (i : Nat),
    (updateAt f l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by simp [updateAt, length_updateAt f xs n]

theorem length_pickIdxs_add_dropIdxs {α : Type} (idxs : List Nat) : ∀ (l : List α) (base : Nat),
    (pickIdxs idxs l base).length + (dropIdxs idxs l base).length = l.length
  | [], _ => rfl
  | _ :: xs, b => by
    have := length_pickIdxs_add_dropIdxs idxs xs (b + 1)
    simp only [pickIdxs, dropIdxs]
    split <;> simp <;> omega

theorem pickIdxs_nil {α : Type} : ∀ (l : List α) (b : Nat), pickIdxs [] l b = []
  | [], _ => rfl
  | _ :: xs, b => by simp [pickIdxs, pickIdxs_nil xs]

/-- 编号已经小于当前位置的元素不会再被选到 -/
theorem pickIdxs_cons_lt {α : Type} (t : Nat) (rest : List Nat) : ∀ (l : List α) (b : Nat),
    t < b → pickIdxs (t :: rest) l b = pickIdxs rest l b
  | [], _, _ => rfl
  | _ :: xs, b, h => by
    have ih := pickIdxs_cons_lt t rest xs (b + 1) (by omega)
    have hne : b ≠ t := by omega
    simp [pickIdxs, ih, hne]

theorem strictlyIncreasing_cons : ∀ {t : Nat} {rest : List Nat},
    strictlyIncreasing (t :: rest) = true → strictlyIncreasing rest = true ∧ ∀ u ∈ rest, t < u
  | _, [], _ => ⟨rfl, by simp⟩
  | t, u :: rest, h => by
    simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := strictlyIncreasing_cons h.2
    refine ⟨h.2, ?_⟩
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h.1
    · have := h2 v hv
      omega

/-- 编号严格递增、都在范围里时，正好选出 `ts.length` 个元素 -/
theorem length_pickIdxs {α : Type} : ∀ (l : List α) (ts : List Nat) (b : Nat),
    strictlyIncreasing ts = true → (∀ t ∈ ts, b ≤ t ∧ t < b + l.length) →
    (pickIdxs ts l b).length = ts.length
  | [], [], _, _, _ => rfl
  | [], t :: _, _, _, h => by
    have := h t (by simp)
    simp at this
    omega
  | _ :: xs, [], b, _, _ => by simp [pickIdxs, pickIdxs_nil]
  | _ :: xs, t :: rest, b, hs, h => by
    obtain ⟨hs', hlt⟩ := strictlyIncreasing_cons hs
    have ht := h t (by simp)
    by_cases htb : t = b
    · subst htb
      have h1 : pickIdxs (t :: rest) xs (t + 1) = pickIdxs rest xs (t + 1) :=
        pickIdxs_cons_lt t rest xs (t + 1) (by omega)
      have ih := length_pickIdxs xs rest (t + 1) hs' (fun u hu => by
        have := hlt u hu
        have := h u (by simp [hu])
        simp only [List.length_cons] at this
        omega)
      simp [pickIdxs, h1, ih]
    · have hb : b ∉ t :: rest := by
        intro hm
        simp only [List.mem_cons] at hm
        rcases hm with h1 | h1
        · omega
        · have := hlt b h1
          omega
      have ih := length_pickIdxs xs (t :: rest) (b + 1) hs (fun u hu => by
        have := h u hu
        simp only [List.mem_cons] at hu
        simp only [List.length_cons] at this
        rcases hu with rfl | hu
        · omega
        · have := hlt u hu
          omega)
      simp [pickIdxs, hb, ih]

theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have := length_filter_add_not p xs
    cases h : p x <;> simp [h] <;> omega

theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact hi
  · simp [List.getElem?_eq_none hi] at h

/-! ## 卡的总数 -/

def Player.cards (p : Player) : Nat :=
  p.hand.length + p.deck.length + p.monsters.length + p.grave.length

/-- 双方手卡、卡组、场上、墓地的卡的总数 -/
def State.cards (s : State) : Nat := s.me.cards + s.opp.cards

/-! ## 基本操作改变了什么 -/

section
variable (s : State) (side : Side) (f : Player → Player) (ms : List Monster) (i : Nat)

@[simp] theorem State.modifyPlayer_phase : (s.modifyPlayer side f).phase = s.phase := by
  cases side <;> rfl
@[simp] theorem State.modifyPlayer_firstTurn : (s.modifyPlayer side f).firstTurn = s.firstTurn := by
  cases side <;> rfl
@[simp] theorem State.modifyPlayer_mine_me : (s.modifyPlayer .mine f).me = f s.me := rfl
@[simp] theorem State.modifyPlayer_mine_opp : (s.modifyPlayer .mine f).opp = s.opp := rfl
@[simp] theorem State.modifyPlayer_opp_me : (s.modifyPlayer .opp f).me = s.me := rfl
@[simp] theorem State.modifyPlayer_opp_opp : (s.modifyPlayer .opp f).opp = f s.opp := rfl

@[simp] theorem State.toGrave_phase : (s.toGrave side ms).phase = s.phase := by cases side <;> rfl
@[simp] theorem State.toGrave_firstTurn : (s.toGrave side ms).firstTurn = s.firstTurn := by
  cases side <;> rfl
@[simp] theorem State.toGrave_me_lp : (s.toGrave side ms).me.lp = s.me.lp := by cases side <;> rfl
@[simp] theorem State.toGrave_opp_lp : (s.toGrave side ms).opp.lp = s.opp.lp := by cases side <;> rfl
@[simp] theorem State.toGrave_me_hand : (s.toGrave side ms).me.hand = s.me.hand := by
  cases side <;> rfl
@[simp] theorem State.toGrave_opp_hand : (s.toGrave side ms).opp.hand = s.opp.hand := by
  cases side <;> rfl
@[simp] theorem State.toGrave_me_deck : (s.toGrave side ms).me.deck = s.me.deck := by
  cases side <;> rfl
@[simp] theorem State.toGrave_opp_deck : (s.toGrave side ms).opp.deck = s.opp.deck := by
  cases side <;> rfl
@[simp] theorem State.toGrave_me_monsters : (s.toGrave side ms).me.monsters = s.me.monsters := by
  cases side <;> rfl
@[simp] theorem State.toGrave_opp_monsters :
    (s.toGrave side ms).opp.monsters = s.opp.monsters := by
  cases side <;> rfl
@[simp] theorem State.toGrave_me_normalSummoned :
    (s.toGrave side ms).me.normalSummoned = s.me.normalSummoned := by
  cases side <;> rfl

/-- 送去墓地的怪兽变成墓地里的卡，总数不变 -/
theorem State.toGrave_graves :
    (s.toGrave side ms).me.grave.length + (s.toGrave side ms).opp.grave.length =
      s.me.grave.length + s.opp.grave.length + ms.length := by
  have := length_filter_add_not (fun m : Monster => m.foreign) ms
  cases side <;> simp [State.toGrave, State.modifyPlayer, Side.other] <;> omega

theorem State.toGrave_cards : (s.toGrave side ms).cards = s.cards + ms.length := by
  have := State.toGrave_graves s side ms
  simp only [State.cards, Player.cards, State.toGrave_me_hand, State.toGrave_opp_hand,
    State.toGrave_me_deck, State.toGrave_opp_deck, State.toGrave_me_monsters,
    State.toGrave_opp_monsters]
  omega

@[simp] theorem State.destroyAt_phase : (s.destroyAt side i).phase = s.phase := by
  unfold State.destroyAt; split <;> simp
@[simp] theorem State.destroyAt_firstTurn : (s.destroyAt side i).firstTurn = s.firstTurn := by
  unfold State.destroyAt; split <;> simp
@[simp] theorem State.destroyAt_me_lp : (s.destroyAt side i).me.lp = s.me.lp := by
  unfold State.destroyAt; split <;> cases side <;> simp
@[simp] theorem State.destroyAt_opp_lp : (s.destroyAt side i).opp.lp = s.opp.lp := by
  unfold State.destroyAt; split <;> cases side <;> simp
@[simp] theorem State.destroyAt_me_normalSummoned :
    (s.destroyAt side i).me.normalSummoned = s.me.normalSummoned := by
  unfold State.destroyAt; split <;> cases side <;> simp

theorem State.destroyAt_me_len : (s.destroyAt side i).me.monsters.length ≤ s.me.monsters.length := by
  unfold State.destroyAt; split
  · exact Nat.le_refl _
  · cases side <;> simp [List.length_eraseIdx] <;> split <;> omega

theorem State.destroyAt_opp_len :
    (s.destroyAt side i).opp.monsters.length ≤ s.opp.monsters.length := by
  unfold State.destroyAt; split
  · exact Nat.le_refl _
  · cases side <;> simp [List.length_eraseIdx] <;> split <;> omega

theorem State.destroyAt_cards : (s.destroyAt side i).cards = s.cards := by
  unfold State.destroyAt; split
  · rfl
  · rename_i m hm
    have hi := lt_of_getElem? hm
    rw [State.toGrave_cards]
    cases side <;> simp only [State.player] at hi <;>
      simp [State.cards, Player.cards, List.length_eraseIdx, hi] <;> omega

@[simp] theorem State.destroyAll_phase : (s.destroyAll side).phase = s.phase := by
  simp [State.destroyAll]
@[simp] theorem State.destroyAll_firstTurn : (s.destroyAll side).firstTurn = s.firstTurn := by
  simp [State.destroyAll]
@[simp] theorem State.destroyAll_me_lp : (s.destroyAll side).me.lp = s.me.lp := by
  cases side <;> simp [State.destroyAll]
@[simp] theorem State.destroyAll_opp_lp : (s.destroyAll side).opp.lp = s.opp.lp := by
  cases side <;> simp [State.destroyAll]
@[simp] theorem State.destroyAll_me_normalSummoned :
    (s.destroyAll side).me.normalSummoned = s.me.normalSummoned := by
  cases side <;> simp [State.destroyAll]

theorem State.destroyAll_me_len : (s.destroyAll side).me.monsters.length ≤ s.me.monsters.length := by
  cases side <;> simp [State.destroyAll]

theorem State.destroyAll_opp_len :
    (s.destroyAll side).opp.monsters.length ≤ s.opp.monsters.length := by
  cases side <;> simp [State.destroyAll]

theorem State.destroyAll_cards : (s.destroyAll side).cards = s.cards := by
  unfold State.destroyAll
  rw [State.toGrave_cards]
  cases side <;> simp [State.cards, Player.cards, State.player] <;> omega

end

/-! ## 效果处理和战斗改变了什么 -/

section
variable (s : State)

/-- 效果处理不改变阶段、是不是先攻第一回合、这回合有没有通常召唤过 -/
theorem State.resolve_frame (e : Effect) (t : Option Target) :
    (s.resolve e t).phase = s.phase ∧ (s.resolve e t).firstTurn = s.firstTurn ∧
      (s.resolve e t).me.normalSummoned = s.me.normalSummoned := by
  cases e with
  | draw n => simp [State.resolve]
  | gainLP n => simp [State.resolve]
  | damage a b => simp [State.resolve, Player.damage]
  | destroyMonsters mine opp => cases mine <;> cases opp <;> simp [State.resolve]
  | pump n =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve]
  | toFaceDown =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve]
  | toAttack =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve]
  | reborn =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩
    · simp [State.resolve]
    · simp [State.resolve]
    · simp only [State.resolve]
      split
      · split <;> cases side <;> simp
      · simp

end

@[simp] theorem Player.cards_damage (p : Player) (n : Nat) : (p.damage n).cards = p.cards := rfl

@[simp] theorem State.cards_damageOpp (t : State) (n : Nat) :
    ({ t with opp := t.opp.damage n } : State).cards = t.cards := rfl

@[simp] theorem State.cards_damageMe (t : State) (n : Nat) :
    ({ t with me := t.me.damage n } : State).cards = t.cards := rfl

@[simp] theorem State.cards_updateMonster (t : State) (side : Side) (g : Monster → Monster) (k : Nat) :
    (t.modifyPlayer side fun p => { p with monsters := updateAt g p.monsters k }).cards = t.cards := by
  cases side <;> simp [State.cards, Player.cards, length_updateAt]

theorem State.destroyAt_me_len_le {t : State} {side : Side} {k n : Nat}
    (h : t.me.monsters.length ≤ n) : (t.destroyAt side k).me.monsters.length ≤ n :=
  Nat.le_trans (State.destroyAt_me_len t side k) h

theorem State.destroyAt_opp_len_le {t : State} {side : Side} {k n : Nat}
    (h : t.opp.monsters.length ≤ n) : (t.destroyAt side k).opp.monsters.length ≤ n :=
  Nat.le_trans (State.destroyAt_opp_len t side k) h

theorem State.destroyAll_me_len_le {t : State} {side : Side} {n : Nat}
    (h : t.me.monsters.length ≤ n) : (t.destroyAll side).me.monsters.length ≤ n :=
  Nat.le_trans (State.destroyAll_me_len t side) h

theorem State.destroyAll_opp_len_le {t : State} {side : Side} {n : Nat}
    (h : t.opp.monsters.length ≤ n) : (t.destroyAll side).opp.monsters.length ≤ n :=
  Nat.le_trans (State.destroyAll_opp_len t side) h

section
variable (s : State)

theorem State.resolve_cards (e : Effect) (t : Option Target) : (s.resolve e t).cards = s.cards := by
  cases e with
  | draw n =>
    simp only [State.resolve, State.cards, Player.cards, State.modifyPlayer_mine_me,
      State.modifyPlayer_mine_opp, List.length_append, List.length_take, List.length_drop]
    omega
  | gainLP n => rfl
  | damage a b => rfl
  | destroyMonsters mine opp =>
    cases mine <;> cases opp <;> simp [State.resolve, State.destroyAll_cards]
  | pump n =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> simp [State.resolve]
  | toFaceDown =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> simp [State.resolve]
  | toAttack =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> simp [State.resolve]
  | reborn =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩
    · rfl
    · rfl
    · simp only [State.resolve]
      split
      · rename_i c hc
        have hi := lt_of_getElem? hc
        split
        · cases side <;> simp only [State.player] at hi <;>
            simp [State.cards, Player.cards, List.length_eraseIdx, hi] <;> omega
        · rfl
      · rfl

/-- 效果处理不会让对方场上的怪兽变多 -/
theorem State.resolve_opp_len (e : Effect) (t : Option Target) :
    (s.resolve e t).opp.monsters.length ≤ s.opp.monsters.length := by
  cases e with
  | draw n => simp [State.resolve]
  | gainLP n => simp [State.resolve]
  | damage a b => simp [State.resolve, Player.damage]
  | destroyMonsters mine opp =>
    cases mine <;> cases opp <;> simp only [State.resolve, Bool.false_eq_true, ↓reduceIte] <;>
      repeat' first
        | apply State.destroyAll_opp_len_le
        | exact Nat.le_refl _
  | pump n =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve, length_updateAt]
  | toFaceDown =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve, length_updateAt]
  | toAttack =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simp [State.resolve, length_updateAt]
  | reborn =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩
    · simp [State.resolve]
    · simp [State.resolve]
    · simp only [State.resolve]
      split
      · split <;> cases side <;> simp
      · simp

/-- 能发动的效果处理之后，自己场上的怪兽也不超过 5 只（死者苏生的发动条件保证了有空位） -/
theorem State.resolve_me_len (e : Effect) (t : Option Target) (hok : s.targetOk e t = true)
    (h : s.me.monsters.length ≤ maxMonsters) :
    (s.resolve e t).me.monsters.length ≤ maxMonsters := by
  cases e with
  | draw n => simpa [State.resolve] using h
  | gainLP n => simpa [State.resolve] using h
  | damage a b => simpa [State.resolve, Player.damage] using h
  | destroyMonsters mine opp =>
    cases mine <;> cases opp <;> simp only [State.resolve, Bool.false_eq_true, ↓reduceIte] <;>
      repeat' first
        | apply State.destroyAll_me_len_le
        | exact h
  | pump n =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simpa [State.resolve, length_updateAt] using h
  | toFaceDown =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simpa [State.resolve, length_updateAt] using h
  | toAttack =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩ <;> try cases side
    all_goals simpa [State.resolve, length_updateAt] using h
  | reborn =>
    rcases t with _ | ⟨side, i⟩ | ⟨side, i⟩
    · simpa [State.resolve] using h
    · simpa [State.resolve] using h
    · simp only [State.targetOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [State.resolve]
      split
      · split
        · cases side <;> simp <;> omega
        · exact h
      · exact h

/-- 战斗不改变阶段、是不是先攻第一回合、这回合有没有通常召唤过 -/
theorem State.battle_frame (i j : Nat) (a d : Monster) :
    (s.battle i j a d).phase = s.phase ∧ (s.battle i j a d).firstTurn = s.firstTurn ∧
      (s.battle i j a d).me.normalSummoned = s.me.normalSummoned := by
  unfold State.battle
  split <;> (repeat' split) <;> simp [Player.damage]

theorem State.battle_cards (i j : Nat) (a d : Monster) : (s.battle i j a d).cards = s.cards := by
  unfold State.battle
  split <;> (repeat' split) <;>
    simp only [State.cards_damageOpp, State.cards_damageMe, State.cards_updateMonster,
      State.destroyAt_cards]

theorem State.battle_me_len (i j : Nat) (a d : Monster) :
    (s.battle i j a d).me.monsters.length ≤ s.me.monsters.length := by
  unfold State.battle
  split <;> (repeat' split) <;> (try simp only [Player.damage]) <;>
    first
      | simp
      | (apply State.destroyAt_me_len_le; simp)
      | (apply State.destroyAt_me_len_le; apply State.destroyAt_me_len_le; simp)

theorem State.battle_opp_len (i j : Nat) (a d : Monster) :
    (s.battle i j a d).opp.monsters.length ≤ s.opp.monsters.length := by
  unfold State.battle
  split <;> (repeat' split) <;> (try simp only [Player.damage]) <;>
    first
      | simp [length_updateAt]
      | (apply State.destroyAt_opp_len_le; simp [length_updateAt])
      | (apply State.destroyAt_opp_len_le; apply State.destroyAt_opp_len_le; simp)

end

/-! ## 每种动作的结果 -/

theorem State.normalSummon_inv {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    ∃ c spec, s.isMain = true ∧ s.me.normalSummoned = false ∧ s.me.hand[i]? = some c ∧
      c.kind = .monster spec ∧ s.tributeOk spec.level ts = true ∧
      x = ((s.modifyPlayer .mine fun p =>
              { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                       normalSummoned := true }).toGrave .mine (pickIdxs ts s.me.monsters)).modifyPlayer
            .mine fun p =>
              { p with monsters := p.monsters ++ [{ name := c.name, spec, pos, summoned := true }] } := by
  unfold State.normalSummon at h
  split at h
  · rename_i hmain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmain
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · rename_i hok
          simp only [Option.some.injEq] at h
          exact ⟨c, spec, hmain.1, hmain.2, rfl, hk, hok, h.symm⟩
        · contradiction
  · contradiction

theorem State.activate_inv {s x : State} {i : Nat} {t : Option Target}
    (h : s.activate i t = some x) :
    ∃ c quick e, s.me.hand[i]? = some c ∧ c.kind = .spell quick e ∧ s.targetOk e t = true ∧
      x = ((s.modifyPlayer .mine fun p => { p with hand := p.hand.eraseIdx i }).resolve e t).modifyPlayer
            .mine fun p => { p with grave := p.grave ++ [c] } := by
  unfold State.activate at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    cases hk : c.kind with
    | monster _ => simp [hk] at h
    | spell quick e =>
      simp only [hk] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        simp only [Option.some.injEq] at h
        exact ⟨c, quick, e, rfl, hk, hok.2, h.symm⟩
      · contradiction

theorem State.changePosition_inv {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    ∃ m, s.me.monsters[i]? = some m ∧
      x = s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt (fun m => { m with pos := m.pos.flip, posChanged := true })
                   p.monsters i } := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      exact ⟨m, rfl, h.symm⟩
    · contradiction

/-- 攻击宣言时，攻击的怪兽的攻击次数加一 -/
def State.countAttack (s : State) (i : Nat) : State :=
  s.modifyPlayer .mine fun p =>
    { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }

theorem State.attack_inv {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    s.phase = .battle ∧ ∃ a, s.me.monsters[i]? = some a ∧ a.pos = .attack ∧
      a.attacks < a.spec.maxAttacks ∧
      ((t = none ∧ (s.opp.monsters.isEmpty || a.spec.directAttack) = true ∧
          x = { s.countAttack i with opp := (s.countAttack i).opp.damage a.atk }) ∨
       (∃ j d, t = some j ∧ s.opp.monsters[j]? = some d ∧ x = (s.countAttack i).battle i j a d)) := by
  unfold State.attack at h
  split at h
  · rename_i hph
    simp only [beq_iff_eq] at hph
    refine ⟨hph, ?_⟩
    cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        refine ⟨a, rfl, hok.1, hok.2, ?_⟩
        cases t with
        | none =>
          simp only at h
          split at h
          · rename_i hd
            simp only [Option.some.injEq] at h
            exact Or.inl ⟨rfl, hd, h.symm⟩
          · contradiction
        | some j =>
          right
          change (match s.opp.monsters[j]? with
            | some d => some ((s.countAttack i).battle i j a d)
            | none => none) = some x at h
          cases hd : s.opp.monsters[j]? with
          | none => rw [hd] at h; contradiction
          | some d =>
            rw [hd, Option.some.injEq] at h
            exact ⟨j, d, rfl, hd, h.symm⟩
      · contradiction
  · contradiction

theorem State.step_inv {s s' : State} {a : Action} (h : s.step a = some s') :
    s.gameOver = false ∧ s.stepCore a = some s' := by
  unfold State.step at h
  split at h
  · contradiction
  · rename_i hg
    exact ⟨by simpa using hg, h⟩

/-! ## 每一步保持什么 -/

/-- 这个动作是通常召唤或盖放 -/
def Action.isNormalSummon : Action → Bool
  | .summon _ _ => true
  | .set _ _ => true
  | _ => false

/-- 这个动作是攻击宣言 -/
def Action.isAttack : Action → Bool
  | .attack _ _ => true
  | _ => false

@[simp] theorem State.countAttack_phase (s : State) (i : Nat) :
    (s.countAttack i).phase = s.phase := rfl
@[simp] theorem State.countAttack_firstTurn (s : State) (i : Nat) :
    (s.countAttack i).firstTurn = s.firstTurn := rfl
@[simp] theorem State.countAttack_normalSummoned (s : State) (i : Nat) :
    (s.countAttack i).me.normalSummoned = s.me.normalSummoned := rfl
@[simp] theorem State.countAttack_me_len (s : State) (i : Nat) :
    (s.countAttack i).me.monsters.length = s.me.monsters.length := by
  simp [State.countAttack, length_updateAt]
@[simp] theorem State.countAttack_opp (s : State) (i : Nat) : (s.countAttack i).opp = s.opp := rfl
@[simp] theorem State.countAttack_me_lp (s : State) (i : Nat) : (s.countAttack i).me.lp = s.me.lp :=
  rfl
@[simp] theorem State.countAttack_cards (s : State) (i : Nat) : (s.countAttack i).cards = s.cards :=
  State.cards_updateMonster s .mine _ i

/-- 发动魔法时先把这张卡从手卡拿走，不影响发动条件 -/
theorem State.targetOk_eraseHand (s : State) (i : Nat) (e : Effect) (t : Option Target) :
    (s.modifyPlayer .mine fun p => { p with hand := p.hand.eraseIdx i }).targetOk e t =
      s.targetOk e t := by
  cases e <;> rcases t with _ | ⟨side, j⟩ | ⟨side, j⟩ <;> (try cases side) <;> rfl

/-- 每一步都不改变「是不是先攻第一回合」；除了进入战斗阶段和主要阶段 2，也不改变阶段；
除了通常召唤和盖放，也不改变「这回合有没有通常召唤过」 -/
theorem State.step_frame {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.firstTurn = s.firstTurn ∧
      (a ≠ .toBattle → a ≠ .toMain2 → s'.phase = s.phase) ∧
      (a.isNormalSummon = false → s'.me.normalSummoned = s.me.normalSummoned) := by
  obtain ⟨_, h⟩ := State.step_inv h
  cases a with
  | summon i ts =>
    obtain ⟨c, spec, -, -, -, -, -, rfl⟩ := State.normalSummon_inv h
    simp [Action.isNormalSummon]
  | set i ts =>
    obtain ⟨c, spec, -, -, -, -, -, rfl⟩ := State.normalSummon_inv h
    simp [Action.isNormalSummon]
  | activate i t =>
    obtain ⟨c, q, e, -, -, -, rfl⟩ := State.activate_inv h
    simp [State.resolve_frame]
  | changePosition i =>
    obtain ⟨m, -, rfl⟩ := State.changePosition_inv h
    simp
  | toBattle =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
    · contradiction
  | toMain2 =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
    · contradiction
  | attack i t =>
    obtain ⟨-, a, -, -, -, ⟨-, -, rfl⟩ | ⟨j, d, -, -, rfl⟩⟩ := State.attack_inv h
    · simp
    · simp [State.battle_frame]

/-- 通常召唤和盖放：之前这回合没有通常召唤过，之后通常召唤过了 -/
theorem State.step_normalSummon {s s' : State} {a : Action} (h : s.step a = some s')
    (ha : a.isNormalSummon = true) :
    s.me.normalSummoned = false ∧ s'.me.normalSummoned = true := by
  obtain ⟨_, h⟩ := State.step_inv h
  cases a with
  | summon i ts =>
    obtain ⟨c, spec, -, hns, -, -, -, rfl⟩ := State.normalSummon_inv h
    simp [hns]
  | set i ts =>
    obtain ⟨c, spec, -, hns, -, -, -, rfl⟩ := State.normalSummon_inv h
    simp [hns]
  | _ => simp [Action.isNormalSummon] at ha

/-- 解放的选择合法时，正好解放 `ts.length` 只怪兽，剩下 `怪兽数 - ts.length` 只 -/
theorem State.tributeOk_lengths {s : State} {level : Nat} {ts : List Nat}
    (h : s.tributeOk level ts = true) :
    (pickIdxs ts s.me.monsters).length = tributesFor level ∧
      (dropIdxs ts s.me.monsters).length + tributesFor level = s.me.monsters.length ∧
      s.me.monsters.length - tributesFor level < maxMonsters := by
  simp only [State.tributeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hinc, hall⟩, hlen⟩, hroom⟩ := h
  have hp := length_pickIdxs s.me.monsters ts 0 hinc (fun t ht => ⟨Nat.zero_le _, by
    have := hall t ht
    omega⟩)
  have hs := length_pickIdxs_add_dropIdxs ts s.me.monsters 0
  refine ⟨by omega, by omega, by omega⟩

/-- 每一步之后双方怪兽区都还是最多 5 只 -/
theorem State.step_monsters_le {s s' : State} {a : Action} (h : s.step a = some s')
    (h1 : s.me.monsters.length ≤ maxMonsters) (h2 : s.opp.monsters.length ≤ maxMonsters) :
    s'.me.monsters.length ≤ maxMonsters ∧ s'.opp.monsters.length ≤ maxMonsters := by
  obtain ⟨_, h⟩ := State.step_inv h
  cases a with
  | summon i ts =>
    obtain ⟨c, spec, -, -, -, -, hok, rfl⟩ := State.normalSummon_inv h
    have := State.tributeOk_lengths hok
    simp only [State.modifyPlayer_mine_me, List.length_append, State.toGrave_me_monsters,
      List.length_cons, List.length_nil, State.modifyPlayer_mine_opp, State.toGrave_opp_monsters]
    refine ⟨?_, h2⟩
    unfold maxMonsters at *
    omega
  | set i ts =>
    obtain ⟨c, spec, -, -, -, -, hok, rfl⟩ := State.normalSummon_inv h
    have := State.tributeOk_lengths hok
    simp only [State.modifyPlayer_mine_me, List.length_append, State.toGrave_me_monsters,
      List.length_cons, List.length_nil, State.modifyPlayer_mine_opp, State.toGrave_opp_monsters]
    refine ⟨?_, h2⟩
    unfold maxMonsters at *
    omega
  | activate i t =>
    obtain ⟨c, q, e, -, -, hok, rfl⟩ := State.activate_inv h
    rw [← State.targetOk_eraseHand s i] at hok
    have hm := State.resolve_me_len _ e t hok (by simpa using h1)
    have ho := State.resolve_opp_len (s.modifyPlayer .mine fun p => { p with hand := p.hand.eraseIdx i })
      e t
    simp only [State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp] at hm ho ⊢
    exact ⟨hm, Nat.le_trans ho h2⟩
  | changePosition i =>
    obtain ⟨m, -, rfl⟩ := State.changePosition_inv h
    simpa [length_updateAt] using ⟨h1, h2⟩
  | toBattle =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨h1, h2⟩
    · contradiction
  | toMain2 =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨h1, h2⟩
    · contradiction
  | attack i t =>
    obtain ⟨-, a, -, -, -, ⟨-, -, rfl⟩ | ⟨j, d, -, -, rfl⟩⟩ := State.attack_inv h
    · simpa [Player.damage] using ⟨h1, h2⟩
    · have hm := State.battle_me_len (s.countAttack i) i j a d
      have ho := State.battle_opp_len (s.countAttack i) i j a d
      simp only [State.countAttack_me_len, State.countAttack_opp] at hm ho
      exact ⟨Nat.le_trans hm h1, Nat.le_trans ho h2⟩

@[simp] theorem State.cards_addMonster (t : State) (m : Monster) :
    (t.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] }).cards = t.cards + 1 := by
  simp [State.cards, Player.cards]
  omega

@[simp] theorem State.cards_addGrave (t : State) (c : Card) :
    (t.modifyPlayer .mine fun p => { p with grave := p.grave ++ [c] }).cards = t.cards + 1 := by
  simp [State.cards, Player.cards]
  omega

/-- 每一步之后双方的卡的总数不变 -/
theorem State.step_cards {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.cards = s.cards := by
  obtain ⟨_, h⟩ := State.step_inv h
  cases a with
  | summon i ts =>
    obtain ⟨c, spec, -, -, hc, -, -, rfl⟩ := State.normalSummon_inv h
    have hi := lt_of_getElem? hc
    have hs := length_pickIdxs_add_dropIdxs ts s.me.monsters 0
    rw [State.cards_addMonster, State.toGrave_cards]
    simp only [State.cards, Player.cards, State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp,
      List.length_eraseIdx, hi, ↓reduceIte] at hs ⊢
    omega
  | set i ts =>
    obtain ⟨c, spec, -, -, hc, -, -, rfl⟩ := State.normalSummon_inv h
    have hi := lt_of_getElem? hc
    have hs := length_pickIdxs_add_dropIdxs ts s.me.monsters 0
    rw [State.cards_addMonster, State.toGrave_cards]
    simp only [State.cards, Player.cards, State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp,
      List.length_eraseIdx, hi, ↓reduceIte] at hs ⊢
    omega
  | activate i t =>
    obtain ⟨c, q, e, hc, -, -, rfl⟩ := State.activate_inv h
    have hi := lt_of_getElem? hc
    rw [State.cards_addGrave, State.resolve_cards]
    simp only [State.cards, Player.cards, State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp,
      List.length_eraseIdx, hi, ↓reduceIte]
    omega
  | changePosition i =>
    obtain ⟨m, -, rfl⟩ := State.changePosition_inv h
    simp
  | toBattle =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · contradiction
  | toMain2 =>
    simp only [State.stepCore] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · contradiction
  | attack i t =>
    obtain ⟨-, a, -, -, -, ⟨-, -, rfl⟩ | ⟨j, d, -, -, rfl⟩⟩ := State.attack_inv h
    · simp only [State.cards_damageOpp, State.countAttack_cards]
    · rw [State.battle_cards, State.countAttack_cards]

/-! ## 规则定理：对任何合法的动作序列都成立 -/

theorem State.run_cons {s t : State} {a : Action} {as : List Action} (h : s.run (a :: as) = some t) :
    ∃ s', s.step a = some s' ∧ s'.run as = some t := by
  simp only [State.run] at h
  cases hs : s.step a with
  | none => simp [hs] at h
  | some s' => exact ⟨s', rfl, by simpa [hs] using h⟩

/-- **通常召唤每回合最多一次**：任何合法的动作序列里，通常召唤和盖放加起来最多一次；
这回合已经通常召唤过的话，一次也没有。 -/
theorem State.run_normalSummons {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length + (if s.me.normalSummoned then 1 else 0) ≤ 1 := by
  induction as generalizing s with
  | nil => simp only [List.filter_nil, List.length_nil]; split <;> omega
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have ih := ih hr
    cases ha : a.isNormalSummon
    · have := (State.step_frame hs).2.2 ha
      simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
      rw [this] at ih
      exact ih
    · obtain ⟨h1, h2⟩ := State.step_normalSummon hs ha
      simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons, h1, h2,
        Bool.false_eq_true] at ih ⊢
      omega

theorem State.run_normalSummons_le_one {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length ≤ 1 := by
  have := State.run_normalSummons h
  omega

theorem State.run_no_normalSummon {s t : State} {as : List Action} (h : s.run as = some t)
    (hns : s.me.normalSummoned = true) : ∀ a ∈ as, a.isNormalSummon = false := by
  have := State.run_normalSummons h
  simp only [hns, ↓reduceIte] at this
  have h0 : (as.filter Action.isNormalSummon).length = 0 := by omega
  intro a ha
  cases hb : a.isNormalSummon
  · rfl
  · have : a ∈ as.filter Action.isNormalSummon := List.mem_filter.mpr ⟨ha, hb⟩
    simp_all

/-- **先攻的第一个回合不能战斗**：任何合法的动作序列里都没有攻击宣言，
结束时也不在战斗阶段 -/
theorem State.firstTurn_no_attack {s t : State} {as : List Action} (h : s.run as = some t)
    (hf : s.firstTurn = true) (hp : s.phase ≠ .battle) :
    (∀ a ∈ as, a.isAttack = false) ∧ t.phase ≠ .battle := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hp⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    obtain ⟨hf', hph, -⟩ := State.step_frame hs
    have hna : a.isAttack = false := by
      cases a with
      | attack i tgt =>
        have h : s.attack i tgt = some s' := (State.step_inv hs).2
        exact absurd (State.attack_inv h).1 hp
      | _ => rfl
    have hp' : s'.phase ≠ .battle := by
      by_cases h1 : a = .toBattle
      · subst h1
        obtain ⟨-, h⟩ := State.step_inv hs
        simp only [State.stepCore, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at h
        contradiction
      · by_cases h2 : a = .toMain2
        · subst h2
          obtain ⟨-, h⟩ := State.step_inv hs
          simp only [State.stepCore] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp
          · contradiction
        · rw [hph h1 h2]
          exact hp
    obtain ⟨ih1, ih2⟩ := ih hr (hf' ▸ hf) hp'
    refine ⟨?_, ih2⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hna
    · exact ih1 b hb

/-- **怪兽区最多 5 只**：一开始双方都不超过 5 只的话，怎么打都不会超过 -/
theorem State.run_monsters_le {s t : State} {as : List Action} (h : s.run as = some t)
    (h1 : s.me.monsters.length ≤ maxMonsters) (h2 : s.opp.monsters.length ≤ maxMonsters) :
    t.me.monsters.length ≤ maxMonsters ∧ t.opp.monsters.length ≤ maxMonsters := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨h1, h2⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    obtain ⟨h1', h2'⟩ := State.step_monsters_le hs h1 h2
    exact ih hr h1' h2'

/-- **卡不会凭空出现或消失**：双方手卡、卡组、场上、墓地的卡的总数不变 -/
theorem State.run_cards {s t : State} {as : List Action} (h : s.run as = some t) :
    t.cards = s.cards := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    rfl
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    rw [ih hr, State.step_cards hs]

/-- **解放的数量**：通常召唤或盖放一只 `L` 星怪兽，正好解放 `tributesFor L` 只怪兽，它们进了墓地；
之后自己场上的怪兽数是原来的数目减去解放的数目再加 1 -/
theorem State.summon_tributes {s s' : State} {i : Nat} {ts : List Nat} {c : Card}
    {spec : MonsterSpec}
    (h : s.step (.summon i ts) = some s' ∨ s.step (.set i ts) = some s')
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) :
    (pickIdxs ts s.me.monsters).length = tributesFor spec.level ∧
      s'.me.monsters.length + tributesFor spec.level = s.me.monsters.length + 1 ∧
      s'.me.grave.length + s'.opp.grave.length =
        s.me.grave.length + s.opp.grave.length + tributesFor spec.level := by
  suffices key : ∀ pos, s.normalSummon i ts pos = some s' →
      (pickIdxs ts s.me.monsters).length = tributesFor spec.level ∧
      s'.me.monsters.length + tributesFor spec.level = s.me.monsters.length + 1 ∧
      s'.me.grave.length + s'.opp.grave.length =
        s.me.grave.length + s.opp.grave.length + tributesFor spec.level by
    rcases h with h | h
    · exact key .attack (State.step_inv h).2
    · exact key .faceDown (State.step_inv h).2
  intro pos h
  obtain ⟨c', spec', -, -, hc', hk', hok, rfl⟩ := State.normalSummon_inv h
  rw [hc] at hc'
  cases hc'
  rw [hk] at hk'
  cases hk'
  obtain ⟨hp, hd, -⟩ := State.tributeOk_lengths hok
  have hg := State.toGrave_graves
    (s.modifyPlayer .mine fun p =>
      { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
               normalSummoned := true }) .mine (pickIdxs ts s.me.monsters)
  simp only [State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp] at hg
  refine ⟨hp, ?_, ?_⟩
  · simp only [State.modifyPlayer_mine_me, List.length_append, State.toGrave_me_monsters,
      List.length_cons, List.length_nil]
    omega
  · simp only [State.modifyPlayer_mine_me, State.modifyPlayer_mine_opp]
    omega

/-! ## 战斗伤害 -/

section
variable (s : State) (i j : Nat) (a d : Monster)

/-- 攻击守备表示的怪兽，没有贯穿就不给对方造成战斗伤害 -/
theorem State.battle_defense_no_damage (hpos : d.pos ≠ .attack) (hp : a.spec.piercing = false) :
    (s.battle i j a d).opp.lp = s.opp.lp := by
  unfold State.battle
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | defense => (repeat' split) <;> first | (simp [hp] at *) | simp [Player.damage]
  | faceDown => (repeat' split) <;> first | (simp [hp] at *) | simp [Player.damage]

/-- 贯穿：攻击守备表示的怪兽时，给与对方攻击力超过守备力的数值的战斗伤害 -/
theorem State.battle_piercing_damage (hpos : d.pos ≠ .attack) (hp : a.spec.piercing = true)
    (hlt : d.dfn < a.atk) :
    (s.battle i j a d).opp.lp = s.opp.lp - (a.atk - d.dfn) := by
  unfold State.battle
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | defense => simp [hp, hlt, Player.damage]
  | faceDown => simp [hp, hlt, Player.damage]

/-- 攻击守备力更高的守备表示怪兽，攻击方受到差值的伤害，对方不受伤害 -/
theorem State.battle_defense_rebound (hpos : d.pos ≠ .attack) (hlt : a.atk < d.dfn) :
    (s.battle i j a d).me.lp = s.me.lp - (d.dfn - a.atk) ∧ (s.battle i j a d).opp.lp = s.opp.lp := by
  have h1 : ¬ d.dfn < a.atk := by omega
  unfold State.battle
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | defense => simp [h1, hlt, Player.damage]
  | faceDown => simp [h1, hlt, Player.damage]

/-- 攻击表示的怪兽之间：攻击力高的一方破坏对方，给与差值的战斗伤害 -/
theorem State.battle_attack_damage (hpos : d.pos = .attack) (hlt : d.atk < a.atk) :
    (s.battle i j a d).opp.lp = s.opp.lp - (a.atk - d.atk) ∧ (s.battle i j a d).me.lp = s.me.lp := by
  simp [State.battle, hpos, hlt, Player.damage]

/-- 攻击攻击力更高的攻击表示怪兽：自己的怪兽被破坏，受到差值的战斗伤害 -/
theorem State.battle_attack_lose (hpos : d.pos = .attack) (hlt : a.atk < d.atk) :
    (s.battle i j a d).me.lp = s.me.lp - (d.atk - a.atk) ∧ (s.battle i j a d).opp.lp = s.opp.lp := by
  have h1 : ¬ d.atk < a.atk := by omega
  simp [State.battle, hpos, hlt, h1, Player.damage]

end

/-- **直接攻击**：对方场上有怪兽时，只有能直接攻击的怪兽才能直接攻击；
直接攻击给与对方攻击力数值的伤害 -/
theorem State.direct_attack_cond {s s' : State} {i : Nat} (h : s.step (.attack i none) = some s') :
    ∃ a, s.me.monsters[i]? = some a ∧ (s.opp.monsters = [] ∨ a.spec.directAttack = true) ∧
      s'.opp.lp = s.opp.lp - a.atk := by
  have h : s.attack i none = some s' := (State.step_inv h).2
  obtain ⟨-, a, ha, -, -, ⟨-, hd, rfl⟩ | ⟨j, d, hj, -, -⟩⟩ := State.attack_inv h
  · refine ⟨a, ha, ?_, by simp [Player.damage]⟩
    simpa [List.isEmpty_iff] using hd
  · cases hj

/-- 用宣言攻击的形式陈述：攻击守备表示的怪兽，没有贯穿就不给对方造成战斗伤害 -/
theorem State.attack_defense_no_damage {s s' : State} {i j : Nat} {a d : Monster}
    (h : s.step (.attack i (some j)) = some s')
    (ha : s.me.monsters[i]? = some a) (hd : s.opp.monsters[j]? = some d)
    (hpos : d.pos ≠ .attack) (hp : a.spec.piercing = false) : s'.opp.lp = s.opp.lp := by
  have h : s.attack i (some j) = some s' := (State.step_inv h).2
  obtain ⟨-, a', ha', -, -, ⟨hn, -, -⟩ | ⟨j', d', hj, hd', rfl⟩⟩ := State.attack_inv h
  · cases hn
  · rw [ha] at ha'
    cases ha'
    cases hj
    rw [hd] at hd'
    cases hd'
    rw [State.battle_defense_no_damage _ _ _ _ _ hpos hp]
    rfl

end YuGiOh

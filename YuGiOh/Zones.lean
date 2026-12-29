import YuGiOh.Theorems

/-!
# 游戏王：留在场上的卡的规则定理

第三阶段加入了留在场上的魔法陷阱卡（永续魔法、装备魔法、场地魔法，永续陷阱）。
这个文件证明它们满足的规则，同样对**所有**局面、**所有**合法的动作序列（包括对方的任何应对和双方的诱发效果）成立：

* **连着的怪兽一定在场上**（`State.run_attached_onField`）：装备卡、六芒星之咒缚、活死人的呼声这些
  「连着」一只怪兽的卡，连着的怪兽一定在场上。怪兽离场（被破坏、被除外、被解放）时，连着它的卡也一起送去墓地，
  所以不会出现「装备着已经不在场上的怪兽」的装备卡。
* **场地魔法每一方最多一张**（`State.run_fieldSpells_le_one`）：发动新的场地魔法时，自己原来的场地魔法送去墓地。
* **不能攻击的怪兽不能宣言攻击**（`State.attack_not_blocked`）：超重力网、和平使者、除虫网、六芒星之咒缚这些
  持续效果禁止攻击的怪兽，攻击宣言不合法。
* **被束缚的怪兽不能改变表示形式**（`State.changePosition_not_locked`）：六芒星之咒缚、暗之咒缚。
-/

namespace YuGiOh

/-- 魔法与陷阱区里表侧表示的场地魔法的数量 -/
def fieldCount (l : List SetCard) : Nat := l.countP fun c => c.faceUp && c.card.kind.isField

/-- 编号为 `id` 的怪兽在场上（哪一方的都可以） -/
def State.onField (s : State) (id : Nat) : Prop := ∃ side, ∃ m ∈ (s.player side).monsters, m.id = id

/-- 场上的卡满足的两条规则：连着怪兽的卡连着的怪兽在场上；每一方表侧表示的场地魔法最多一张 -/
structure State.ZonesOk (s : State) : Prop where
  attached : ∀ side, ∀ c ∈ (s.player side).spellTraps, ∀ id, c.attached = some id → s.onField id
  field : ∀ side, fieldCount (s.player side).spellTraps ≤ 1

/-! ## 基本的操作 -/

/-- 魔法与陷阱区只会变少、场上的怪兽（按编号）只会变多的操作保持 `ZonesOk` -/
theorem State.ZonesOk.mono {s t : State} (h : s.ZonesOk)
    (hst : ∀ side, List.Sublist (t.player side).spellTraps (s.player side).spellTraps)
    (hm : ∀ id, s.onField id → t.onField id) : t.ZonesOk where
  attached side c hc id hid := hm id (h.attached side c ((hst side).subset hc) id hid)
  field side := Nat.le_trans (hst side).countP_le (h.field side)

/-- 怪兽区和魔法与陷阱区都不变的操作保持 `ZonesOk` -/
theorem State.ZonesOk.same {s t : State} (h : s.ZonesOk)
    (hp : ∀ side, (t.player side).monsters = (s.player side).monsters ∧
      (t.player side).spellTraps = (s.player side).spellTraps) : t.ZonesOk :=
  h.mono (fun side => by rw [(hp side).2]; exact List.Sublist.refl _)
    (fun _ ⟨side, m, hm, hid⟩ => ⟨side, m, by rw [(hp side).1]; exact hm, hid⟩)

theorem State.ZonesOk.modifyPlayer {s : State} {side : Side} {f : Player → Player}
    (hm : ∀ p, (f p).monsters = p.monsters) (hs : ∀ p, (f p).spellTraps = p.spellTraps)
    (h : s.ZonesOk) : (s.modifyPlayer side f).ZonesOk :=
  h.same fun side' => by
    rw [State.player_modifyPlayer]
    split
    · exact ⟨hm _, hs _⟩
    · exact ⟨rfl, rfl⟩

/-- 离场了的卡里有那种怪兽的话给与伤害（邪帝 盖乌斯）：卡的位置不变 -/
theorem State.ZonesOk.burnIf {s : State} {side : Side} {q : Option (CardFilter × Nat)} {cs : List Card}
    (h : s.ZonesOk) : (s.burnIf side q cs).ZonesOk := by
  unfold State.burnIf
  repeat' split
  · exact h.modifyPlayer (fun _ => rfl) (fun _ => rfl)
  · exact h
  · exact h

/-- 魔法与陷阱区的卡只会变少、怪兽区不变的改动 -/
theorem State.ZonesOk.modifyPlayer' {s : State} {side : Side} {f : Player → Player}
    (hm : ∀ p, (f p).monsters = p.monsters) (hs : ∀ p, List.Sublist (f p).spellTraps p.spellTraps)
    (h : s.ZonesOk) : (s.modifyPlayer side f).ZonesOk := by
  refine h.mono (fun side' => ?_) (fun id ⟨side', m, hm', hid⟩ => ⟨side', m, ?_, hid⟩)
  · cases side <;> cases side'
    · exact hs _
    · exact List.Sublist.refl _
    · exact List.Sublist.refl _
    · exact hs _
  · cases side <;> cases side'
    · rw [show ((s.modifyPlayer .mine f).player .mine).monsters = (f s.me).monsters from rfl, hm]
      exact hm'
    · exact hm'
    · exact hm'
    · rw [show ((s.modifyPlayer .opp f).player .opp).monsters = (f s.opp).monsters from rfl, hm]
      exact hm'

/-- 让盖放的卡这回合不能发动（`Player.jamSets`）：卡的位置、连着的怪兽、表侧表示还是里侧表示都不变 -/
theorem State.ZonesOk.jamSets {s : State} (h : s.ZonesOk) (side : Side) (ids : List Nat) :
    (s.modifyPlayer side (·.jamSets ids)).ZonesOk where
  attached w c hc id hid := by
    obtain ⟨w', m, hm, hmid⟩ : s.onField id := by
      rw [State.player_modifyPlayer] at hc
      split at hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        exact h.attached w x hx id (by revert hid; split <;> exact fun h => h)
      · exact h.attached w c hc id hid
    refine ⟨w', m, ?_, hmid⟩
    rw [State.player_modifyPlayer]
    split <;> exact hm
  field w := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (h.field w)
    rw [State.player_modifyPlayer]
    split
    · simp only [fieldCount, Player.jamSets, List.countP_map]
      congr 1
      funext c
      simp only [Function.comp]
      split <;> rfl
    · rfl

/-- 诱发的效果加入待处理的队列：场上不变 -/
theorem State.ZonesOk.addPending {s : State} {ps : List Pend} (h : s.ZonesOk) : (s.addPending ps).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

/-- 场上的魔法陷阱卡的效果诱发（`State.notice`）：场上不变 -/
theorem State.ZonesOk.notice {s : State} {hs : List Happening} (h : s.ZonesOk) : (s.notice hs).ZonesOk :=
  State.notice_ind (P := State.ZonesOk) s hs h fun t p ht => by
    unfold State.noticeOne
    split
    · exact ht
    · exact State.ZonesOk.addPending (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) ht)

/-- 场上的魔法陷阱卡的诱发效果发动了：记下用过了（`Player.wear`），卡的位置、连着的怪兽都不变 -/
theorem State.ZonesOk.wear {s : State} (h : s.ZonesOk) (side : Side) (b : Option Base) (n : Nat) :
    (s.modifyPlayer side fun p => (p.wear b).spend n).ZonesOk := by
  cases b with
  | none => exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  | some b =>
    refine { attached := fun w c hc id hid => ?_, field := fun w => ?_ }
    · obtain ⟨w', m, hm, hmid⟩ : s.onField id := by
        rw [State.player_modifyPlayer] at hc
        split at hc
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          exact h.attached w x hx id (by revert hid; split <;> exact fun h => h)
        · exact h.attached w c hc id hid
      refine ⟨w', m, ?_, hmid⟩
      rw [State.player_modifyPlayer]
      split <;> exact hm
    · refine Nat.le_trans (Nat.le_of_eq ?_) (h.field w)
      rw [State.player_modifyPlayer]
      split
      · simp only [fieldCount, Player.wear, Player.spend, List.countP_map]
        congr 1
        funext c
        simp only [Function.comp]
        split <;> rfl
      · rfl

/-- 「战斗破坏对方怪兽时」的效果诱发：场上不变 -/
theorem State.ZonesOk.destroying {s : State} {kill : Bool} {side : Side} {m foe : Monster} (h : s.ZonesOk) :
    (s.destroying kill side m foe).ZonesOk := by
  unfold State.destroying
  split
  · exact State.ZonesOk.notice (State.ZonesOk.addPending h)
  · exact h

/-- 离场的怪兽的记录（`State.lose`、`State.binding`、`State.unseen`、`State.forget`）和看它们诱发的效果
（`State.mourn`）：场上不变 -/
theorem State.ZonesOk.lose {s : State} {side : Side} {ms : List Monster} {b d : Bool} {why : Gone} (h : s.ZonesOk) :
    (s.lose side ms b d why).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.binding {s : State} {n : Nat} (h : s.ZonesOk) : (s.binding n).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.unseen {s u : State} (h : s.ZonesOk) : (s.unseen u).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.forget {s : State} (h : s.ZonesOk) : s.forget.ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.silence {s : State} (h : s.ZonesOk) : s.silence.ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.mourn {s : State} (h : s.ZonesOk) : s.mourn.ZonesOk :=
  State.ZonesOk.forget (State.ZonesOk.notice h)

/-- 后半句让怪兽离场、把卡送去墓地（`State.mournFrom`）：场上不变 -/
theorem State.ZonesOk.mournFrom {u : State} (h : u.ZonesOk) (t : State) (l : Link) : (u.mournFrom t l).ZonesOk :=
  State.ZonesOk.forget (State.ZonesOk.notice h)

/-- 错过时点：场上不变 -/
theorem State.ZonesOk.missTiming {s : State} (h : s.ZonesOk) : s.missTiming.ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.toGrave {s : State} {side : Side} {ms : List Monster} {b d : Bool} {why : Gone} (h : s.ZonesOk) :
    (s.toGrave side ms b d why).ZonesOk :=
  State.ZonesOk.addPending
    (State.ZonesOk.modifyPlayer (fun _ => (Player.bury_monsters _ _).trans (Player.put_monsters _ _ _))
      (fun _ => (Player.bury_spellTraps _ _).trans (Player.put_spellTraps _ _ _))
      (State.ZonesOk.modifyPlayer (fun _ => (Player.bury_monsters _ _).trans (Player.put_monsters _ _ _))
        (fun _ => (Player.bury_spellTraps _ _).trans (Player.put_spellTraps _ _ _)) (State.ZonesOk.lose h)))

/-- 改动怪兽（不改变编号） -/
theorem State.ZonesOk.updateMonster {s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (hf : ∀ m, (f m).id = m.id) (h : s.ZonesOk) : (s.updateMonster side id f).ZonesOk := by
  unfold State.updateMonster
  refine h.mono (fun side' => ?_) (fun i ⟨side', m, hm, hid⟩ => ?_)
  · cases side <;> cases side' <;> exact List.Sublist.refl _
  · by_cases hs : side' = side
    · refine ⟨side', if m.id == id then f m else m, ?_, ?_⟩
      · rw [State.player_modifyPlayer, ite_eq_left hs]
        exact List.mem_map_of_mem hm
      · split
        · rw [hf]; exact hid
        · exact hid
    · refine ⟨side', m, ?_, hid⟩
      rw [State.player_modifyPlayer, ite_eq_right hs]
      exact hm

/-- 改动好几只怪兽（不改变编号） -/
theorem State.ZonesOk.updateMonsters {s : State} {side : Side} {pred : Monster → Bool} {f : Monster → Monster}
    (hf : ∀ m, (f m).id = m.id) (h : s.ZonesOk) : (s.updateMonsters side pred f).ZonesOk := by
  unfold State.updateMonsters
  refine h.mono (fun side' => ?_) (fun i ⟨side', m, hm, hid⟩ => ?_)
  · cases side <;> cases side' <;> exact List.Sublist.refl _
  · by_cases hs : side' = side
    · refine ⟨side', if pred m then f m else m, ?_, ?_⟩
      · rw [State.player_modifyPlayer, ite_eq_left hs]
        exact List.mem_map_of_mem hm
      · split
        · rw [hf]; exact hid
        · exact hid
    · refine ⟨side', m, ?_, hid⟩
      rw [State.player_modifyPlayer, ite_eq_right hs]
      exact hm

/-- 改动第 `i` 只怪兽（不改变编号） -/
theorem mem_updateAt {f : Monster → Monster} (hf : ∀ m, (f m).id = m.id) :
    ∀ {l : List Monster} {i : Nat} {m : Monster}, m ∈ l → ∃ m' ∈ updateAt f l i, m'.id = m.id
  | [], _, _, hm => by simp at hm
  | x :: xs, 0, m, hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨f m, by simp [updateAt], hf m⟩
    · exact ⟨m, by simp [updateAt, hm], rfl⟩
  | x :: xs, n + 1, m, hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨m, by simp [updateAt], rfl⟩
    · obtain ⟨m', hm', hid⟩ := mem_updateAt hf (i := n) hm
      exact ⟨m', by simp [updateAt, hm'], hid⟩

/-- 改动 `side` 一方编号为 `id` 的第一只怪兽（不改变编号） -/
theorem State.ZonesOk.updateFirst {s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (hf : ∀ m, (f m).id = m.id) (h : s.ZonesOk) : (s.updateFirst side id f).ZonesOk := by
  unfold State.updateFirst
  split
  · rename_i i _
    refine h.mono (fun side' => ?_) (fun id' ⟨side', m, hm, hid⟩ => ?_)
    · cases side <;> cases side' <;> exact List.Sublist.refl _
    · by_cases hs : side' = side
      · subst hs
        obtain ⟨m', hm', hid'⟩ := mem_updateAt hf (i := i) hm
        refine ⟨side', m', ?_, hid'.trans hid⟩
        rw [State.player_modifyPlayer, ite_eq_left rfl]
        exact hm'
      · refine ⟨side', m, ?_, hid⟩
        rw [State.player_modifyPlayer, ite_eq_right hs]
        exact hm
  · exact h

/-- 翻开怪兽：表示形式改变，反转效果诱发 -/
theorem State.ZonesOk.flipTo {s : State} {side : Side} {id : Nat} {pos : Position} {q : Bool} (h : s.ZonesOk) :
    (s.flipTo side id pos q).ZonesOk := by
  unfold State.flipTo
  split
  · dsimp only
    split
    · exact State.ZonesOk.addPending (State.ZonesOk.updateMonster (fun _ => rfl) h)
    · exact State.ZonesOk.updateMonster (fun _ => rfl) h
  · exact h

/-- 改变表示形式（`State.reposAt`、`State.reposAll`） -/
theorem State.ZonesOk.reposAt {s : State} {p : PosMap} {side : Side} {id : Nat} (h : s.ZonesOk) :
    (s.reposAt p side id).ZonesOk :=
  State.reposAt_induct State.ZonesOk s p side id h fun _ _ => h.flipTo

theorem State.ZonesOk.reposAll {s : State} {p : PosMap} {side : Side} {hit : Monster → Bool} (h : s.ZonesOk) :
    (s.reposAll p side hit).ZonesOk :=
  State.reposAll_induct State.ZonesOk s p side h (fun _ _ _ hu _ => hu.flipTo) hit

theorem State.ZonesOk.updateAt {s : State} {who : Side} {f : Monster → Monster} {i : Nat}
    (hf : ∀ m, (f m).id = m.id) (h : s.ZonesOk) :
    (s.modifyPlayer who fun p => { p with monsters := updateAt f p.monsters i }).ZonesOk := by
  refine h.mono (fun side' => ?_) (fun id ⟨side', m, hm, hid⟩ => ?_)
  · cases who <;> cases side' <;> exact List.Sublist.refl _
  · by_cases hs : side' = who
    · subst hs
      obtain ⟨m', hm', hid'⟩ := mem_updateAt hf (i := i) hm
      exact ⟨side', m', by cases side' <;> exact hm', hid'.trans hid⟩
    · exact ⟨side', m, by cases who <;> cases side' <;> first | exact absurd rfl hs | exact hm, hid⟩

/-- 怪兽加入怪兽区 -/
theorem State.ZonesOk.addMonster {s : State} {side : Side} {m : Monster} (h : s.ZonesOk) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m] }).ZonesOk := by
  refine h.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
  · cases side <;> cases side' <;> exact List.Sublist.refl _
  · rw [State.player_modifyPlayer]
    split
    · exact List.mem_append_left _ hm
    · exact hm

/-- 特殊召唤（记下这回合特殊召唤过）：和 `State.ZonesOk.addMonster` 一样 -/
theorem State.ZonesOk.addSpecial {how : SpHow} {s : State} {side : Side} {m : Monster} (h : s.ZonesOk) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).ZonesOk := by
  refine h.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
  · cases side <;> cases side' <;> exact List.Sublist.refl _
  · rw [State.player_modifyPlayer]
    split
    · exact List.mem_append_left _ hm
    · exact hm

theorem State.ZonesOk.dropSpellTraps {s : State} {side : Side} {pred : SetCard → Bool} {b d x : Bool}
    (h : s.ZonesOk) : (s.dropSpellTraps side pred b d x).ZonesOk := by
  unfold State.dropSpellTraps
  refine State.ZonesOk.addPending ?_
  refine h.mono (fun side' => ?_) (fun id ⟨side', m, hm, hid⟩ => ⟨side', m, ?_, hid⟩)
  · cases side <;> cases side' <;> simp [State.modifyPlayer, State.player]
  · cases side <;> cases side' <;> simpa [State.modifyPlayer, State.player] using hm

theorem State.ZonesOk.oust {s : State} {who : Side} {c : Card} (h : s.ZonesOk) : (s.oust who c).ZonesOk := by
  unfold State.oust
  split
  · exact h.dropSpellTraps
  · exact h

theorem State.ZonesOk.detach {s : State} {pred : SetCard → Bool} (h : s.ZonesOk) :
    (s.detach pred).ZonesOk :=
  State.ZonesOk.dropSpellTraps (State.ZonesOk.dropSpellTraps h)

/-- 活死人的呼声不再连着怪兽：其他的卡连着的怪兽不变 -/
theorem State.ZonesOk.releaseWith {s : State} {ids : List Nat} {b : Bool} {off : SetCard → Bool} (h : s.ZonesOk) :
    (s.releaseWith ids b off).ZonesOk := by
  have hP : ∀ side, (s.releaseWith ids b off).player side =
      { s.player side with spellTraps := (s.player side).spellTraps.map fun c => c.release ids b (off c) } := by
    intro side
    cases side <;> rfl
  have hf : ∀ q : List SetCard, fieldCount (q.map fun c => c.release ids b (off c)) = fieldCount q := by
    intro q
    induction q with
    | nil => rfl
    | cons c q ih =>
      have : (c.release ids b (off c)).faceUp = c.faceUp ∧ (c.release ids b (off c)).card = c.card := by
        unfold SetCard.release
        split <;> exact ⟨rfl, rfl⟩
      simp only [fieldCount, List.map_cons, List.countP_cons, this] at ih ⊢
      rw [ih]
  constructor
  · intro side c hc id hid
    rw [hP, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    have : c0.attached = some id := by
      unfold SetCard.release at hid
      split at hid
      · simp at hid
      · exact hid
    obtain ⟨side', m, hm, hmid⟩ := h.attached side c0 hc0 id this
    exact ⟨side', m, by rw [hP]; exact hm, hmid⟩
  · intro side
    rw [hP]
    simp only
    rw [hf]
    exact h.field side

theorem State.ZonesOk.release {s : State} {ids : List Nat} {b : Bool} (h : s.ZonesOk) :
    (s.release ids b).ZonesOk :=
  State.ZonesOk.releaseWith (off := s.auraOff) h

/-- 怪兽离场（`side` 一方满足 `pred` 的怪兽没有了，魔法与陷阱区不变），连着它们的卡也送去墓地：
剩下的卡连着的怪兽还在场上 -/
theorem State.ZonesOk.detachGone {s t : State} {side : Side} {pred : Monster → Bool} {ids : List Nat}
    (h : s.ZonesOk) (hT : ∀ side', (t.player side').spellTraps = (s.player side').spellTraps)
    (hM : ∀ side', (t.player side').monsters =
      if side' = side then (s.player side').monsters.filter (fun m => !pred m) else (s.player side').monsters)
    (hids : ((s.player side).monsters.filter pred).map Monster.id = ids) :
    (t.detach (SetCard.attachedTo ids)).ZonesOk := by
  have hdT : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').spellTraps = (u.player side').spellTraps.filter (fun c => !q c) := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  have hdM : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').monsters = (u.player side').monsters := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  constructor
  · intro side' c hc id hid
    rw [hdT, hT, List.mem_filter] at hc
    obtain ⟨hc, hnot⟩ := hc
    obtain ⟨side'', m, hm, hmid⟩ := h.attached side' c hc id hid
    refine ⟨side'', m, ?_, hmid⟩
    rw [hdM, hM]
    split
    · rename_i hs
      subst hs
      rw [List.mem_filter]
      refine ⟨hm, ?_⟩
      cases hp : pred m
      · rfl
      · exfalso
        have hin : id ∈ ids := hids ▸ List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, hp⟩, hmid⟩
        simp [SetCard.attachedTo, hid, hin] at hnot
    · exact hm
  · intro side'
    rw [hdT, hT]
    exact Nat.le_trans List.filter_sublist.countP_le (h.field side')

/-- 怪兽离场：连着它们的卡也送去墓地，所以剩下的卡连着的怪兽还在场上 -/
theorem State.ZonesOk.dropDetach {s : State} {side : Side} {pred : Monster → Bool} {b g : Bool} {ids : List Nat}
    (h : s.ZonesOk) (hids : ((s.player side).monsters.filter pred).map Monster.id = ids) :
    ((s.dropMonsters side pred b g).detach (SetCard.attachedTo ids)).ZonesOk := by
  refine h.detachGone (fun side' => ?_) (fun side' => ?_) hids
  · cases side <;> cases side' <;>
      simp [State.dropMonsters, State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other]
  · cases side <;> cases side' <;>
      simp [State.dropMonsters, State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other]

/-- 得到对方场上的怪兽的控制权：编号不变，所以连着它的卡还连着场上的怪兽；魔法与陷阱区不变 -/
theorem State.ZonesOk.takeMonster {s : State} {who : Side} {m : Monster} {z : Zone} (h : s.ZonesOk) :
    (s.takeMonster who m z).ZonesOk := by
  refine h.mono (fun side => ?_) (fun id ⟨side, x, hx, hid⟩ => ?_)
  · cases who <;> cases side <;> exact List.Sublist.refl _
  · by_cases hxm : x.id = m.id
    · refine ⟨who, m.taken z, ?_, ?_⟩
      · cases who <;> simp [State.takeMonster, State.modifyPlayer, State.player, Side.other]
      · simp only [Monster.taken]; rw [← hxm]; exact hid
    · refine ⟨side, x, ?_, hid⟩
      cases who <;> cases side <;> simp_all [State.takeMonster, State.modifyPlayer, State.player, Side.other]

/-- 怪兽离场：连着它们的卡也送去墓地（被除外的话活死人的呼声不再连着怪兽），所以剩下的卡连着的怪兽还在场上 -/
theorem State.ZonesOk.removeMonsters {s : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    (h : s.ZonesOk) : (s.removeMonsters side pred b g).ZonesOk := by
  unfold State.removeMonsters
  exact State.ZonesOk.dropDetach h.release (by rw [State.release_monsters])

theorem Take.mark_id (h : Take) (to old : Side) (n : Option Nat) (m : Monster) : (h.mark to old n m).id = m.id := by
  unfold Take.mark
  split <;> rfl

theorem Monster.tidy_id (m : Monster) : m.tidy.id = m.id := by
  unfold Monster.tidy
  split <;> rfl

theorem State.loosen_id (s : State) (side : Side) (m : Monster) : (s.loosen side m).id = m.id := by
  unfold State.loosen
  dsimp only
  split
  · exact Monster.tidy_id _
  · rfl

/-- 控制权转移（`State.handOver`）：移到另一方的怪兽还在场上，放不下的离场 -/
theorem State.ZonesOk.handOver {s : State} {to : Side} {id : Nat} {z : Option Zone} {w : Bool} (h : s.ZonesOk) :
    (s.handOver to id z w).ZonesOk := by
  unfold State.handOver
  split
  · split
    · exact h
    · split
      · exact h.takeMonster
      · split
        · exact h
        · exact State.ZonesOk.unseen (State.ZonesOk.removeMonsters (State.ZonesOk.updateMonster (fun _ => rfl) h))
  · exact h

theorem State.ZonesOk.handAll {to : Side} {f : Monster → Monster} {w : Bool} (hf : ∀ m, (f m).id = m.id)
    (ids : List Nat) : ∀ {s : State}, s.ZonesOk → (s.handAll to f ids w).ZonesOk := by
  induction ids with
  | nil => exact fun h => h
  | cons id ids ih => exact fun h => ih (State.ZonesOk.updateMonster hf (State.ZonesOk.handOver h))

/-- 恢复控制权（`State.regrip`） -/
theorem State.ZonesOk.regrip {s : State} {w : Bool} (h : s.ZonesOk) : (s.regrip w).ZonesOk := by
  unfold State.regrip
  split
  · exact h
  · exact State.ZonesOk.handAll Monster.tidy_id _ (State.ZonesOk.handAll Monster.tidy_id _
      (State.ZonesOk.updateMonsters (State.loosen_id _ _) (State.ZonesOk.updateMonsters (State.loosen_id _ _) h)))

/-- 交换控制权（`State.swapMonsters`）：两只怪兽都还在场上 -/
theorem State.ZonesOk.swapMonsters {s : State} {m n : Monster} {z w : Zone} {b : Bool} {x : Option Source}
    (h : s.ZonesOk) : (s.swapMonsters m z n w b x).ZonesOk := by
  unfold State.swapMonsters
  split
  · exact h
  · split
    · exact State.ZonesOk.updateMonster (fun _ => rfl) (State.ZonesOk.updateMonster (fun _ => rfl)
        (State.ZonesOk.takeMonster (State.ZonesOk.takeMonster h)))
    · exact h

theorem State.ZonesOk.swapPair {s : State} {a b : Nat} {z w : Zone} {up stuck : Bool} {x : Option Source}
    (h : s.ZonesOk) : (s.swapPair a z b w up stuck x).ZonesOk := by
  unfold State.swapPair
  repeat' split
  all_goals first
    | exact h
    | exact State.ZonesOk.swapMonsters h

/-- 换到对方那边的怪兽的编号和原来的一样 -/
theorem mem_crossed_id {ms : List Monster} {m : Monster} (h : m ∈ ms) : ∃ m' ∈ crossed ms, m'.id = m.id := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨_, List.mem_map.2 ⟨(ms[i], i), ?_, rfl⟩, rfl⟩
  exact List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)

/-- 双方的怪兽全部交换（`State.swapAll`）：怪兽都还在场上，魔法与陷阱区不变 -/
theorem State.ZonesOk.swapAll {s : State} {x : Option Source} (h : s.ZonesOk) : (s.swapAll x).ZonesOk := by
  unfold State.swapAll
  split
  · refine h.mono (fun side => ?_) (fun id ⟨side, m, hm, hid⟩ => ?_)
    · cases side <;> exact List.Sublist.refl _
    · obtain ⟨m', hm', he⟩ := mem_crossed_id hm
      exact ⟨side.other, m', by cases side <;> exact hm', he.trans hid⟩
  · exact h

/-- 全部回到持有者（`State.returnAll`） -/
theorem State.ZonesOk.returnAll {s : State} {x : Option Source} (h : s.ZonesOk) : (s.returnAll x).ZonesOk := by
  unfold State.returnAll
  exact State.ZonesOk.handAll (fun _ => rfl) _ (State.ZonesOk.handAll (fun _ => rfl) _
    (State.ZonesOk.updateMonsters (fun _ => rfl) (State.ZonesOk.updateMonsters (fun _ => rfl) h)))

/-- 强夺放到场上之后得到装备的怪兽的控制权（`State.grab`：先记着靠这张卡，控制权由 `State.regrip` 转移） -/
theorem State.ZonesOk.grab {s : State} {who : Side} {a : Option Nat} {n : Nat} {x : Source} (h : s.ZonesOk) :
    (s.grab who a n x).ZonesOk := by
  unfold State.grab
  split
  · split
    · exact h
    · exact State.ZonesOk.updateMonster (fun _ => rfl) h
  · exact h

theorem Player.back_field (p : Player) (d : Home) (cs : List Card) :
    (p.back d cs).monsters = p.monsters ∧ (p.back d cs).spellTraps = p.spellTraps := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- 怪兽回到手卡或者卡组（`State.toHand`）：怪兽区和魔法与陷阱区都不变 -/
theorem State.toHand_zones (t : State) (side side' : Side) (ms : List Monster) (d : Home) :
    ((t.toHand side ms d).player side').monsters = (t.player side').monsters ∧
    ((t.toHand side ms d).player side').spellTraps = (t.player side').spellTraps := by
  cases d <;> cases side <;> cases side' <;>
    simp [State.toHand, State.modifyPlayer, State.player, Side.other, Player.takeBack, Player.sink, Player.stackTop,
      Player.bury]

/-- 一只怪兽离开怪兽区回到手卡，连着它的卡送去墓地：剩下的卡连着的怪兽还在场上 -/
theorem State.ZonesOk.eraseDetach {t : State} {side : Side} {m : Monster} {d : Home} (h : t.ZonesOk) :
    (((t.modifyPlayer side fun p => { p with monsters := p.monsters.erase m }).toHand side [m] d).detach
      (SetCard.attachedTo [m.id])).ZonesOk := by
  have hT : ∀ side', (((t.modifyPlayer side fun p => { p with monsters := p.monsters.erase m }).toHand side
      [m] d).player side').spellTraps = (t.player side').spellTraps := by
    intro side'
    rw [(State.toHand_zones _ _ _ _ _).2]
    cases side <;> cases side' <;> rfl
  have hM : ∀ side', (((t.modifyPlayer side fun p => { p with monsters := p.monsters.erase m }).toHand side
      [m] d).player side').monsters =
      if side' = side then (t.player side').monsters.erase m else (t.player side').monsters := by
    intro side'
    rw [(State.toHand_zones _ _ _ _ _).1]
    cases side <;> cases side' <;> rfl
  have hdT : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').spellTraps = (u.player side').spellTraps.filter (fun c => !q c) := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  have hdM : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').monsters = (u.player side').monsters := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  constructor
  · intro side' c hc id hid
    rw [hdT, hT, List.mem_filter] at hc
    obtain ⟨hc, hnot⟩ := hc
    obtain ⟨side'', m', hm', hmid⟩ := h.attached side' c hc id hid
    refine ⟨side'', m', ?_, hmid⟩
    rw [hdM, hM]
    split
    · rename_i hs
      subst hs
      by_cases he : m' = m
      · subst he
        exfalso
        simp [SetCard.attachedTo, hid, hmid] at hnot
      · exact (List.mem_erase_of_ne he).2 hm'
    · exact hm'
  · intro side'
    rw [hdT, hT]
    exact Nat.le_trans List.filter_sublist.countP_le (h.field side')

theorem State.ZonesOk.bounceMonster {s : State} {side : Side} {m : Monster} {d : Home} (h : s.ZonesOk) :
    (s.bounceMonster side m d).ZonesOk :=
  State.ZonesOk.eraseDetach h.release

theorem State.ZonesOk.dropBound {s : State} {gone : List SetCard} (h : s.ZonesOk) : (s.dropBound gone).ZonesOk := by
  unfold State.dropBound
  exact State.ZonesOk.binding (State.ZonesOk.removeMonsters (State.ZonesOk.removeMonsters
    (State.ZonesOk.removeMonsters (State.ZonesOk.removeMonsters h))))

theorem State.ZonesOk.bounceSpellTrap {s : State} {side : Side} {c : SetCard} {d : Home} (h : s.ZonesOk) :
    (s.bounceSpellTrap side c d).ZonesOk := by
  have h1 := State.ZonesOk.modifyPlayer' (side := side)
    (f := fun p => { p with spellTraps := p.spellTraps.erase c }.back d [c.card])
    (fun _ => (Player.back_field _ _ _).1)
    (fun p => by rw [(Player.back_field _ _ _).2]; exact List.erase_sublist) h
  unfold State.bounceSpellTrap
  exact State.ZonesOk.dropBound h1

theorem State.ZonesOk.bounceSets {s : State} {side : Side} (h : s.ZonesOk) : (s.bounceSets side).ZonesOk :=
  State.ZonesOk.modifyPlayer' (fun _ => rfl) (fun _ => List.filter_sublist) h

/-- 复数的卡一起回到手卡（`State.bounceAll`） -/
theorem State.ZonesOk.bounceAll {s : State} {src : Option Source} {xs : List (FieldFilter × Nat)} {d : Home}
    (h : s.ZonesOk) : (s.bounceAll src xs d).ZonesOk := by
  have h1 : ∀ (cs : List (Side × SetCard)) (u : State), u.ZonesOk →
      (cs.foldl (fun t (y : Side × SetCard) =>
        t.modifyPlayer y.1 fun p =>
          { p with spellTraps := p.spellTraps.erase y.2 }.back d [y.2.card]) u).ZonesOk := by
    intro cs
    induction cs with
    | nil => intro u hu; exact hu
    | cons y cs ih =>
      intro u hu
      exact ih _ (State.ZonesOk.modifyPlayer' (fun _ => by cases d <;> rfl)
        (fun _ => by cases d <;> exact List.erase_sublist) hu)
  have h2 : ∀ (ys : List (FieldFilter × Nat)) (u : State), u.ZonesOk →
      (ys.foldl (fun u x => s.bounceOf src u x d) u).ZonesOk := by
    intro ys
    induction ys with
    | nil => intro u hu; exact hu
    | cons y ys ih =>
      intro u hu
      refine ih _ ?_
      unfold State.bounceOf
      dsimp only
      split
      · exact State.ZonesOk.bounceMonster hu
      · exact State.ZonesOk.bounceMonster hu
      · exact hu
  exact State.ZonesOk.dropBound (h2 _ _ (h1 _ _ h))

theorem State.ZonesOk.removeSpellTraps {s : State} {side : Side} {pred : SetCard → Bool} {b g : Bool}
    (h : s.ZonesOk) : (s.removeSpellTraps side pred b g).ZonesOk := by
  unfold State.removeSpellTraps
  exact State.ZonesOk.dropBound (State.ZonesOk.dropSpellTraps h)

/-- 变成里侧守备表示（`Monster.hide`）：编号不变 -/
theorem Monster.hide_id (m : Monster) (b : Bool) : (m.hide b).id = m.id := by
  unfold Monster.hide
  split <;> rfl

/-- 怪兽变成里侧守备表示（`State.hideOne`、`State.hideAll`、`State.hideBy`）：装备它们的卡送去墓地，其他的卡不变 -/
theorem State.ZonesOk.hideOne {s : State} {b : Bool} {id : Nat} (h : s.ZonesOk) : (s.hideOne b id).ZonesOk :=
  State.ZonesOk.removeSpellTraps (State.ZonesOk.removeSpellTraps
    (State.ZonesOk.updateFirst (fun m => m.hide_id b) (State.ZonesOk.updateFirst (fun m => m.hide_id b) h)))

theorem State.ZonesOk.hideAll {s : State} {side : Side} {b : Bool} {ids : List Nat} (h : s.ZonesOk) :
    (s.hideAll side b ids).ZonesOk := by
  have h1 : ∀ (l : List Nat) (u : State), u.ZonesOk →
      (l.foldl (fun t id => t.updateFirst side id (Monster.hide · b)) u).ZonesOk := by
    intro l
    induction l with
    | nil => intro u hu; exact hu
    | cons id l ih => intro u hu; exact ih _ (State.ZonesOk.updateFirst (fun m => m.hide_id b) hu)
  exact State.ZonesOk.removeSpellTraps (State.ZonesOk.removeSpellTraps (h1 _ _ h))

theorem State.ZonesOk.hideBy {s : State} (h : s.ZonesOk) (who : Side) (z : Hide) (r : Option Ref) (x : Option Source) :
    (s.hideBy who z r x).ZonesOk := by
  unfold State.hideBy
  split
  · exact h.hideOne
  · exact h.hideOne
  · exact h.hideOne
  · exact h.hideAll
  · have h1 : ∀ (b : Bool) (t : State) (side : Side) (ids : List Nat), t.ZonesOk →
        (if b then t.hideAll side z.stuck ids else t).ZonesOk := by
      intro b t side ids ht
      cases b
      · exact ht
      · exact ht.hideAll
    exact h1 _ _ _ _ (h1 _ _ _ _ h)
  · exact h

theorem State.ZonesOk.hurt {s : State} {side : Side} {b : Attack} {n : Nat} (h : s.ZonesOk) :
    (s.hurt side b n).ZonesOk := by
  unfold State.hurt
  split
  · exact h
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h

theorem State.ZonesOk.dealing {s : State} {side : Side} {id : Nat} {d : Bool} {n : Nat} (h : s.ZonesOk) :
    (s.dealing side id d n).ZonesOk := by
  unfold State.dealing
  split
  · dsimp only
    split
    · exact h
    · exact State.ZonesOk.addPending h
  · exact h

theorem State.ZonesOk.hurtBy {s : State} {side : Side} {b : Attack} {n id : Nat} {d : Bool} (h : s.ZonesOk) :
    (s.hurtBy side b n id d).ZonesOk := by
  unfold State.hurtBy
  dsimp only
  split
  · exact State.ZonesOk.notice (State.ZonesOk.dealing (State.ZonesOk.hurt h))
  · exact State.ZonesOk.hurt h

/-- 按 `State.bill` 算好的战斗伤害（`State.charge`） -/
theorem State.ZonesOk.charge {s : State} {r : Side × Nat} {b : Attack} {id : Nat} {d : Bool} (h : s.ZonesOk) :
    (s.charge r b id d).ZonesOk :=
  State.ZonesOk.hurtBy h

theorem State.ZonesOk.battleDestroy {s : State} {side : Side} {id foe : Nat} (h : s.ZonesOk) :
    (s.battleDestroy side id foe).ZonesOk := by
  unfold State.battleDestroy
  split
  · exact h
  · split
    · exact h
    · exact State.ZonesOk.updateMonster (fun _ => rfl) h
    · exact State.ZonesOk.removeMonsters (State.ZonesOk.updateMonster (fun _ => rfl) h)

/-- 要被战斗破坏的怪兽先留在场上，只记下（`State.battleMark`）：场上的卡不变 -/
theorem State.ZonesOk.battleMark {s : State} {side : Side} {id foe : Nat} (h : s.ZonesOk) :
    (s.battleMark side id foe).ZonesOk := by
  unfold State.battleMark
  split
  · exact h
  · split
    · exact h
    · exact State.ZonesOk.updateMonster (fun _ => rfl) h
    · exact State.ZonesOk.updateMonster (fun m => by show m.hushed.id = m.id; unfold Monster.hushed; split <;> rfl) h

/-- 只改动双方玩家以外的部分（阶段、战斗、连锁、编号……） -/
theorem State.ZonesOk.players {s t : State} (h : s.ZonesOk) (hme : t.me = s.me) (hopp : t.opp = s.opp) :
    t.ZonesOk :=
  h.same fun side => by cases side <;> simp [State.player, hme, hopp]

/-- 记下这次战斗的战斗伤害的变化（`State.tax`） -/
theorem State.ZonesOk.tax {s : State} {who : Side} {x : Option Toll} (h : s.ZonesOk) : (s.tax who x).ZonesOk :=
  State.ZonesOk.players h rfl rfl

/-- 伤害步骤结束（`State.endDamageStep`）：攻击的怪兽只是改变表示形式，编号不变 -/
theorem State.ZonesOk.endDamageStep {s : State} {b : Attack} (h : s.ZonesOk) : (s.endDamageStep b).ZonesOk :=
  State.ZonesOk.players (t := s.endDamageStep b) (State.ZonesOk.updateMonster (side := .mine) (id := b.attacker)
    (f := fun m =>
      { m with battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos })
    (fun _ => rfl) h) rfl rfl

/-- 场上怪兽的变化到时候消失（`Player.settled`、`State.lull`）：编号不变 -/
theorem State.ZonesOk.settled {s : State} {side : Side} {u : Until} (h : s.ZonesOk) :
    (s.modifyPlayer side (·.settled u)).ZonesOk := by
  refine h.mono (fun side' => ?_) (fun i ⟨side', m, hm, hid⟩ => ?_)
  · cases side <;> cases side' <;> exact List.Sublist.refl _
  · by_cases hs : side' = side
    · subst hs
      refine ⟨side', m.settled u, ?_, (m.settled_id u).trans hid⟩
      cases side' <;> exact List.mem_map_of_mem hm
    · refine ⟨side', m, ?_, hid⟩
      cases side <;> cases side' <;> first | exact hm | exact absurd rfl hs

/-- 战斗阶段结束（`State.endBattlePhase`）：怪兽只是变成守备表示、数值变化消失，编号不变 -/
theorem State.ZonesOk.endBattlePhase {s : State} (h : s.ZonesOk) : s.endBattlePhase.ZonesOk := by
  have h1 : (s.modifyPlayer .mine (fun p => { p with monsters := p.monsters.map fun m =>
      if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then { m with pos := .defense } else m })).ZonesOk := by
    refine h.mono (fun side' => ?_) (fun i ⟨side', m, hm, hid⟩ => ?_)
    · cases side' <;> exact List.Sublist.refl _
    · cases side'
      · refine ⟨.mine,
          if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then { m with pos := .defense } else m,
          List.mem_map_of_mem hm, ?_⟩
        split <;> exact hid
      · exact ⟨.opp, m, hm, hid⟩
  exact State.ZonesOk.players (h1.settled (side := .mine) (u := .battle)).settled rfl rfl

theorem State.ZonesOk.lull {s : State} (h : s.ZonesOk) : s.lull.ZonesOk := by
  unfold State.lull
  split
  · exact h.endBattlePhase
  · split
    · exact h.settled.settled
    · exact h

/-- 无效这次攻击（`State.dropAttack`）：场上的卡不变 -/
theorem State.ZonesOk.dropAttack {s : State} {b : Attack} (h : s.ZonesOk) : (s.dropAttack b).ZonesOk := by
  unfold State.dropAttack
  split
  · exact State.ZonesOk.players h rfl rfl
  · exact h

/-- 可以多攻击（`State.strikesBy`、`State.rerun`）：场上的卡不变 -/
theorem State.ZonesOk.strikesBy {s : State} {who : Side} {k : Strikes} {id : Nat} (h : s.ZonesOk) :
    (s.strikesBy who k id).ZonesOk := by
  have hf : ∀ m : Monster, (if m.faceUp then { m with twice := true } else m).id = m.id := by
    intro m; split <;> rfl
  cases k with
  | twice => exact State.ZonesOk.updateMonster hf (State.ZonesOk.updateMonster hf h)
  | encore foes =>
    exact State.ZonesOk.players (State.ZonesOk.updateMonster (side := who) (id := id)
      (f := fun m => { m with limit := if foes && m.limit == .free then .noDirect else m.limit })
      (fun _ => rfl) h) rfl rfl

theorem State.ZonesOk.rerun {s : State} {a d : Option Monster} (h : s.ZonesOk) : (s.rerun a d).ZonesOk := by
  unfold State.rerun
  split
  · exact State.ZonesOk.players h rfl rfl
  · exact h

/-- 宣言攻击（`Player.declare`）：场上的卡不变 -/
theorem State.ZonesOk.declare {s t : State} {i n : Nat} (h : s.ZonesOk) (hme : t.me = s.me.declare i n)
    (hopp : t.opp = s.opp) : t.ZonesOk := by
  have h1 := State.ZonesOk.updateAt (who := .mine) (i := i)
    (f := fun m => { m with attacks := m.attacks + 1 }) (fun _ => rfl) h
  refine h1.same fun side => ?_
  cases side
  · exact ⟨by simp only [State.player, hme]; rfl, by simp only [State.player, hme]; rfl⟩
  · exact ⟨by simp only [State.player, hopp]; rfl, by simp only [State.player, hopp]; rfl⟩

/-- 改变攻击对象（`State.redirect`）：场上的卡不变 -/
theorem State.ZonesOk.redirect {s : State} {x : Option Source} {d : Option Nat} (h : s.ZonesOk) :
    (s.redirect x d).ZonesOk := by
  unfold State.redirect
  split
  · split
    · exact State.ZonesOk.players h rfl rfl
    · exact h
  · exact h

/-- 攻击无力化：这次攻击结束，战斗阶段也结束的话 `State.endBattlePhase` -/
theorem State.ZonesOk.endAttack {s : State} {b : Attack} {endBattle : Bool} (h : s.ZonesOk) :
    (if endBattle then (s.dropAttack b).endBattlePhase else s.dropAttack b).ZonesOk := by
  have h1 : (s.dropAttack b).ZonesOk := h.dropAttack
  cases endBattle
  · exact h1
  · exact h1.endBattlePhase

/-- 战斗阶段结束（`State.endBattle`）：场上的卡不变 -/
theorem State.ZonesOk.endBattle {s : State} (h : s.ZonesOk) : s.endBattle.ZonesOk := by
  unfold State.endBattle
  split
  · split
    · exact State.ZonesOk.endBattlePhase (State.ZonesOk.players h rfl rfl)
    · exact State.ZonesOk.players h rfl rfl
  · exact h

/-- 上升攻击怪兽的阶级 × `n`（`State.rankUp`）：场上的卡不变 -/
theorem State.ZonesOk.rankUp {s : State} {who : Side} {self : Option Nat} {id n : Nat} (h : s.ZonesOk) :
    (s.rankUp who self id n).ZonesOk := by
  unfold State.rankUp
  split
  · split
    · refine State.ZonesOk.updateMonster (fun m => ?_) h
      split
      · exact Monster.grown_id _ _ _
      · rfl
    · exact h
  · exact h

theorem State.ZonesOk.finishLink {s : State} {l : Link} (h : s.ZonesOk) : (s.finishLink l).ZonesOk := by
  unfold State.finishLink
  split
  · rename_i c _
    exact (State.ZonesOk.modifyPlayer (side := l.who) (f := fun p => { p with grave := p.grave ++ [c] })
      (fun _ => rfl) (fun _ => rfl) h).players rfl rfl
  · exact h

theorem State.ZonesOk.skipLink {s : State} {negated : Bool} {l : Link} (h : s.ZonesOk) :
    (s.skipLink negated l).ZonesOk := by
  unfold State.skipLink
  split
  · rename_i c _
    exact (State.ZonesOk.modifyPlayer (side := l.who) (f := fun p =>
        { p with grave := p.grave ++ [c], locked := if negated && c.refunds then p.locked.erase c.name else p.locked,
                 oaths := if negated then p.oaths.erase c.oath else p.oaths })
      (fun _ => rfl) (fun _ => rfl) h).players rfl rfl
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h

/-- 记下离开墓地的卡（`State.noteGrave`）不改变场上的卡 -/
theorem State.ZonesOk.noteGrave {s : State} {side : Side} {gs : List Nat} (h : s.ZonesOk) :
    (s.noteGrave side gs).ZonesOk :=
  State.ZonesOk.players h rfl rfl

theorem Player.liftGrave_field (p : Player) (to : GraveTo) (gs : List Nat) :
    (p.liftGrave to gs).monsters = p.monsters ∧ (p.liftGrave to gs).spellTraps = p.spellTraps := by
  cases to <;> exact ⟨rfl, rfl⟩

/-- 墓地的卡一起除外、加入手卡或者回到卡组（`State.exile`）不改变场上的卡 -/
theorem State.ZonesOk.exile {s : State} {side : Side} {xs : List (Nat × Card)} {to : GraveTo} (h : s.ZonesOk) :
    (s.exile side xs to).ZonesOk :=
  State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun p => (p.liftGrave_field _ _).1)
    (fun p => (p.liftGrave_field _ _).2) h)

theorem State.ZonesOk.sendGraves {s : State} {g : Graves} {xs ys : List (Nat × Card)} (h : s.ZonesOk) :
    (s.sendGraves g xs ys).ZonesOk := by
  unfold State.sendGraves
  split
  · exact h
  · exact State.ZonesOk.exile (State.ZonesOk.exile h)

/-- 记下离开除外状态的卡（`State.noteBan`）不改变场上的卡 -/
theorem State.ZonesOk.noteBan {s : State} {side : Side} {gs : List Nat} (h : s.ZonesOk) :
    (s.noteBan side gs).ZonesOk :=
  State.ZonesOk.players h rfl rfl

theorem State.ZonesOk.noteOut {s : State} {who : Side} {x : Riser} {j : Nat} (h : s.ZonesOk) :
    (s.noteOut who x j).ZonesOk := by
  unfold State.noteOut
  split
  · exact h.noteGrave
  · exact h.noteBan
  · exact h.noteGrave

theorem State.ZonesOk.destroyFaceUp {s : State} {id : Nat} {src : Option Source} (h : s.ZonesOk) :
    (s.destroyFaceUp id src).ZonesOk :=
  State.ZonesOk.removeMonsters (State.ZonesOk.removeMonsters h)

/-- 因为规则送去墓地（`State.ruled`）：场上不变 -/
theorem State.ZonesOk.ruled {s : State} {n : Nat} (h : s.ZonesOk) : (s.ruled n).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

/-- 蓄积硫酸的落穴（`State.acid`） -/
theorem State.ZonesOk.acid {s : State} {n id : Nat} {x : Option Source} (h : s.ZonesOk) : (s.acid n id x).ZonesOk := by
  unfold State.acid
  split
  · split
    · exact h
    · dsimp only
      split
      · exact h.flipTo.missTiming.removeMonsters
      · exact h.flipTo.hideOne
  · exact h

/-- 把 `(f (g s)).ZonesOk` 这样的目标一层层拆开 -/
syntax "zones_tac" : tactic
macro_rules
  | `(tactic| zones_tac) => `(tactic| (
    repeat (first
      | with_reducible assumption
      | with_reducible refine State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) ?_
      | with_reducible refine State.ZonesOk.burnIf ?_
      | with_reducible refine State.ZonesOk.toGrave ?_
      | with_reducible refine State.ZonesOk.removeMonsters ?_
      | with_reducible refine State.ZonesOk.removeSpellTraps ?_
      | with_reducible refine State.ZonesOk.dropSpellTraps ?_
      | with_reducible refine State.ZonesOk.detach ?_
      | with_reducible refine State.ZonesOk.updateMonster (fun m => by
          with_unfolding_all first
            | rfl
            | (split <;> (try split) <;> rfl)
            | (dsimp only; split <;> (try split) <;> rfl)
            | (split <;> (try simp only [Monster.exempted_id, Monster.negateIf_id]) <;> (try split) <;> rfl)) ?_
      | with_reducible refine State.ZonesOk.updateMonsters (fun m => by with_unfolding_all first | rfl) ?_
      | with_reducible refine State.ZonesOk.hurtBy ?_
      | with_reducible refine State.ZonesOk.charge ?_
      | with_reducible refine State.ZonesOk.tax ?_
      | with_reducible refine State.ZonesOk.hurt ?_
      | with_reducible refine State.ZonesOk.battleDestroy ?_
      | with_reducible refine State.ZonesOk.battleMark ?_
      | with_reducible refine State.ZonesOk.flipTo ?_
      | with_reducible refine State.ZonesOk.reposAt ?_
      | with_reducible refine State.ZonesOk.reposAll ?_
      | with_reducible refine State.ZonesOk.addPending ?_
      | with_reducible refine State.ZonesOk.destroying ?_
      | with_reducible refine State.ZonesOk.missTiming ?_
      | with_reducible refine State.ZonesOk.ruled ?_
      | with_reducible refine State.ZonesOk.acid ?_
      | with_reducible refine State.ZonesOk.updateFirst (fun m => by
          with_unfolding_all first
            | rfl | (split <;> rfl) | (dsimp only; split <;> rfl) | (unfold Monster.turnSet; split <;> rfl)) ?_
      | with_reducible refine State.ZonesOk.finishLink ?_)))

/-- 攻击力变化的结算（`State.pumpAt`）：场上的卡不变 -/
theorem State.ZonesOk.pumpAt {s : State} {who : Side} {p : Pump} {id : Nat} (h : s.ZonesOk) :
    (s.pumpAt who p id).ZonesOk := by
  have hf : ∀ m : Monster, (m.pumped who p (s.pumpBy who p)).id = m.id := fun m => by
    unfold Monster.pumped
    split
    · rw [Monster.exempted_id, Monster.negateIf_id]
      split <;> first | exact Monster.ebbing_id _ _ _ _ _ | rfl
    · split <;> rfl
  unfold State.pumpAt
  exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl)
    (State.ZonesOk.updateMonster hf (State.ZonesOk.updateMonster hf h))

/-- 效果无效、去了墓地也无效（`State.dull`）：场上的卡不变 -/
theorem State.ZonesOk.dull {s : State} {side : Side} {id : Nat} {bar : Bool} (h : s.ZonesOk) :
    (s.dull side id bar).ZonesOk :=
  State.ZonesOk.players (t := s.dull side id bar)
    (State.ZonesOk.updateMonster (side := side) (id := id) (f := (·.dullBy bar)) (fun _ => rfl) h) rfl rfl

theorem State.ZonesOk.dullIf {s : State} {side : Side} {id : Nat} {x : Option Bool} (h : s.ZonesOk) :
    (s.dullIf side id x).ZonesOk := by
  cases x with
  | none => exact h
  | some bar => exact h.dull

/-- No.105 燃烧拳击手 流星之指套拳士的结算（`State.duel`） -/
theorem State.ZonesOk.duel {s : State} {who : Side} {x : Option Source} {t : Toll} {id : Nat} (h : s.ZonesOk) :
    (s.duel who x t id).ZonesOk := by
  unfold State.duel
  split
  · rename_i b m _ _
    dsimp only
    split
    · exact h
    · have h1 : (if s.immune x who m then s else
          { s with battle := some { b with guards := m.id :: b.guards, tolls := b.tolls ++ [(who, t)] } } :
            State).ZonesOk := by
        split
        · exact h
        · exact State.ZonesOk.players h rfl rfl
      split
      · exact State.ZonesOk.dull (State.ZonesOk.updateMonster (fun _ => rfl) h1)
      · exact h1
  · exact h

/-- 对和它战斗的对方怪兽做的事（`State.foeDoes`） -/
theorem State.ZonesOk.foeDoes {s : State} {who : Side} {x : Option Source} {k : FoeDo} {id : Nat} (h : s.ZonesOk) :
    (s.foeDoes who x k id).ZonesOk := by
  cases k with
  | duel t => exact h.duel
  | sting => simp only [State.foeDoes]; zones_tac
  | back to self hid => exact h.bounceAll
  | tire => exact h.reposAll
  | mute =>
    simp only [State.foeDoes]
    split
    · exact State.ZonesOk.dull (State.ZonesOk.updateMonster (fun _ => rfl) h)
    · exact h

/-- 记下效果会无效的怪兽（`State.hush`）：场上的卡不变 -/
theorem State.ZonesOk.hush {s : State} (b : Attack) (h : s.ZonesOk) : (s.hush b).ZonesOk := by
  unfold State.hush
  split
  · split
    · exact h.dullIf.dullIf
    · exact h
  · exact h

/-- 攻击无效（`State.cancelAttack`）：场上的卡不变 -/
theorem State.ZonesOk.cancelAttack {s : State} (h : s.ZonesOk) : s.cancelAttack.ZonesOk := by
  unfold State.cancelAttack
  split
  · split
    · exact h.dropAttack
    · exact h
  · exact h

/-- 破坏攻击的怪兽（和攻击对象）、给与伤害、回复（`State.smite`） -/
theorem State.ZonesOk.smite {s : State} {who : Side} {z : Smite} {a : Nat} {d : Option Nat} {x : Option Source}
    (h : s.ZonesOk) : (s.smite who z a d x).ZonesOk := by
  unfold State.smite
  split
  · split
    · dsimp only
      split <;> zones_tac
    · exact h
  · exact h

/-! ## 效果结算 -/

theorem State.ZonesOk.onField_addMonster {s : State} {side : Side} {m : Monster} :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m] }).onField m.id := by
  exact ⟨side, m, by simp [State.player_modifyPlayer], rfl⟩

/-- 从卡组、手卡特殊召唤 -/
theorem State.ZonesOk.summonCard {s : State} {who : Side} {g : Player → Player} {m : Monster} {n : Nat}
    (h : s.ZonesOk) (hg : ∀ p, (g p).monsters = p.monsters ++ [m] ∧ (g p).spellTraps = p.spellTraps) :
    { s.modifyPlayer who g with nextId := n }.ZonesOk := by
  refine State.ZonesOk.players (s := s.modifyPlayer who g) ?_ rfl rfl
  refine h.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
  · rw [State.player_modifyPlayer]
    split
    · rw [(hg _).2]; exact List.Sublist.refl _
    · exact List.Sublist.refl _
  · rw [State.player_modifyPlayer]
    split
    · rw [(hg _).1]; exact List.mem_append_left _ hm
    · exact hm

/-- 通常召唤：解放的怪兽离场，连着它们的卡也送去墓地 -/
theorem mem_pick_or_drop {α : Type} (ts : List Nat) {x : α} :
    ∀ {l : List α} {b : Nat}, x ∈ l → x ∈ pickIdxs ts l b ∨ x ∈ dropIdxs ts l b
  | [], _, hx => by simp at hx
  | y :: ys, b, hx => by
    simp only [List.mem_cons] at hx
    simp only [pickIdxs, dropIdxs]
    rcases hx with rfl | hx
    · split <;> simp
    · rcases mem_pick_or_drop ts (b := b + 1) hx with h | h <;> split <;> simp [h]

/-- 解放（作为召唤或起动效果的代价）：被解放的怪兽离场，连着它们的卡也送去墓地 -/
theorem State.ZonesOk.tribute {s : State} {who : Side} {ts : List Nat} {f : Player → Player} {why : Gone}
    {ban : Bool}
    (hfm : ∀ p, (f p).monsters = dropIdxs ts p.monsters) (hfs : ∀ p, (f p).spellTraps = p.spellTraps)
    (h : s.ZonesOk) :
    (((s.modifyPlayer who f).toGrave who (pickIdxs ts (s.player who).monsters) ban false why).detach
      (SetCard.attachedTo ((pickIdxs ts (s.player who).monsters).map Monster.id))).ZonesOk := by
  generalize hids : (pickIdxs ts (s.player who).monsters).map Monster.id = ids
  constructor
  · intro side c' hc id hid
    have hc' : c' ∈ (s.player side).spellTraps ∧ SetCard.attachedTo ids c' = false := by
      revert hc
      cases ban <;> cases who <;> cases side <;>
        simp [State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer,
          State.player, Side.other, hfs]
    obtain ⟨side', m, hm, hmid⟩ := h.attached side c' hc'.1 id hid
    refine ⟨side', m, ?_, hmid⟩
    by_cases hs : side' = who
    · subst hs
      have hd : m ∈ dropIdxs ts (s.player side').monsters := by
        rcases mem_pick_or_drop ts (b := 0) hm with hp | hd
        · exfalso
          have hin : id ∈ ids := hids ▸ List.mem_map.2 ⟨m, hp, hmid⟩
          have := hc'.2
          simp [SetCard.attachedTo, hid, hin] at this
        · exact hd
      cases side' <;>
        simpa [State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer,
          State.player, Side.other, hfm] using hd
    · cases who <;> cases side' <;> simp at hs <;>
        simpa [State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer,
          State.player, Side.other] using hm
  · intro side
    have : List.Sublist (((((s.modifyPlayer who f).toGrave who (pickIdxs ts (s.player who).monsters)
      ban false why).detach
        (SetCard.attachedTo ids))).player side).spellTraps (s.player side).spellTraps := by
      cases ban <;> cases who <;> cases side <;>
        simp [State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer,
          State.player, Side.other, hfs]
    exact Nat.le_trans this.countP_le (h.field side)

/-- 第 `ts` 只怪兽离场，连着它们的卡（`ids` 是它们的编号）送去墓地：剩下的卡连着的怪兽还在场上 -/
theorem State.ZonesOk.pickDetach {s t : State} {side : Side} {ts : List Nat} {ids : List Nat}
    (h : s.ZonesOk) (hT : ∀ side', (t.player side').spellTraps = (s.player side').spellTraps)
    (hM : ∀ side', (t.player side').monsters =
      if side' = side then dropIdxs ts (s.player side').monsters else (s.player side').monsters)
    (hids : (pickIdxs ts (s.player side).monsters).map Monster.id = ids) :
    (t.detach (SetCard.attachedTo ids)).ZonesOk := by
  have hdT : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').spellTraps = (u.player side').spellTraps.filter (fun c => !q c) := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  have hdM : ∀ (u : State) (q : SetCard → Bool) side',
      ((u.detach q).player side').monsters = (u.player side').monsters := by
    intro u q side'
    cases side' <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
  constructor
  · intro side' c hc id hid
    rw [hdT, hT, List.mem_filter] at hc
    obtain ⟨hc, hnot⟩ := hc
    obtain ⟨side'', m, hm, hmid⟩ := h.attached side' c hc id hid
    refine ⟨side'', m, ?_, hmid⟩
    rw [hdM, hM]
    split
    · rename_i hs
      subst hs
      rcases mem_pick_or_drop ts (b := 0) hm with hp | hd
      · exfalso
        have hin : id ∈ ids := hids ▸ List.mem_map.2 ⟨m, hp, hmid⟩
        simp [SetCard.attachedTo, hid, hin] at hnot
      · exact hd
    · exact hm
  · intro side'
    rw [hdT, hT]
    exact Nat.le_trans List.filter_sublist.countP_le (h.field side')

/-- 一方的融合素材离开（`State.meltField`） -/
theorem State.ZonesOk.meltField {s : State} {side : Side} {f : Player → Player} {ts : List Nat} {to : MatTo}
    {off : SetCard → Bool} {why : Gone} (hfm : ∀ p, (f p).monsters = dropIdxs ts p.monsters)
    (hfs : ∀ p, (f p).spellTraps = p.spellTraps) (h : s.ZonesOk) :
    (s.meltField side f ts to off why).ZonesOk := by
  unfold State.meltField
  dsimp only
  have h0 := State.ZonesOk.releaseWith (ids := (pickIdxs ts (s.player side).monsters).map Monster.id) (b := true)
    (off := off) h
  have hm := State.releaseWith_monsters s ((pickIdxs ts (s.player side).monsters).map Monster.id) true off side
  generalize s.releaseWith ((pickIdxs ts (s.player side).monsters).map Monster.id) true off = u at h0 hm ⊢
  refine State.ZonesOk.pickDetach (side := side) (ts := ts) h0 (fun side' => ?_) (fun side' => ?_) (by rw [hm])
  · cases to <;> dsimp only
    case deck =>
      have h1 := (State.toHand_zones u side side' (pickIdxs ts (s.player side).monsters).reverse .deck).2
      rw [← h1]
      cases side <;> cases side' <;> simp [State.modifyPlayer, State.player, hfs]
    all_goals cases side <;> cases side' <;>
      simp [State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other, hfs]
  · cases to <;> dsimp only
    case deck =>
      have h1 := (State.toHand_zones u side side' (pickIdxs ts (s.player side).monsters).reverse .deck).1
      rw [← h1]
      cases side <;> cases side' <;> simp [State.modifyPlayer, State.player, hfm]
    all_goals cases side <;> cases side' <;>
      simp [State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other, hfm]

/-- 融合召唤、仪式召唤的素材离开（`State.melt`） -/
theorem State.ZonesOk.melt {s : State} {who : Side} {m : Melt} {i : Nat} {hs fs xs : List Nat} {x : MatSrc}
    {why : Gone} (h : s.ZonesOk) : (s.melt who m i hs fs xs x why).ZonesOk := by
  unfold State.melt
  exact State.ZonesOk.missTiming (State.ZonesOk.meltField (fun p => (Player.melted_eqs p m xs).1)
    (fun p => (Player.melted_eqs p m xs).2.1) (State.ZonesOk.meltField (fun p => (Player.melt_eqs p m i hs fs xs x).1)
      (fun p => (Player.melt_eqs p m i hs fs xs x).2.1) h))

/-- 仪式召唤支付的基本分（`State.riteToll`） -/
theorem State.ZonesOk.riteToll {s : State} {who : Side} {m : Rite} {spec : MonsterSpec} (h : s.ZonesOk) :
    (s.riteToll who m spec).ZonesOk := by
  unfold State.riteToll
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

/-- 编号的列表里都是 `x`、不是空的话，连着它们的卡就是连着 `x` 的卡 -/
theorem SetCard.attachedTo_same {ids : List Nat} {x : Nat} (hx : x ∈ ids) (h : ∀ y ∈ ids, y = x) :
    SetCard.attachedTo ids = SetCard.attachedTo [x] := by
  funext c
  unfold SetCard.attachedTo
  split
  · rename_i id _
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_singleton]
    exact ⟨h id, fun he => he ▸ hx⟩
  · rfl

/-- 升阶（`State.riseOver`）：作为素材的怪兽离场，连着它的卡送去墓地 -/
theorem State.ZonesOk.riseOver {s : State} {who : Side} {x : Monster} {i : Nat} {c : Card} {spec : MonsterSpec}
    {d : Bool} {z : Zone} (hx : x ∈ (s.player who).monsters) (h : s.ZonesOk) :
    (s.riseOver who x i c spec d z).ZonesOk := by
  unfold State.riseOver
  dsimp only
  refine State.ZonesOk.addPending <| State.ZonesOk.players (State.ZonesOk.addSpecial (side := who) ?_) rfl rfl
  have hids : ∀ y ∈ ((s.player who).monsters.filter (·.id == x.id)).map Monster.id, y = x.id := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    simpa using (List.mem_filter.1 hm).2
  have hmem : x.id ∈ ((s.player who).monsters.filter (·.id == x.id)).map Monster.id :=
    List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp⟩, rfl⟩
  rw [← SetCard.attachedTo_same hmem hids]
  refine State.ZonesOk.detachGone (side := who) (pred := (·.id == x.id))
    (State.ZonesOk.releaseWith (ids := [x.id]) (b := true) (off := s.auraOff) h) (fun side' => ?_) (fun side' => ?_) ?_
  · cases who <;> cases side' <;> rfl
  · cases who <;> cases side' <;> rfl
  · rw [State.releaseWith_monsters]

/-- 特殊召唤衍生物：魔法与陷阱区不变，场上的怪兽只多不少 -/
theorem State.ZonesOk.addTokens {s : State} {who side : Side} {t : TokenSpec} {n : Nat} (h : s.ZonesOk) :
    (s.addTokens who side t n).ZonesOk :=
  h.mono (fun sd => by unfold State.addTokens; cases side <;> cases who <;> cases sd <;> exact List.Sublist.refl _)
    (fun _ ⟨sd, m, hm, hid⟩ => ⟨sd, m, by
      unfold State.addTokens
      cases side <;> cases who <;> cases sd <;> simp_all [State.player, State.modifyPlayer], hid⟩)

/-- 力量解放（`Effect.rouse`）：只改变怪兽的样子（`Monster.wake`） -/
theorem State.ZonesOk.rouse {s : State} {src : Option Source} {who : Side} {ids : List Nat} (h : s.ZonesOk) :
    (ids.foldl (fun u id => u.updateFirst who id fun m => m.wake (m.faceUp && !s.immune src who m)) s).ZonesOk := by
  have h1 : ∀ (g : Monster → Bool) (ids : List Nat) (u : State), u.ZonesOk →
      (ids.foldl (fun u id => u.updateFirst who id fun m => m.wake (g m)) u).ZonesOk := by
    intro g ids
    induction ids with
    | nil => intro u hu; exact hu
    | cons id ids ih => intro u hu; exact ih _ (State.ZonesOk.updateFirst (fun _ => rfl) hu)
  exact h1 _ ids s h

/-- 任意数量特殊召唤：魔法与陷阱区不变，场上的怪兽只多不少 -/
theorem State.ZonesOk.swarmIn {s : State} {who : Side} {w : Swarm} {ps : List (Nat × Bool)} (h : s.ZonesOk) :
    (s.swarmIn who w ps).ZonesOk := by
  unfold State.swarmIn
  dsimp only
  refine State.ZonesOk.addPending ?_
  generalize swarmMonsters w s.nextId _ = ms
  refine State.ZonesOk.players (s := s.modifyPlayer who _) ?_ rfl rfl
  refine h.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
  · rw [State.player_modifyPlayer]
    split
    · split <;> exact List.Sublist.refl _
    · exact List.Sublist.refl _
  · rw [State.player_modifyPlayer]
    split
    · split <;> exact List.mem_append_left _ hm
    · exact hm

/-- 从一方的墓地一起特殊召唤（`State.recallFrom`）：原来的怪兽都还在，魔法与陷阱区的卡不变 -/
theorem State.ZonesOk.recallFrom {s : State} {who side : Side} {r : GroupCall} {is : List Nat} (h : s.ZonesOk) :
    (s.recallFrom who side r is).ZonesOk := by
  unfold State.recallFrom
  dsimp only
  refine State.ZonesOk.addPending (State.ZonesOk.noteGrave ?_)
  have h1 : (s.modifyPlayer side fun p => { p with grave := dropIdxs is p.grave }).ZonesOk :=
    State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  generalize s.modifyPlayer side _ = t at h1 ⊢
  generalize groupMonsters r _ s.nextId _ = ms
  refine State.ZonesOk.players (s := t.modifyPlayer who _) ?_ rfl rfl
  refine h1.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
  · rw [State.player_modifyPlayer]
    split <;> exact List.Sublist.refl _
  · rw [State.player_modifyPlayer]
    split
    · exact List.mem_append_left _ hm
    · exact hm

/-- 盖放 1 张卡（`State.layOne`）：里侧表示的卡不连着怪兽，也不算表侧表示的场地魔法 -/
theorem State.ZonesOk.layOne {t : State} {who : Side} {z : SetHow} {c : Card} (h : t.ZonesOk) :
    (t.layOne who z c).ZonesOk := by
  unfold State.layOne
  dsimp only
  have h1 : (if c.kind.isField = true then
      t.dropSpellTraps who (fun x => x.card.kind.isField) false false else t).ZonesOk := by
    split
    · exact State.ZonesOk.dropSpellTraps h
    · exact h
  generalize (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.card.kind.isField) false false else t) = t' at h1 ⊢
  constructor
  · intro side x hx id hid
    obtain ⟨side', m, hm, hmid⟩ : t'.onField id := by
      revert hx
      show x ∈ ((t'.modifyPlayer who fun p =>
        { p with spellTraps := p.spellTraps ++ [z.put t'.nextId c] }).player side).spellTraps → _
      rw [State.player_modifyPlayer]
      split
      · intro hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h1.attached side x hx id hid
        · simp only [List.mem_singleton] at hx
          subst hx
          cases hid
      · intro hx
        exact h1.attached side x hx id hid
    refine ⟨side', m, ?_, hmid⟩
    show m ∈ ((t'.modifyPlayer who _).player side').monsters
    rw [State.player_modifyPlayer]
    split
    · exact hm
    · exact hm
  · intro side
    show fieldCount ((t'.modifyPlayer who _).player side).spellTraps ≤ 1
    rw [State.player_modifyPlayer]
    split
    · have h2 := h1.field side
      unfold fieldCount at h2 ⊢
      rw [List.countP_append]
      exact h2
    · exact h1.field side

/-- 依次盖放几张卡 -/
theorem State.ZonesOk.layAll (who : Side) (z : SetHow) (cs : List Card) :
    ∀ t : State, t.ZonesOk → (cs.foldl (fun t c => t.layOne who z c) t).ZonesOk := by
  induction cs with
  | nil => exact fun _ h => h
  | cons c cs ih => exact fun t h => ih _ h.layOne

/-- `Effect.graves` 的结算（`State.workGraves`） -/
theorem State.ZonesOk.workGraves {s : State} {who : Side} {g : Graves} {xs ys : List (Nat × Card)} (h : s.ZonesOk) :
    (s.workGraves who g xs ys).ZonesOk := by
  unfold State.workGraves
  split
  · unfold State.callGraves
    dsimp only
    split
    · exact h
    · exact h.recallFrom.recallFrom
  · unfold State.layGraves
    dsimp only
    exact State.ZonesOk.layAll _ _ _ _
      (State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h))
  · exact State.ZonesOk.sendGraves h

/-- 解放、作为素材离场：连着它们的活死人的呼声、六芒星之咒缚先不再连着怪兽（`State.releaseWith`，`off` 是
解放之前的局面的 `State.auraOff`），然后同 `State.ZonesOk.tribute`。`he`：`f` 不碰魔法与陷阱区，和
`State.releaseWith` 可以交换（具体的 `f` 用 `rfl` 证明） -/
theorem State.ZonesOk.tributeRelease {s : State} {who : Side} {ts : List Nat} {f : Player → Player}
    {off : SetCard → Bool} {why : Gone} {ban : Bool}
    (hfm : ∀ p, (f p).monsters = dropIdxs ts p.monsters) (hfs : ∀ p, (f p).spellTraps = p.spellTraps)
    (he : (s.modifyPlayer who f).releaseWith ((pickIdxs ts (s.player who).monsters).map Monster.id) true off =
      (s.releaseWith ((pickIdxs ts (s.player who).monsters).map Monster.id) true off).modifyPlayer who f)
    (h : s.ZonesOk) :
    ((((s.modifyPlayer who f).releaseWith ((pickIdxs ts (s.player who).monsters).map Monster.id) true off).toGrave
      who (pickIdxs ts (s.player who).monsters) ban false why).detach
      (SetCard.attachedTo ((pickIdxs ts (s.player who).monsters).map Monster.id))).ZonesOk := by
  have := State.ZonesOk.tribute (s := s.releaseWith ((pickIdxs ts (s.player who).monsters).map Monster.id) true off)
    (who := who) (ts := ts) (why := why) (ban := ban) hfm hfs h.releaseWith
  rw [State.releaseWith_monsters] at this
  rw [he]
  exact this

/-- 召唤之际的怪兽回到卡组（`State.sinkSummoned`） -/
theorem State.ZonesOk.sinkSummoned {s : State} {hit : Monster → Bool} (h : s.ZonesOk) :
    (s.sinkSummoned hit).ZonesOk := by
  unfold State.sinkSummoned
  dsimp only
  split
  · exact h
  · refine h.detachGone (side := .mine) (pred := hit) (fun side' => ?_) (fun side' => ?_) rfl
    · cases side' <;> simp [State.player, State.modifyPlayer, Player.bury, Player.sink]
    · cases side' <;> simp [State.player, State.modifyPlayer, Player.bury, Player.sink]

/-- 召唤无效：召唤的怪兽离场（回到手卡或者卡组、破坏、除外），连着它们的卡也送去墓地 -/
theorem State.ZonesOk.negateSummon {s : State} {who : Side} {ids : List Nat} {flip : Bool} {f : MonsterFilter}
    {fate : Fate} (h : s.ZonesOk) : (s.negateSummon who ids flip f fate).ZonesOk := by
  unfold State.negateSummon
  split
  · dsimp only
    split
    · exact h.bounceMonster
    · exact h
  · split
    · dsimp only
      split
      · exact h.bounceMonster
      · exact h
    · exact h.sinkSummoned
  · dsimp only
    split
    · exact h.removeMonsters
    refine State.ZonesOk.addPending (h.detachGone (side := .mine)
      (pred := fun m => ids.contains m.id && f.matches who .mine m) (fun side' => ?_) (fun side' => ?_) rfl)
    · cases side' <;> simp only [State.player, State.modifyPlayer, Player.bury] <;> split <;> rfl
    · cases side' <;> simp only [State.player, State.modifyPlayer, Player.bury] <;> split <;>
        first | rfl | contradiction | (split <;> rfl)

/-- 「攻击力变成……」（`Effect.setStat`）不改变怪兽的编号 -/
theorem State.setMon_id (s : State) (who side : Side) (z : SetStat) (m : Monster) :
    (s.setMon who side z m).id = m.id := by
  unfold State.setMon
  split
  · dsimp only
    rw [Monster.negateIf_id]
    dsimp only
    rw [Monster.relevel_id, Monster.plus_id]
    unfold State.setVals
    dsimp only
    split
    · rfl
    · rfl
    · rfl
    · cases z.dfn <;> rfl
    · split
      · split <;> rfl
      · rfl
    · rfl
    · rfl
    · cases z.atk <;> cases z.dfn <;> rfl
  · rfl

theorem State.setSelf_id (s : State) (side : Side) (z : SetStat) (m x : Monster) :
    (s.setSelf side z m x).id = x.id := by
  unfold State.setSelf
  dsimp only
  split
  · rfl
  · split
    · rw [Monster.relevel_id]
      repeat' split
      all_goals rfl
    · exact Monster.lifted_id _ _ _ _ _ _

/-- 两只怪兽的等级都变成合计（`State.setBoth`）之后格子还是合法的 -/
theorem State.ZonesOk.setBoth {s : State} {z : SetStat} {t : Nat} {m : Monster} {x : Nat} (h : s.ZonesOk) :
    (s.setBoth z t m x).ZonesOk := by
  have hg : ∀ (o : Option LvOp) (own : Bool) (a : Monster), (a.relevel o own).id = a.id := fun o own a =>
    Monster.relevel_id a o own
  unfold State.setBoth
  split
  · split
    · exact State.ZonesOk.updateMonster (hg _ _) (State.ZonesOk.updateMonster (hg _ _)
        (State.ZonesOk.updateMonster (hg _ _) (State.ZonesOk.updateMonster (hg _ _) h)))
    · exact h
  · exact h

/-- 伤害步骤里对战斗的怪兽的效果（`State.brawl`）之后格子还是合法的 -/
theorem State.ZonesOk.brawl {s : State} {who : Side} {z : SetStat} {k : Fight} {src : Option Source}
    (h : s.ZonesOk) : (s.brawl who z k src).ZonesOk := by
  unfold State.brawl
  dsimp only
  generalize (if k.foe = true then who.other else who) = side
  split
  · split
    · exact State.ZonesOk.players h rfl rfl
    split
    · exact h
    · split
      · exact State.ZonesOk.players h rfl rfl
      · exact State.ZonesOk.updateMonster (fun _ => rfl) (State.ZonesOk.players h rfl rfl)
  · exact h

theorem State.ZonesOk.ite {t u : State} {b : Bool} (hu : u.ZonesOk) (ht : t.ZonesOk) :
    (if b = true then u else t).ZonesOk := by
  cases b
  · exact ht
  · exact hu

theorem State.ZonesOk.applySet {s : State} {who : Side} {z : SetStat} {r : Option Ref} {src : Option Source}
    (h : s.ZonesOk) : (s.applySet who z r src).ZonesOk := by
  have hm := fun side => State.setMon_id s who side z
  have hx := fun side m => State.setSelf_id s side z m
  unfold State.applySet
  split
  · rename_i mine opp f _ _
    dsimp only
    have h1 : (if mine = true then
        s.updateMonsters who (s.reach src who (f.matches who who)) (s.setMon who who z) else s).ZonesOk :=
      State.ZonesOk.ite (State.ZonesOk.updateMonsters (hm _) h) h
    generalize (if mine = true then _ else s) = t at h1 ⊢
    have h2 : (if opp = true then t.updateMonsters who.other (s.reach src who.other (f.matches who who.other))
        (s.setMon who who.other z) else t).ZonesOk :=
      State.ZonesOk.ite (State.ZonesOk.updateMonsters (hm _) h1) h1
    generalize (if opp = true then _ else t) = u at h2 ⊢
    refine State.ZonesOk.ite (State.ZonesOk.ite ?_ ?_) h2
    · exact State.ZonesOk.reposAll (State.ZonesOk.ite (State.ZonesOk.reposAll h2) h2)
    · exact State.ZonesOk.ite (State.ZonesOk.reposAll h2) h2
  · exact h.brawl
  · exact State.ZonesOk.updateMonsters (hm _) (State.ZonesOk.updateMonsters (hm _) h)
  · exact State.ZonesOk.updateMonster (hm _) (State.ZonesOk.updateMonster (hm _) h)
  · rename_i t x _ _ _
    split
    · rename_i side m _
      split
      · exact h.setBoth
      split
      · dsimp only
        have h1 : (if z.copy then s else
            s.updateMonster side t (s.setMon who side { z with own := z.own && t == x })).ZonesOk := by
          split
          · exact h
          · exact State.ZonesOk.updateMonster (State.setMon_id s _ _ _) h
        split
        · exact State.ZonesOk.updateMonster (hx _ _) (State.ZonesOk.updateMonster (hx _ _) h1)
        · exact h1
      · exact h
    · exact h
  · exact h

/-- 把怪兽送去墓地（`State.sendOff`）之后格子还是合法的 -/
theorem State.ZonesOk.sendOff {s : State} {who : Side} {g : Send} {id : Nat} {x : Option Source} (h : s.ZonesOk) :
    (s.sendOff who g id x).ZonesOk := by
  unfold State.sendOff
  dsimp only
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl)
      (State.ZonesOk.removeMonsters (State.ZonesOk.removeMonsters h))
  · exact State.ZonesOk.removeMonsters (State.ZonesOk.removeMonsters h)

theorem State.ZonesOk.sendMonster {s : State} {who : Side} {g : Send} {r : Option Ref} {x : Option Source}
    (h : s.ZonesOk) : (s.resolve who (.sendMonster g) r x).ZonesOk := by
  have hg : ∀ (g : Grow) (m : Monster), (m.grown g g.n).id = m.id := fun g m => m.grown_id g g.n
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | _ | _ | _ | _ | _ | _ |
    ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩⟩ <;> simp only [State.resolve] <;> try exact h
  · exact h.sendOff
  · unfold State.sendBy
    split
    · split
      · split
        · exact ((h.updateMonster (hg _)).updateMonster (hg _)).sendOff
        · exact h
      · split
        · exact h.sendOff
        · exact h
    · exact h

/-- 取除超量素材：超量怪兽还在原来的位置，素材去墓地 -/
theorem State.ZonesOk.detachMats {s : State} {who : Side} {i : Nat} {ds : List Nat} (h : s.ZonesOk) :
    (s.detachMats who i ds).ZonesOk := by
  have h1 := State.ZonesOk.updateAt (who := who) (i := i) (f := Monster.dropMats ds) (fun _ => rfl) h
  unfold State.detachMats
  split
  · exact h1.same fun side => by cases who <;> cases side <;> exact ⟨rfl, rfl⟩
  · exact h

/-- 取除几只怪兽的超量素材（`State.stripMats`） -/
theorem State.ZonesOk.stripMats {s : State} {who : Side} {ks : List Nat} (h : s.ZonesOk) :
    (s.stripMats who ks).ZonesOk :=
  State.stripMats_ind (P := State.ZonesOk) s who ks h fun _ _ _ ht => ht.detachMats

/-- 怪兽得到超量素材（`State.layOn`）：怪兽还在原来的位置 -/
theorem State.ZonesOk.layOn {s : State} {id : Nat} {cs : List (Card × Side)} (h : s.ZonesOk) :
    (s.layOn id cs).ZonesOk := by
  unfold State.layOn
  split
  · rename_i w _ _
    have h1 := State.ZonesOk.updateAt (who := w) (i := (s.player w).monsters.findIdx (·.id == id))
      (f := Monster.addMats (cs.map fun c => (c.1.layer, c.2 != w))) (fun _ => rfl) h
    exact h1.same fun side => by cases w <;> cases side <;> exact ⟨rfl, rfl⟩
  · exact h

/-- 场上的怪兽成为超量素材（`State.sinkUnder`）：它离场，连着它的卡送去墓地 -/
theorem State.ZonesOk.sinkUnder {s : State} {id : Nat} {side : Side} {m : Monster} (hm : m ∈ (s.player side).monsters)
    (h : s.ZonesOk) : (s.sinkUnder id side m).ZonesOk := by
  unfold State.sinkUnder
  refine State.ZonesOk.layOn ?_
  have hids : ∀ y ∈ ((s.player side).monsters.filter (·.id == m.id)).map Monster.id, y = m.id := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simpa using (List.mem_filter.1 hx).2
  have hmem : m.id ∈ ((s.player side).monsters.filter (·.id == m.id)).map Monster.id :=
    List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, by simp⟩, rfl⟩
  rw [← SetCard.attachedTo_same hmem hids]
  refine State.ZonesOk.detachGone (side := side) (pred := (·.id == m.id))
    (State.ZonesOk.releaseWith (ids := [m.id]) (b := true) (off := s.auraOff) h) (fun side' => ?_) (fun side' => ?_) ?_
  · cases side <;> cases side' <;> rfl
  · cases side <;> cases side' <;> rfl
  · rw [State.releaseWith_monsters]

/-- 把卡变成超量素材的效果（`State.stack`）之后格子还是合法的 -/
theorem State.ZonesOk.stack {s : State} (who : Side) (k : Stack) (r : Option Ref) (x : Option Source) (h : s.ZonesOk) :
    (s.stack who k r x).ZonesOk := by
  have hp : ∀ (side : Side) (f : Player → Player), (∀ p, (f p).monsters = p.monsters) →
      (∀ p, (f p).spellTraps = p.spellTraps) → (s.modifyPlayer side f).ZonesOk :=
    fun side f hm hs => State.ZonesOk.modifyPlayer hm hs h
  unfold State.stack
  split
  · split
    · exact h
    · split
      · split
        · refine State.ZonesOk.layOn (State.ZonesOk.noteGrave ?_)
          exact hp _ _ (fun _ => rfl) (fun _ => rfl)
        · exact h
      · split
        · rename_i hy
          split
          · exact h.sinkUnder (State.findMon_mem hy)
          · exact h
        · exact h
      · split
        · rename_i hy
          split
          · exact h.sinkUnder (State.findMon_mem hy)
          · exact h
        · exact h
      · refine State.ZonesOk.layOn ?_
        exact hp _ _ (fun _ => rfl) (fun _ => rfl)
      · split
        · refine State.ZonesOk.layOn ?_
          exact hp _ _ (fun _ => rfl) (fun _ => rfl)
        · exact h
      · split
        · refine State.ZonesOk.layOn (State.ZonesOk.noteGrave ?_)
          exact hp _ _ (fun _ => rfl) (fun _ => rfl)
        · exact h
      · dsimp only
        split
        · refine State.ZonesOk.layOn ?_
          exact State.ZonesOk.updateAt (fun _ => rfl) h
        · exact h
      · exact h
  · exact h

/-- 原本的攻击力的交换、借用（`State.barter`） -/
theorem State.ZonesOk.barter {s : State} (i j : Nat) (copy : Bool) (h : s.ZonesOk) : (s.barter i j copy).ZonesOk := by
  unfold State.barter
  split
  · split
    · split
      · exact h.updateMonster (fun _ => rfl)
      · exact State.ZonesOk.updateMonster (fun _ => rfl) (h.updateMonster (fun _ => rfl))
    · exact h
  · exact h

/-- 对象回到手卡、别的怪兽攻击力上升（`State.wreathe`） -/
theorem State.ZonesOk.wreathe {s : State} (ids : List Nat) (j : Nat) (x : Option Source) (h : s.ZonesOk) :
    (s.wreathe ids j x).ZonesOk := by
  have hz : ∀ (n : Nat) (m : Monster), (m.wreathed n).id = m.id := fun n m => by
    unfold Monster.wreathed
    split <;> rfl
  unfold State.wreathe
  exact State.ZonesOk.updateMonster (hz _) (State.ZonesOk.updateMonster (hz _) h.bounceAll)

/-- 送去墓地、对方回复基本分（`State.atone`） -/
theorem State.ZonesOk.atone {s : State} (who : Side) (id : Nat) (x : Option Source) (h : s.ZonesOk) :
    (s.atone who id x).ZonesOk := by
  unfold State.atone
  dsimp only
  split
  · split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h.removeMonsters.removeMonsters.missTiming
    · exact h.removeMonsters.removeMonsters
  · exact h.removeMonsters.removeMonsters

/-- 两个对象处理方法不同的效果的前一半（`State.kick`） -/
theorem State.ZonesOk.kick {s : State} (who : Side) (d : Duo) (a b : Marks) (x : Option Source) (h : s.ZonesOk) :
    (s.kick who d a b x).ZonesOk := by
  unfold State.kick
  dsimp only
  split
  · exact h.barter _ _ _
  · exact h.barter _ _ _
  · exact h.wreathe _ _ _
  · generalize List.filter _ (List.take 2 _) = ids
    have h1 : ∀ (l : List Nat) (t : State), t.ZonesOk → (l.foldl (fun t i => t.hideOne false i) t).ZonesOk := by
      intro l
      induction l with
      | nil => intro t ht; exact ht
      | cons i l ih => intro t ht; exact ih _ ht.hideOne
    exact h1 _ _ h
  · split
    · exact h.workGraves
    · exact h
  · exact h.bounceAll
  · exact h.updateMonsters (fun _ => rfl)
  · exact h.removeMonsters.removeMonsters.removeSpellTraps.removeSpellTraps
  · exact h.removeMonsters.removeMonsters.removeSpellTraps.removeSpellTraps

/-- 结算时再选卡的效果（`State.more`）只动手卡、卡组、墓地，超量素材，或者破坏场上的卡 -/
theorem State.ZonesOk.more {s : State} (who : Side) (m : More) (r : Option Ref) (x : Option Source) (h : s.ZonesOk) :
    (s.more who m r x).ZonesOk := by
  unfold State.more
  split
  · rename_i f to hs
    split
    · exact State.ZonesOk.addPending
        (State.ZonesOk.modifyPlayer (fun p => by cases to <;> rfl) (fun p => by cases to <;> rfl) h)
    · exact h
  · zones_tac
  · split
    · exact State.ZonesOk.modifyPlayer (fun p => by unfold Player.dupe; dsimp only; split <;> rfl)
        (fun p => by unfold Player.dupe; dsimp only; split <;> rfl) h
    · exact h
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h.atone who _ x
  · exact h.bounceAll
  · exact h.bounceAll
  · exact h.removeMonsters.removeMonsters
  · exact h.removeSpellTraps.removeSpellTraps
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · dsimp only
    split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h.removeMonsters.removeMonsters.missTiming
    · exact h.removeMonsters.removeMonsters
  · exact h.removeSpellTraps.removeSpellTraps
  · exact h.removeMonsters.removeMonsters
  · exact h.stack who _ _ x
  · exact h.stripMats.stripMats
  · split
    · split
      · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
      · exact h
    · exact h
  · split
    · exact State.ZonesOk.layOne (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
    · exact h
  · split
    · exact State.ZonesOk.layOne (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
    · exact h
  · split
    · exact State.ZonesOk.layOne
        (State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h))
    · exact h
  · split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
    · exact h
  · split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
    · exact h
  · split
    · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
    · exact h
  · dsimp only
    split <;> split
    · exact State.ZonesOk.modifyPlayer (f := fun p => p.sortTop _ _) (fun _ => rfl) (fun _ => rfl) h
    · exact h
    · exact State.ZonesOk.modifyPlayer (f := fun p => p.sortTop _ _) (fun _ => rfl) (fun _ => rfl) h
    · exact h
  · exact h.kick who _ _ _ x
  · exact h

set_option maxHeartbeats 1000000 in
theorem State.ZonesOk.resolve {s : State} (who : Side) (e : Effect) (r : Option Ref) (src : Option Source)
    (h : s.ZonesOk) :
    (s.resolve who e r src).ZonesOk := by
  cases e with
  | destroyMonsters a b f burn g =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> split <;> zones_tac
  | destroySpellTraps a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> zones_tac
  | sweep w =>
    simp only [State.resolve]
    split
    · exact State.ZonesOk.bounceAll h
    · generalize w.rule = b
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> zones_tac
  | repos a b p =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> zones_tac
  | sendMonster g => exact h.sendMonster
  | noAttacks over =>
    simp only [State.resolve]
    split
    · exact h.endBattle
    · zones_tac
  | grow g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.monster =>
      have hf : ∀ m : Monster,
          (if m.faceUp then Monster.exempted who g.immune (m.grown g (s.growBy who g)) else m).id = m.id := fun m => by
        split
        · rw [Monster.exempted_id, Monster.grown_id]
        · rfl
      exact State.ZonesOk.updateMonster hf (State.ZonesOk.updateMonster hf h)
    all_goals zones_tac
  | raise q =>
    have hf : ∀ (k : Nat) (m : Monster), (Monster.raisedBy who q k m).id = m.id := fun k m => by
      unfold Monster.raisedBy
      rw [Monster.exempted_id]
      dsimp only
      rw [Monster.negateIf_id]
      unfold Monster.raised; dsimp only; split <;> rfl
    simp only [State.resolve]
    split <;> split
    · exact State.ZonesOk.updateMonsters (hf _) (State.ZonesOk.updateMonsters (hf _) h)
    · exact State.ZonesOk.updateMonsters (hf _) h
    · exact State.ZonesOk.updateMonsters (hf _) h
    · exact h
  | setStat z => exact h.applySet
  | bounceSets a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true]
    · exact h
    · exact h.bounceSets
    · exact h.bounceSets
    · exact h.bounceSets.bounceSets
  | positions a b p =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> zones_tac
  | massRemoval a b n burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> (try split) <;> zones_tac
  | summonCard fd f pos =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    · split
      · cases fromDeck <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> (try zones_tac) <;>
          exact State.ZonesOk.summonCard h (fun _ => ⟨rfl, rfl⟩)
      · zones_tac
    · split
      · split
        · exact State.ZonesOk.addPending (State.ZonesOk.noteGrave (State.ZonesOk.summonCard h (fun _ => ⟨rfl, rfl⟩)))
        · zones_tac
      · zones_tac
  | search f lock g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    · split
      · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
      · zones_tac
    · split
      · split
        · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
        · zones_tac
      · zones_tac
  | dump f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
    · zones_tac
  | recover f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    -- 从墓地（`noteGrave`）和从除外状态（`noteBan`）一样
    all_goals
      split
      · split
        · split
          · first
            | exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
            | exact State.ZonesOk.noteBan (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
          · zones_tac
        · zones_tac
      · zones_tac
  | graves g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.graves => exact State.ZonesOk.workGraves h
    all_goals zones_tac
  | banishGrave f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    split
    · split
      · split
        · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
        · zones_tac
      · zones_tac
    · zones_tac
  | reborn own f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    all_goals
      split
      · split
        · split
          · first
            | exact State.ZonesOk.addPending (State.ZonesOk.noteGrave
                (State.ZonesOk.players (State.ZonesOk.addSpecial (by zones_tac)) rfl rfl))
            | exact State.ZonesOk.addPending (State.ZonesOk.noteBan
                (State.ZonesOk.players (State.ZonesOk.addSpecial (by zones_tac)) rfl rfl))
          · zones_tac
        · zones_tac
      · zones_tac
  | negateAttack endBattle reward =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · split
      · cases reward <;> simp only <;>
          first
          | exact State.ZonesOk.rankUp (State.ZonesOk.endAttack h)
          | (zones_tac <;> exact State.ZonesOk.endAttack h)
      · zones_tac
    · zones_tac
  | noBattleDamage =>
    simp only [State.resolve]
    split
    · exact State.ZonesOk.players h rfl rfl
    · zones_tac
  | shieldDraw n =>
    simp only [State.resolve]
    refine State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) ?_
    split
    · exact State.ZonesOk.players h rfl rfl
    · zones_tac
  | zeroAttacker =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    split
    · split
      · exact State.ZonesOk.players h rfl rfl
      · zones_tac
    · zones_tac
  | removeAttacker banish burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · zones_tac
    · split <;> (try split) <;> zones_tac
      split <;> zones_tac
  | destroySummoned k b a =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> zones_tac
  | swap f g up stuck | swapSelf | cede a loose stuck =>
    cases r with
    | none => exact h
    | some x =>
      cases x with
      | swap a z b w => exact State.ZonesOk.swapPair h
      | _ => exact h
  | swapAll => simp only [State.resolve]; exact State.ZonesOk.swapAll h
  | returnAll => simp only [State.resolve]; exact State.ZonesOk.returnAll h
  | direct =>
    cases r with
    | none => exact h
    | some x =>
      cases x with
      | monster id =>
        have hi : ∀ m : Monster, (if m.faceUp then { m with direct := true } else m).id = m.id := fun m => by
          split <;> rfl
        simp only [State.resolve]
        exact State.ZonesOk.updateMonster hi (State.ZonesOk.updateMonster hi h)
      | _ => exact h
  | ward to w =>
    cases to with
    | field f => simp only [State.resolve, State.wardBy]; zones_tac
    | now f => simp only [State.resolve, State.wardBy]; zones_tac
    | one f turn blunt up =>
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> cases turn <;>
        simp only [State.resolve, State.wardBy, ↓reduceIte, Bool.false_eq_true] <;> zones_tac
  | fusion f m =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨i, hs, fs, d, z, xs⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · split
      · split
        · exact State.ZonesOk.addPending <| State.ZonesOk.players (State.ZonesOk.addSpecial (side := who)
            (State.ZonesOk.melt h)) rfl rfl
        · zones_tac
      · zones_tac
    · zones_tac
  | fromExtra f k =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨i, hs, fs, d⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · split
      · split
        · split
          · rename_i x hx
            exact State.ZonesOk.riseOver (State.callBase_mem hx) h
          · exact State.ZonesOk.addPending <| State.ZonesOk.players (State.ZonesOk.addSpecial (side := who)
              (State.ZonesOk.modifyPlayer (f := fun p => { p with extra := p.extra.eraseIdx i })
                (fun _ => rfl) (fun _ => rfl) h)) rfl rfl
        · zones_tac
      · zones_tac
    · zones_tac
  | ritual f e m =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨fi, fhs, ffs, fdd, fz⟩ |
        ⟨i, hs, fs, d, x, xs⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · split
      · split
        · exact State.ZonesOk.addPending <| State.ZonesOk.players (State.ZonesOk.addSpecial (side := who)
            (State.ZonesOk.melt (State.ZonesOk.riteToll h))) rfl rfl
        · zones_tac
      · zones_tac
    · zones_tac
  | refill =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c, z⟩ | ⟨n, w, mo⟩ | ⟨fd, c, d⟩ | ⟨i, hs, fs, d, z⟩ | ⟨i, c, d⟩ |
        ⟨gs, us⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
    · zones_tac
  | control f nd =>
    cases r with
    | none => simp only [State.resolve]; exact h
    | some x =>
      cases x with
      | take id z =>
        simp only [State.resolve]
        generalize (if (nd.how == .give) = true then who else who.other) = old
        split
        · split
          · exact State.ZonesOk.updateMonster (Take.mark_id _ _ _ _) h.handOver
          · exact h
        · exact h
      | _ => simp only [State.resolve]; exact h
  | controlAll f =>
    simp only [State.resolve]
    exact State.ZonesOk.handAll (Take.mark_id _ _ _ _) _ h
  | giveSelf =>
    cases r with
    | none => simp only [State.resolve]; exact h
    | some x =>
      cases x with
      | monster id =>
        simp only [State.resolve]
        split
        · exact State.ZonesOk.updateMonster (Take.mark_id _ _ _ _) h.handOver
        · exact h
      | _ => simp only [State.resolve]; exact h
  | bounce f to =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try zones_tac
    all_goals split <;> first
      | with_reducible exact State.ZonesOk.bounceMonster h
      | with_reducible exact State.ZonesOk.bounceSpellTrap h
      | with_reducible exact h
  | bounceCards fs u to =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact h | exact State.ZonesOk.bounceAll h
  | tokens t n opp =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> first | exact h.addTokens | exact h
  | negateSummon f fate =>
    cases r with
    | none =>
      simp only [State.resolve]
      split
      · exact h.negateSummon
      · exact h
    | some x => simp only [State.resolve]; exact h
  | drawBanish n f =>
    simp only [State.resolve]
    exact State.ZonesOk.modifyPlayer (fun _ => by split <;> split <;> rfl) (fun _ => by split <;> split <;> rfl) h
  | swear o => simp only [State.resolve]; exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  | drawDiscard n m =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> zones_tac
  | foeDump f need =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try zones_tac
    split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
    · zones_tac
  | foeDiscard =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> (try split) <;> zones_tac
  | foeReset n => simp only [State.resolve]; split <;> zones_tac
  | dealt d gs =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> zones_tac
  | draws mine opp gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> zones_tac
  | tally n t gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> zones_tac
  | destroyCard f b n =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> zones_tac
  | lost st gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> zones_tac
  | swarm w =>
    have h0 : ((s.modifyPlayer who.other fun x => x.damage (s.takes who.other w.burn)).modifyPlayer who
        fun x => x.heal w.heal).ZonesOk :=
      State.ZonesOk.modifyPlayer (f := fun x => x.heal w.heal) (fun _ => rfl) (fun _ => rfl)
        (State.ZonesOk.modifyPlayer (f := fun x => x.damage (s.takes who.other w.burn)) (fun _ => rfl)
          (fun _ => rfl) h)
    rcases r with _ | ⟨x⟩
    · exact h0
    cases x <;> simp only [State.resolve] <;> try exact h0
    split
    · rename_i ps _
      exact State.ZonesOk.modifyPlayer (f := fun x => x.damage (State.takes _ who (w.hurt * ps.length) true))
        (fun _ => rfl) (fun _ => rfl) h0.swarmIn
    · exact h0
  | relief z =>
    simp only [State.resolve]
    split <;> split <;> zones_tac
    exact State.ZonesOk.updateMonster (fun m => Monster.relieved_id m z)
      (State.ZonesOk.updateMonster (fun m => Monster.relieved_id m z) (by zones_tac))
  | jam fs hold =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> (try split) <;> zones_tac
    exact (h.jamSets .mine _).jamSets .opp _
  | halfHurt f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> (try split) <;> (try split) <;> zones_tac
  | rouse =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact h | exact State.ZonesOk.rouse h
  | selfPos p stop =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> first
        | exact h
        | exact h.reposAt.reposAt.cancelAttack
        | exact h.reposAt.reposAt
  | redirect q =>
    cases q with
    | direct burn =>
      simp only [State.resolve, State.redirectBy]
      split
      · split
        · split
          · split
            · exact State.ZonesOk.redirect (by zones_tac)
            · exact h
          · exact h
        · exact h
      · exact h.redirect
    | _ =>
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | _ | _ | _ | _ | _ | _ | ⟨ids⟩ <;>
        simp only [State.resolve, State.redirectBy] <;> first | exact h | exact h.redirect
  | smite z =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | _ | _ | _ | _ | _ | _ |
      ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩⟩ <;>
      simp only [State.resolve, State.smiteBy] <;> first | exact h | exact h.smite
  | more m => simp only [State.resolve]; exact h.more who m r src
  | toFaceDown z => simp only [State.resolve]; exact h.hideBy who z r src
  | strikes k =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact h | exact h.strikesBy
  | pump p =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact h | exact h.pumpAt
  | foeDo k =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact h | exact h.foeDoes
  | _ =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      zones_tac

/-! ## 留在场上的卡放到场上 -/

theorem State.monster?_onField {t : State} {side : Side} {id : Nat} {m : Monster}
    (h : (t.player side).monster? id = some m) : t.onField id :=
  ⟨side, m, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem State.hasMonster_onField {t : State} {id : Nat} (h : t.hasMonster id = true) : t.onField id := by
  simp only [State.hasMonster, Bool.or_eq_true] at h
  rcases h with h | h
  · cases hm : t.me.monster? id with
    | none => simp [hm] at h
    | some m => exact State.monster?_onField (side := .mine) hm
  · cases hm : t.opp.monster? id with
    | none => simp [hm] at h
    | some m => exact State.monster?_onField (side := .opp) hm

/-- 留在场上的卡连着的怪兽在场上 -/
theorem State.attachTo_onField {t s : State} {l : Link} {a : Option Nat} (h : t.attachTo s l = some a) :
    ∀ id, a = some id → t.onField id := by
  intro id hid
  subst hid
  unfold State.attachTo at h
  split at h
  · simp at h
  split at h
  · rename_i f mid _ _
    cases h1 : t.me.monster? mid with
    | some m =>
      simp only [h1] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact State.monster?_onField (side := .mine) h1
      · contradiction
    | none =>
      cases h2 : t.opp.monster? mid with
      | some m =>
        simp only [h1, h2] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact State.monster?_onField (side := .opp) h2
        · contradiction
      | none => simp [h1, h2] at h
  · split at h
    · rename_i hok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      exact State.hasMonster_onField hok.2
    · split at h <;> simp at h
  · simp at h

/-- 发动的卡表侧表示放到场上：场地魔法先把自己原来的场地魔法送去墓地 -/
theorem State.ZonesOk.place {t : State} {who : Side} {c : Card} {src a : Option Nat} {js sp : List Nat}
    (h : t.ZonesOk) (ha : ∀ id, a = some id → t.onField id) : (t.place who c src a js sp).ZonesOk := by
  unfold State.place
  dsimp only
  generalize ht : (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else t) = t'
  have h1 : t'.ZonesOk := by
    subst ht
    split
    · exact State.ZonesOk.dropSpellTraps h
    · exact h
  have hm : ∀ side, (t'.player side).monsters = (t.player side).monsters := by
    intro side
    subst ht
    split
    · cases side <;> cases who <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
    · rfl
  have hf : c.kind.isField = true → fieldCount (t'.player who).spellTraps = 0 := by
    intro hc
    subst ht
    rw [ite_eq_left hc]
    have : ((t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false).player who).spellTraps =
        (t.player who).spellTraps.filter fun x => !(x.faceUp && x.card.kind.isField) := by
      cases who <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]
    rw [this]
    unfold fieldCount
    rw [List.countP_eq_zero]
    intro x hx
    simp only [List.mem_filter] at hx
    have := hx.2
    cases h1 : x.faceUp <;> cases h2 : x.card.kind.isField <;> simp_all
  have hon : ∀ id, t.onField id → t'.onField id := fun id ⟨side, m, hm', hid⟩ =>
    ⟨side, m, by rw [hm side]; exact hm', hid⟩
  constructor
  · intro side x hx id hid
    obtain ⟨side', m, hm', hmid⟩ : t'.onField id := by
      revert hx
      show x ∈ ((t'.modifyPlayer who fun p => { p with spellTraps := p.spellTraps ++
        [{ id := src.getD t'.nextId, card := c, faceUp := true, attached := a,
           jams := js, spent := sp }] }).player side).spellTraps → _
      rw [State.player_modifyPlayer]
      split
      · intro hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h1.attached side x hx id hid
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hon id (ha id hid)
      · intro hx
        exact h1.attached side x hx id hid
    refine ⟨side', m, ?_, hmid⟩
    show m ∈ ((t'.modifyPlayer who _).player side').monsters
    rw [State.player_modifyPlayer]
    split
    · exact hm'
    · exact hm'
  · intro side
    show fieldCount ((t'.modifyPlayer who _).player side).spellTraps ≤ 1
    rw [State.player_modifyPlayer]
    split
    · rename_i hs
      subst hs
      unfold fieldCount
      rw [List.countP_append]
      cases hc : c.kind.isField
      · simp only [List.countP_singleton, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact h1.field side
      · have := hf hc
        unfold fieldCount at this
        simp [this, hc]
    · exact h1.field side

/-- 不留在场上的卡处理完（`State.endLink`） -/
theorem State.ZonesOk.endLink {t s : State} {l : Link} (h : t.ZonesOk) : (t.endLink s l).ZonesOk := by
  unfold State.endLink
  split
  · split
    · exact h.layOn
    · split
      · exact h.layOne
      · exact State.ZonesOk.finishLink h
  · exact h

theorem State.ZonesOk.settle {t s : State} {l : Link} (h : t.ZonesOk) : (t.settle s l).ZonesOk := by
  unfold State.settle
  split
  · split
    · split
      · rename_i a ha
        split
        · exact State.ZonesOk.grab (State.ZonesOk.place h (State.attachTo_onField ha))
        · exact State.ZonesOk.place h (State.attachTo_onField ha)
      · exact State.ZonesOk.finishLink h
    · exact State.ZonesOk.endLink h
  · exact h

/-- 结算时被无效的陷阱卡：永续陷阱留在场上（不连着怪兽），别的送去墓地 -/
theorem State.ZonesOk.settleOff {s : State} {l : Link} (h : s.ZonesOk) : (s.settleOff l).ZonesOk := by
  unfold State.settleOff
  split
  · split
    · exact State.ZonesOk.place h (fun _ h => by cases h)
    · exact State.ZonesOk.finishLink h
  · exact h

/-- 「这张卡的效果」的例外只动誓约 -/
theorem State.ZonesOk.lift {s : State} (l : Link) (h : s.ZonesOk) : (s.lift l).ZonesOk := by
  unfold State.lift
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

theorem State.ZonesOk.unlift {t : State} (s : State) (l : Link) (h : t.ZonesOk) : (t.unlift s l).ZonesOk := by
  unfold State.unlift
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

/-- 对象不受影响的话（`State.fizzle`）怪兽和格子都不变 -/
theorem State.ZonesOk.resolveOn {s : State} (who : Side) (e : Effect) (r : Option Ref) (x : Source) (h : s.ZonesOk) :
    (s.resolveOn who e r x).ZonesOk := by
  unfold State.resolveOn
  split
  · unfold State.fizzle
    split
    · split
      · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
      · exact h
    · exact h
  · exact State.ZonesOk.resolve who e r (some x) h

/-- 魔法·陷阱卡处理完之后对方不受伤害（`State.spareFoe`）不改变场上的卡 -/
theorem State.ZonesOk.spareFoe {s : State} {who : Side} {c : Option Card} (h : s.ZonesOk) :
    (s.spareFoe who c).ZonesOk := by
  unfold State.spareFoe
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

theorem State.ZonesOk.setVoided {s : State} (h : s.ZonesOk) (v : Voided) : ({ s with voided := v } : State).ZonesOk :=
  State.ZonesOk.players h rfl rfl

/-- 被无效的一环离开连锁（`State.skipVoid`） -/
theorem State.ZonesOk.skipVoid {s : State} {negated : Bool} {l : Link} (h : s.ZonesOk) :
    (s.skipVoid negated l).ZonesOk := by
  unfold State.skipVoid
  split
  · exact State.ZonesOk.skipLink h
  · have h1 := State.ZonesOk.setVoided h .act
    dsimp only
    split
    · exact State.ZonesOk.skipLink h1
    · exact State.ZonesOk.skipLink h1
    · unfold State.settleVoid
      split
      · exact State.ZonesOk.finishLink h1
      · exact State.ZonesOk.settleOff h1
    · unfold State.wreckLink
      split
      · exact State.ZonesOk.addPending (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h1)
      · exact h1
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h1

theorem Player.give_field (p : Player) (to : GraveTo) (cs : List Card) :
    (p.give to cs).monsters = p.monsters ∧ (p.give to cs).spellTraps = p.spellTraps := by
  cases to <;> exact ⟨rfl, rfl⟩

theorem Player.release_field (p : Player) (x : Riser) (j : Nat) :
    (p.release x j).monsters = p.monsters ∧ (p.release x j).spellTraps = p.spellTraps := by
  unfold Player.release
  split <;> exact ⟨rfl, rfl⟩

/-- 被无效的一环的卡离开（`State.whisk`） -/
theorem State.ZonesOk.whisk {s : State} {to : Option GraveTo} {v : Link} {x : Option Source} (h : s.ZonesOk) :
    (s.whisk to v x).ZonesOk := by
  unfold State.whisk
  split
  · exact h
  · exact State.ZonesOk.modifyPlayer (fun p => (p.give_field _ _).1) (fun p => (p.give_field _ _).2) h
  · unfold State.whiskSet
    split
    · exact h.removeSpellTraps
    · exact h.removeSpellTraps
    · split
      · exact h.bounceSpellTrap
      · exact h
  · exact h
  · split
    · split
      · rename_i y _ _ j _
        exact State.ZonesOk.noteOut (State.ZonesOk.modifyPlayer
          (fun p => ((p.release y j).give_field _ _).1.trans (p.release_field y j).1)
          (fun p => ((p.release y j).give_field _ _).2.trans (p.release_field y j).2) h)
      · exact h
    · split
      · unfold State.whiskMon
        split
        · exact h.removeMonsters
        · split
          · exact h
          · exact h.bounceMonster
      · split
        · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer
            (fun p => (p.liftGrave_field _ _).1) (fun p => (p.liftGrave_field _ _).2) h)
        · exact h
      · exact h

/-- 无效的一环处理完（`State.voidLink`） -/
theorem State.ZonesOk.voidLink {t u : State} {z : Negation} {l : Link} (h : t.ZonesOk) :
    (t.voidLink u z l).ZonesOk := by
  unfold State.voidLink
  split
  · rename_i v _
    dsimp only
    have h1 : (if z.spare then t else t.whisk z.to v l.source).ZonesOk := by
      split
      · exact h
      · exact State.ZonesOk.whisk h
    refine State.ZonesOk.setVoided ?_ _
    split
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h1
    · exact h1
  · exact h

theorem State.ZonesOk.resolveBody {s : State} (neg : List Nat) (pos : Nat) (l : Link) (h : s.ZonesOk) :
    (s.resolveBody neg pos l).1.ZonesOk := by
  unfold State.resolveBody
  split
  · exact State.ZonesOk.skipVoid h
  · split
    · exact State.ZonesOk.settleOff h
    · split
      · exact State.ZonesOk.unlift _ _ (State.ZonesOk.resolveOn _ _ _ _ (State.ZonesOk.lift l h))
      · split
        · rename_i z _ victim _ _ _
          refine State.ZonesOk.finishLink (State.ZonesOk.voidLink ?_)
          have hb : (if z.bribe = true then s.modifyPlayer victim (·.draw 1) else s).ZonesOk := by
            split
            · zones_tac
            · exact h
          split
          · exact State.ZonesOk.destroyFaceUp hb
          · exact hb
        · refine State.ZonesOk.finishLink (State.ZonesOk.voidLink ?_)
          split
          · exact State.ZonesOk.destroyFaceUp h
          · exact h
        · exact State.ZonesOk.settle
            (State.ZonesOk.unlift _ _
              (State.ZonesOk.spareFoe (State.ZonesOk.resolveOn _ _ _ _ (State.ZonesOk.lift l h))))

theorem State.ZonesOk.stopAttack {s : State} (h : s.ZonesOk) : s.stopAttack.ZonesOk := by
  unfold State.stopAttack
  split
  · split
    · split
      · exact State.ZonesOk.players h rfl rfl
      · split
        · exact State.ZonesOk.players h rfl rfl
        · exact h
    · exact h
  · exact h

/-- 「离场的场合除外」的卡除外不改变场上的卡 -/
theorem State.ZonesOk.outcast {s : State} (h : s.ZonesOk) : s.outcast.ZonesOk :=
  State.ZonesOk.modifyPlayer Player.outcast_monsters Player.outcast_spellTraps
    (State.ZonesOk.modifyPlayer Player.outcast_monsters Player.outcast_spellTraps h)

/-- 把自己特殊召唤：场上多一只怪兽 -/
theorem State.ZonesOk.riseUp {s : State} {who : Side} {x : Riser} (h : s.ZonesOk) : (s.riseUp who x).ZonesOk := by
  unfold State.riseUp
  split
  · split
    · exact State.ZonesOk.addPending (State.ZonesOk.noteOut (State.ZonesOk.players (State.ZonesOk.addSpecial
        (State.ZonesOk.modifyPlayer (fun p => by unfold Player.release; split <;> rfl)
          (fun p => by unfold Player.release; split <;> rfl) h)) rfl rfl))
    · exact h
  · exact h

theorem State.ZonesOk.riseOff {s : State} {who : Side} {x : Riser} (h : s.ZonesOk) : (s.riseOff who x).ZonesOk := by
  unfold State.riseOff
  split
  · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

theorem State.ZonesOk.riseVoid {s : State} {who : Side} {x : Riser} (h : s.ZonesOk) :
    (s.riseVoid who x).ZonesOk := by
  unfold State.riseVoid
  split
  · exact h.riseOff
  · split
    · exact (h.setVoided .act).riseOff
    · exact h.setVoided .act

theorem State.ZonesOk.riseBody {s : State} (neg : List Nat) (pos : Nat) (l : Link) (x : Riser) (h : s.ZonesOk) :
    (s.riseBody neg pos l x).1.ZonesOk := by
  unfold State.riseBody
  split
  · exact h
  · split
    · exact h.riseVoid
    · split
      · exact h
      · dsimp only
        refine State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) ?_
        split
        · split
          · exact h
          · split
            · exact State.ZonesOk.riseUp (State.ZonesOk.resolveBody neg pos l h)
            · exact State.ZonesOk.resolveBody neg pos l h
        · split
          · exact State.ZonesOk.resolveBody neg pos l (State.ZonesOk.riseUp h)
          · exact h

theorem State.ZonesOk.linkBody {s : State} (neg : List Nat) (pos : Nat) (l : Link) (h : s.ZonesOk) :
    (s.linkBody neg pos l).1.ZonesOk := by
  unfold State.linkBody
  split
  · exact State.ZonesOk.riseBody neg pos l _ h
  · exact State.ZonesOk.resolveBody neg pos l h

/-! ## 战斗 -/

theorem State.ZonesOk.fight {s : State} (b : Attack) (a d : Monster) (h : s.ZonesOk) :
    (s.fight b a d).ZonesOk := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;> zones_tac

theorem State.ZonesOk.damageCalc {s : State} (b : Attack) (h : s.ZonesOk) : (s.damageCalc b).ZonesOk := by
  unfold State.damageCalc
  split
  · split
    · zones_tac
    · split
      · exact State.ZonesOk.fight _ _ _ h
      · exact h
  · exact h

theorem State.ZonesOk.of_damageCalc {u t : State} {b : Attack} (h : u.ZonesOk)
    (hme : t.me = (u.damageCalc b).me) (hopp : t.opp = (u.damageCalc b).opp) : t.ZonesOk :=
  State.ZonesOk.players (State.ZonesOk.damageCalc b h) hme hopp

/-- 要被战斗破坏的怪兽先留在场上的伤害计算（`State.fightHeld`、`State.strike`） -/
theorem State.ZonesOk.fightHeld {s : State} (b : Attack) (a d : Monster) (h : s.ZonesOk) :
    (s.fightHeld b a d).ZonesOk := by
  unfold State.fightHeld
  split <;> dsimp only <;> (repeat' split) <;> zones_tac

theorem State.ZonesOk.strike {s : State} (b : Attack) (h : s.ZonesOk) : (s.strike b).ZonesOk := by
  have key : ∀ (t : State) (o : Option Attack), t.ZonesOk → ({ t with battle := o } : State).ZonesOk :=
    fun _ _ ht => State.ZonesOk.players ht rfl rfl
  unfold State.strike
  refine key _ _ ?_
  split
  · split
    · zones_tac
    · exact State.ZonesOk.fightHeld _ _ _ h
    · exact h
  · exact h

/-- 马上进行伤害计算（`State.calcNow`） -/
theorem State.ZonesOk.calcNow {s : State} (b : Attack) (h : s.ZonesOk) : (s.calcNow b).ZonesOk :=
  State.ZonesOk.notice (State.ZonesOk.addPending (State.ZonesOk.strike b (h.hush b)))

/-- 特殊召唤之后改变攻击对象、马上进行伤害计算（`State.lureTo`、`State.lured`） -/
theorem State.ZonesOk.lureTo {s : State} (x : Source) (z : Lure) (id : Nat) (h : s.ZonesOk) :
    (s.lureTo x z id).ZonesOk := by
  unfold State.lureTo
  split
  · split
    · split
      · exact State.ZonesOk.calcNow _ (State.ZonesOk.players h rfl rfl)
      · dsimp only
        split
        · exact (State.ZonesOk.missTiming h.redirect).applySet
        · exact h.redirect
    · exact h
  · exact h

theorem State.ZonesOk.lured {s : State} (n : Nat) (l : Link) (h : s.ZonesOk) : (s.lured n l).ZonesOk := by
  unfold State.lured
  split
  · exact State.ZonesOk.lureTo _ _ _ h
  · exact h

/-- 给与攻击力的差的伤害、攻击力上升那个差（`State.gapBurn`） -/
theorem State.ZonesOk.gapBurn {s : State} (who : Side) (x : Option (Side × Monster)) (id : Option Nat) (h : s.ZonesOk) :
    (s.gapBurn who x id).ZonesOk := by
  have hz : ∀ (d : Nat) (m : Monster), (if m.faceUp then m.plus d true else m).id = m.id := fun d m => by
    split <;> rfl
  have hd : ∀ n : Nat, (s.modifyPlayer who.other (·.damage n)).ZonesOk := fun n =>
    State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  unfold State.gapBurn
  split
  · dsimp only
    split
    · split
      · exact hd _
      · exact State.ZonesOk.updateMonster (hz _) (State.ZonesOk.updateMonster (hz _) (hd _))
    · exact hd _
  · exact h

/-- 接着处理的后半句（`State.goNext`、`State.followed`） -/
theorem State.ZonesOk.goNext {t : State} (s : State) (l : Link) (n : Next) (h : t.ZonesOk) :
    (t.goNext s l n).ZonesOk := by
  unfold State.goNext
  split
  · exact State.ZonesOk.resolveOn _ _ _ _ h
  · split
    · split <;> exact State.ZonesOk.resolveOn _ _ _ _ h
    · exact h
  · exact State.ZonesOk.resolveOn _ _ _ _ h
  · split
    · exact State.ZonesOk.resolveOn _ _ _ _ h
    · exact h
  · split
    · exact State.ZonesOk.resolveOn _ _ _ _ h
    · exact h
  · split
    · exact State.ZonesOk.resolveOn _ _ _ _ h
    · exact h
  · split
    · split
      · exact State.ZonesOk.noteGrave (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
      · exact h
    · exact h
  · zones_tac
  · exact h.gapBurn _ _ _
  · exact h

theorem State.ZonesOk.followed {t : State} (s : State) (neg : List Nat) (pos : Nat) (l : Link) (h : t.ZonesOk) :
    (t.followed s neg pos l).ZonesOk := by
  unfold State.followed
  split
  · split
    · exact h
    · split
      · dsimp only
        split
        · exact h
        · exact State.ZonesOk.mournFrom (State.ZonesOk.goNext s l _ (State.ZonesOk.missTiming h)) _ _
      · exact State.ZonesOk.mournFrom (State.ZonesOk.goNext s l _ h) _ _
  · exact h

/-- 处理完以后的「这回合自己不能……」（`State.vowed`）：场上的卡不变 -/
theorem State.ZonesOk.vowed {t : State} (s : State) (neg : List Nat) (pos : Nat) (l : Link) (h : t.ZonesOk) :
    (t.vowed s neg pos l).ZonesOk := by
  unfold State.vowed
  split
  · split
    · exact h
    · exact State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  · exact h

theorem State.ZonesOk.resolveLink {s : State} (neg : List Nat) (pos : Nat) (l : Link) (h : s.ZonesOk) :
    (s.resolveLink neg pos l).1.ZonesOk :=
  State.ZonesOk.silence <| State.ZonesOk.stopAttack <| State.ZonesOk.regrip <| State.ZonesOk.addPending <|
    State.ZonesOk.vowed _ _ _ _ <| State.ZonesOk.followed _ _ _ _ <| State.ZonesOk.forget <|
      State.ZonesOk.notice <| State.ZonesOk.lured _ _ <|
        State.ZonesOk.linkBody neg pos l (State.ZonesOk.missTiming h)

/-- 要被战斗破坏的怪兽开始被战斗破坏（`State.fall`）：场上的卡不变 -/
theorem State.ZonesOk.fall {s : State} (h : s.ZonesOk) : s.fall.ZonesOk :=
  State.ZonesOk.updateMonsters (fun _ => rfl) (State.ZonesOk.updateMonsters (fun _ => rfl) h)

/-- 伤害计算后诱发的效果处理完之后的战斗破坏（`State.battleBreak`） -/
theorem State.ZonesOk.battleBreak {s : State} (b : Attack) (h : s.ZonesOk) : (s.battleBreak b).ZonesOk := by
  have h1 : ∀ (t : State) (side : Side) (pred : Monster → Bool) (k : Bool),
      t.ZonesOk → (if k then t.removeMonsters side pred else t).ZonesOk := by
    intro t side pred k ht
    split
    · exact State.ZonesOk.removeMonsters ht
    · exact ht
  unfold State.battleBreak
  dsimp only
  split
  · exact State.ZonesOk.destroying (State.ZonesOk.destroying (h1 _ _ _ _ (h1 _ _ _ _ h)))
  · exact h1 _ _ _ _ (h1 _ _ _ _ h)

/-- 伤害步骤结束、战斗之后的窗口（`State.concludes`、`State.afterBattle`）：场上的卡不变 -/
theorem State.ZonesOk.concludes {s : State} {b : Attack} {a d : Option Monster} (h : s.ZonesOk) :
    (s.concludes b a d).ZonesOk := by
  have h1 : ((s.mourn.endDamageStep b).rerun a d).ZonesOk :=
    State.ZonesOk.rerun (State.ZonesOk.endDamageStep (State.ZonesOk.mourn h))
  unfold State.concludes
  dsimp only
  split
  · exact h1
  · exact State.ZonesOk.addPending (State.ZonesOk.players h1 rfl rfl)

theorem State.ZonesOk.afterBattle {s : State} {lost : List Lost} (h : s.ZonesOk) : (s.afterBattle lost).ZonesOk := by
  unfold State.afterBattle
  split
  · exact State.ZonesOk.players h rfl rfl
  · split
    · exact State.ZonesOk.players h rfl rfl
    · exact h.lull

/-- 进入伤害计算之前（`State.enterCalc`）：场上的卡不变 -/
theorem State.ZonesOk.enterCalc {s : State} (b : Attack) (h : s.ZonesOk) : (s.enterCalc b).ZonesOk := by
  unfold State.enterCalc
  split
  · exact State.ZonesOk.players (t := s.openStep b)
      (State.ZonesOk.modifyPlayer (side := .mine) (f := (·.spend 1)) (fun _ => rfl) (fun _ => rfl) h) rfl rfl
  · exact State.ZonesOk.players h rfl rfl

/-- 伤害步骤开始时：场上的卡不变 -/
theorem State.ZonesOk.battleStart {s : State} (b : Attack) (h : s.ZonesOk) : (s.battleStart b).ZonesOk := by
  unfold State.battleStart
  dsimp only
  split
  · exact h.enterCalc b
  · exact State.ZonesOk.players h rfl rfl

/-- 重新选择攻击对象的窗口打开：场上的卡不变 -/
theorem State.ZonesOk.replay {s : State} (h : s.ZonesOk) : s.replay.ZonesOk :=
  State.ZonesOk.players (t := s.replay)
    (State.ZonesOk.modifyPlayer (side := .mine) (f := (·.spend 1)) (fun _ => rfl) (fun _ => rfl) h) rfl rfl

/-- 改变了攻击对象之后打开窗口（`State.realign`）：场上的卡不变 -/
theorem State.ZonesOk.realign {s : State} (b : Attack) (h : s.ZonesOk) : (s.realign b).ZonesOk :=
  State.ZonesOk.players (t := s.realign b)
    (State.ZonesOk.modifyPlayer (side := .mine) (f := (·.spend 1)) (fun _ => rfl) (fun _ => rfl) h) rfl rfl

theorem State.ZonesOk.afterChain {s : State} (h : s.ZonesOk) : s.afterChain.ZonesOk := by
  unfold State.afterChain
  split
  · exact State.ZonesOk.players h rfl rfl
  · have hx : ({ s with battle := none } : State).lull.ZonesOk :=
      (State.ZonesOk.players (t := { s with battle := none }) h rfl rfl).lull
    split
    · exact h.lull
    · rename_i b _
      split
      · exact State.ZonesOk.players h rfl rfl
      · split
        · split
          · split
            · exact h.replay
            · exact hx
          · split
            · split
              · exact h.realign _
              · exact State.ZonesOk.battleStart _ h
            · exact hx
        · split
          · exact h.enterCalc b
          · exact (State.ZonesOk.endDamageStep h).lull
        · split
          · exact State.ZonesOk.players h rfl rfl
          · exact (State.ZonesOk.endDamageStep h).lull
        · dsimp only
          split
          · exact State.ZonesOk.players (State.ZonesOk.calcNow b h) rfl rfl
          · exact State.ZonesOk.afterBattle (State.ZonesOk.concludes (State.ZonesOk.damageCalc b (h.hush b)))
        · exact State.ZonesOk.afterBattle (State.ZonesOk.concludes (State.ZonesOk.battleBreak b h.fall))
        · exact hx

theorem State.ZonesOk.openWindow {s : State} {ev : Event} (h : s.ZonesOk) : (s.openWindow ev).ZonesOk :=
  h.players rfl rfl

theorem State.ZonesOk.summonSuccess {s : State} {id : Nat} (h : s.ZonesOk) : (s.summonSuccess id).ZonesOk :=
  h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.afterWindow {s : State} (h : s.ZonesOk) (w : Option Event) : (s.afterWindow w).ZonesOk := by
  unfold State.afterWindow
  split
  · exact State.ZonesOk.players h rfl rfl
  · exact h.afterChain

/-- 召唤之际的窗口关闭：召唤成功的话打开「召唤成功时」的窗口，全部被无效的话 `afterChain`。场上的卡不变 -/
theorem State.ZonesOk.finishSummon {s : State} {ids : List Nat} {kind : SumKind} {later fires : List Pend}
    (h : s.ZonesOk) : (s.finishSummon ids kind later fires).ZonesOk := by
  unfold State.finishSummon
  cases kind <;> dsimp only <;> split <;>
    first
    | exact State.ZonesOk.afterChain (State.ZonesOk.addPending (h.players rfl rfl))
    | (apply State.ZonesOk.openWindow; apply State.ZonesOk.addPending
       apply State.ZonesOk.modifyPlayer (by intro; rfl) (by intro; rfl); exact h.players rfl rfl)
    | (apply State.ZonesOk.summonSuccess; apply State.ZonesOk.addPending
       apply State.ZonesOk.modifyPlayer (by intro; rfl) (by intro; rfl); exact h.players rfl rfl)

/-- 召唤的最后：可以被无效的话打开召唤之际的窗口（`State.beginSummon`：场上的卡和 `t` 一样） -/
theorem State.ZonesOk.endSummon {s0 t y : State} {b : Bool} {ids : List Nat} {kind : SumKind} {fires : List Pend}
    (ht : t.ZonesOk) (hy : y.ZonesOk) : (if b then s0.beginSummon t ids kind fires else y).ZonesOk := by
  cases b
  · exact hy
  · exact ht.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

theorem State.ZonesOk.endSummon' {s0 t : State} {b : Bool} {ids : List Nat} {kind : SumKind} {fires ps : List Pend}
    {ev : Event} (ht : t.ZonesOk) :
    (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).ZonesOk :=
  State.ZonesOk.endSummon ht ht.addPending.openWindow

theorem State.ZonesOk.resolveFrom (ls : List Link) :
    ∀ {s : State} (neg : List Nat), s.ZonesOk → (s.resolveFrom neg ls).ZonesOk := by
  induction ls with
  | nil =>
    intro s neg h
    simp only [State.resolveFrom]
    split
    · exact State.ZonesOk.finishSummon (State.ZonesOk.players h rfl rfl)
    · refine State.ZonesOk.afterWindow ?_ _
      exact State.ZonesOk.players h rfl rfl
  | cons l ls ih =>
    intro s neg h
    rw [State.resolveFrom_cons]
    split
    · exact State.ZonesOk.players h rfl rfl
    · have hr := State.ZonesOk.resolveLink neg ls.length l
        (State.ZonesOk.players (t := { s with chain := l :: ls }) h rfl rfl)
      split
      · exact State.ZonesOk.players hr rfl rfl
      · exact ih _ hr

/-- 记下「连击」怪兽（`State.markCombo`）：怪兽的编号不变 -/
theorem State.ZonesOk.markCombo {s : State} (h : s.ZonesOk) : s.markCombo.ZonesOk := by
  unfold State.markCombo
  split
  · refine h.mono (fun side' => ?_) (fun i ⟨side', m, hm, hid⟩ => ?_)
    · cases side' <;> exact List.Sublist.refl _
    · cases side'
      · refine ⟨.mine, _, List.mem_map_of_mem hm, ?_⟩
        (repeat' split) <;> exact hid
      · exact ⟨.opp, m, hm, hid⟩
  · exact h

theorem State.ZonesOk.closeWindow {s : State} (h : s.ZonesOk) : s.closeWindow.ZonesOk :=
  State.ZonesOk.resolveFrom s.chain [] h.markCombo

theorem State.ZonesOk.goOn {s : State} (neg : List Nat) (l : Link) (ls : List Link) (h : s.ZonesOk) :
    (s.goOn neg l ls).ZonesOk := by
  unfold State.goOn
  split
  · exact State.ZonesOk.players h rfl rfl
  · have hr := State.ZonesOk.resolveLink neg ls.length l h
    dsimp only
    split
    · exact State.ZonesOk.players hr rfl rfl
    · exact State.ZonesOk.resolveFrom _ _ hr

theorem State.ZonesOk.chooseStep {s x : State} {neg : List Nat} {t : Option Target} (h : s.ZonesOk)
    (hx : s.chooseStep neg t = some x) : x.ZonesOk := by
  unfold State.chooseStep at hx
  split at hx
  · split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      exact State.ZonesOk.resolveFrom _ _ h
    · split at hx
      · simp only [Option.some.injEq] at hx
        subst hx
        exact h.goOn _ _ _
      · contradiction
  · contradiction

/-! ## 每一步 -/

theorem State.ZonesOk.pass {s x : State} (h : s.ZonesOk) (hx : s.pass = some x) : x.ZonesOk := by
  unfold State.pass at hx
  split at hx
  · contradiction
  · split at hx
    · contradiction
    · simp only [Option.some.injEq] at hx
      subst hx
      exact State.ZonesOk.closeWindow (State.ZonesOk.players h rfl rfl)
  · split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      exact State.ZonesOk.players h rfl rfl
    · simp only [Option.some.injEq] at hx
      subst hx
      exact State.ZonesOk.closeWindow h

theorem State.ZonesOk.reattack {s x : State} {i : Nat} {t : Option Nat} (h : s.ZonesOk)
    (hx : s.reattack i t = some x) : x.ZonesOk := by
  unfold State.reattack at hx
  split at hx
  · split at hx
    · split at hx
      · simp only [Option.some.injEq] at hx
        subst hx
        exact State.ZonesOk.players h rfl rfl
      · contradiction
    · contradiction
  · contradiction

theorem Player.payFor_zones (p : Player) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) :
    List.Sublist (p.payFor fromHand i c d).spellTraps p.spellTraps ∧
      (p.payFor fromHand i c d).monsters = p.monsters := by
  have h1 := Cost.pay_spellTraps c.kind.cost d (p.leave fromHand i c)
  have h2 := (Cost.pay_frame c.kind.cost d (p.leave fromHand i c)).2.2
  have h3 := (Player.leave_frame p fromHand i c).2.2
  have hs : ∀ (q : Player) n, (q.spend n).spellTraps = q.spellTraps := fun _ _ => rfl
  unfold Player.payFor
  rw [Player.swear_spellTraps, Player.swear_monsters, Player.lockName_spellTraps, Player.lockName_monsters, hs,
    Player.spend_monsters, h1, h2, h3]
  refine ⟨?_, rfl⟩
  unfold Player.leave
  cases fromHand
  · exact List.eraseIdx_sublist _ _
  · simp only [↓reduceIte]
    split <;> exact List.Sublist.refl _

theorem State.ZonesOk.normalSummon {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.ZonesOk) (hx : s.normalSummon i ts pos = some x) : x.ZonesOk := by
  unfold State.normalSummon at hx
  split at hx
  · split at hx
    · split at hx
      · split at hx
        · simp only [Option.some.injEq] at hx
          subst hx
          rename_i c _ _ spec _ _
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters, normalSummoned := true,
                     summonedUp := p.summonedUp || pos != .faceDown }
          let ids := (pickIdxs ts s.me.monsters).map Monster.id
          let s2 := (((s1.releaseWith ids true s.auraOff).toGrave .mine (pickIdxs ts s.me.monsters) false
            false).detach (SetCard.attachedTo ids)).mourn
          have h2 : s2.ZonesOk := State.ZonesOk.mourn
            (State.ZonesOk.tributeRelease (who := .mine) (off := s.auraOff) (fun _ => rfl) (fun _ => rfl) rfl h)
          have h3 := State.ZonesOk.players (t := { s2.missTiming.modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++ [s.newNormal c spec ts pos] } with
              nextId := s.nextId + 1 })
            (State.ZonesOk.addMonster (State.ZonesOk.missTiming h2)) rfl rfl
          split
          · exact State.ZonesOk.endSummon h3 (State.ZonesOk.summonSuccess (State.ZonesOk.addPending h3))
          · split
            · exact State.ZonesOk.players h3 rfl rfl
            · exact h3
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 同调、超量、连接召唤：素材离场（超量召唤的素材不送去墓地），连着它们的卡送去墓地 -/
theorem State.ZonesOk.extraSummon {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.ZonesOk) (hx : s.extraSummon i ts d z = some x) : x.ZonesOk := by
  unfold State.extraSummon at hx
  split at hx
  · split at hx
    · rename_i c _
      split at hx
      · rename_i spec _
        split at hx
        · dsimp only at hx
          split at hx
          · simp only [Option.some.injEq] at hx
            subst hx
            have h1 : (s.markOver c spec (pickIdxs ts s.me.monsters)).ZonesOk :=
              h.same fun side => by rw [State.markOver_player]; exact ⟨rfl, rfl⟩
            have h2 := State.ZonesOk.tributeRelease (s := s.markOver c spec (pickIdxs ts s.me.monsters)) (who := .mine)
              (ts := ts) (off := s.auraOff) (why := .material) (ban := false)
              (f := fun p => { p with extra := p.extra.eraseIdx i, monsters := dropIdxs ts p.monsters })
              (fun _ => rfl) (fun _ => rfl) rfl h1
            rw [State.markOver_player] at h2
            refine State.ZonesOk.endSummon'
              (State.ZonesOk.notice (State.ZonesOk.players (State.ZonesOk.addSpecial (side := .mine) ?_) rfl rfl))
            split
            · exact h2.same fun side => by cases side <;> exact ⟨rfl, rfl⟩
            · exact State.ZonesOk.missTiming (State.ZonesOk.mourn h2)
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 支付起动效果、诱发即时效果的代价 -/
theorem State.ZonesOk.payCost {s : State} {who : Side} {i : Nat} {use : Monster → Monster} {ts : List Nat}
    {why : Gone} (hu : ∀ m, (use m).id = m.id) (h : s.ZonesOk) : (s.payCost who i use ts why).ZonesOk := by
  unfold State.payCost
  dsimp only
  refine State.ZonesOk.mourn ?_
  have h1 := State.ZonesOk.updateAt (who := who) (i := i) hu h
  have := State.ZonesOk.tributeRelease (who := who) (ts := ts) (off := s.auraOff) (why := why) (ban := why == .exiled)
    (f := fun p => { p with monsters := dropIdxs ts p.monsters }) (fun _ => rfl) (fun _ => rfl) (by cases who <;> rfl) h1
  cases who <;> exact this

/-- 作为代价的卡回到手卡（`State.payBack`）之后格子还是合法的 -/
theorem State.ZonesOk.payBack {s : State} {who : Side} {ids : List Nat} {to : Home} (h : s.ZonesOk) :
    (s.payBack who ids to).ZonesOk := by
  refine State.payBack_ind (P := State.ZonesOk) s who ids h (fun t id h => ?_) (fun _ h => State.ZonesOk.mourn h)
  have h1 : (t.modifyPlayer who (·.spend 1)).ZonesOk := State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h
  unfold State.payBackOne
  split
  · exact h
  · dsimp only
    split
    · exact h1.bounceSpellTrap
    · exact h1.bounceMonster
    · exact h1

/-- 从手卡、场上、卡组里选的代价（`State.payPick`）之后格子还是合法的 -/
theorem State.ZonesOk.payPick {s : State} {who : Side} {k : PickCost} {d : List Nat} (h : s.ZonesOk) :
    (s.payPick who k d).ZonesOk := by
  have h1 : (if (picksIn 0 d).isEmpty then s else s.payCost who 0 id (picksIn 0 d) k.how.gone).ZonesOk := by
    split
    · exact h
    · exact State.ZonesOk.payCost (fun _ => rfl) h
  unfold State.payPick
  split
  · exact h.payBack
  · dsimp only
    split
    · exact h1
    · exact State.ZonesOk.mourn (State.ZonesOk.removeSpellTraps h1)

/-- 作为代价解放怪兽、把场上的卡送去墓地（`State.payTributes`）之后格子还是合法的 -/
theorem State.ZonesOk.payTributes {s : State} {who : Side} {c : Cost} {d : List Nat} (h : s.ZonesOk) :
    (s.payTributes who c d).ZonesOk := by
  cases c with
  | tribute n f a b => exact State.ZonesOk.payCost (fun _ => rfl) h
  | sendST n f u m => exact State.ZonesOk.mourn (State.ZonesOk.removeSpellTraps h)
  | pick k => exact State.ZonesOk.payPick h
  | detach n => exact h.stripMats
  | _ => exact h

theorem State.ZonesOk.activateFrom {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} (h : s.ZonesOk) (hx : s.activateFrom fromHand i t d = some x) : x.ZonesOk := by
  unfold State.activateFrom at hx
  split at hx
  · contradiction
  · unfold State.activateCard at hx
    split at hx
    · contradiction
    · split at hx
      · split at hx
        · contradiction
        · split at hx
          · contradiction
          · simp only [Option.some.injEq] at hx
            subst hx
            unfold State.pushLink
            dsimp only
            exact State.ZonesOk.players (State.ZonesOk.oust (State.ZonesOk.payTributes (State.ZonesOk.modifyPlayer'
              (fun p => (Player.payFor_zones p _ _ _ _).2) (fun p => (Player.payFor_zones p _ _ _ _).1) h))) rfl rfl
      · contradiction

/-- 用掉「会让局面变大的效果」的次数，场上的卡不变 -/
theorem State.ZonesOk.spend {s : State} {side : Side} {n : Nat} (h : s.ZonesOk) :
    (s.modifyPlayer side (·.spend n)).ZonesOk :=
  State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h

/-- 作为怪兽的效果的代价，场上的魔法·陷阱卡离场（`State.dropSets`）之后格子还是合法的 -/
theorem State.ZonesOk.dropSets {s : State} {who : Side} {ids : List Nat} {ban : Bool} (h : s.ZonesOk) :
    (s.dropSets who ids ban).ZonesOk := by
  unfold State.dropSets
  split
  · exact h
  · exact State.ZonesOk.mourn (State.ZonesOk.removeSpellTraps h)

/-- 支付怪兽的效果的代价（`State.payAct`）之后格子还是合法的 -/
theorem State.ZonesOk.payAct {s : State} {who : Side} {i n : Nat} {use : Monster → Monster} {c : IgnCost}
    {ts : List Nat} (hu : ∀ m, (use m).id = m.id) (h : s.ZonesOk) : (s.payAct who i n use c ts).ZonesOk :=
  have h1 : (s.payOut who i n use c ts).ZonesOk :=
    (State.ZonesOk.payCost hu (State.ZonesOk.modifyPlayer (Cost.pay_monsters c.handCost ts)
      (Cost.pay_spellTraps c.handCost ts) h.spend).detachMats).dropSets
  h1.payBack

theorem State.ZonesOk.payIgn {s : State} {i : Nat} {g : IgnAbility} {ts : List Nat} (h : s.ZonesOk) :
    (s.payIgn i g ts).ZonesOk :=
  State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) (h.payAct (use := g.use) (fun _ => rfl))

/-- 发动诱发即时效果：支付代价，加入连锁 -/
theorem State.ZonesOk.quickEffect {s x : State} {i : Nat} {t : Option Target} {ds : List Nat} (h : s.ZonesOk)
    (hx : s.quickEffect i t ds = some x) : x.ZonesOk := by
  unfold State.quickEffect at hx
  dsimp only at hx
  cases hm : (s.player s.priority).monsters[i]? with
  | none => simp [hm] at hx
  | some m =>
    rw [hm] at hx
    simp only at hx
    cases hq : m.spec.quick with
    | none => simp [hq] at hx
    | some q =>
      rw [hq] at hx
      simp only at hx
      have h3 : (s.payQuick s.priority i q ds).ZonesOk := h.payAct (use := q.use) (fun _ => rfl)
      split at hx
      · split at hx
        · split at hx
          · simp only [Option.some.injEq] at hx
            subst hx
            exact State.ZonesOk.players h3 rfl rfl
          · contradiction
        · contradiction
      · contradiction

/-- 留在墓地的卡放回墓地：怪兽区、魔法与陷阱区不变 -/
theorem Player.graveAgain_monsters (p : Player) (c : Card) (g : GraveFx) :
    (p.graveAgain c g).monsters = p.monsters := by
  unfold Player.graveAgain
  split <;> rfl

theorem Player.graveAgain_spellTraps (p : Player) (c : Card) (g : GraveFx) :
    (p.graveAgain c g).spellTraps = p.spellTraps := by
  unfold Player.graveAgain
  split <;> rfl

/-- 发动墓地的效果：墓地的卡除外（或者留在墓地）、支付代价（丢弃手卡之类），场上只会有作为代价的卡离开 -/
theorem State.ZonesOk.activateGrave {s x : State} {i : Nat} {t : Option Target} {d : List Nat} (h : s.ZonesOk)
    (hx : s.activateGrave i t d = some x) : x.ZonesOk := by
  unfold State.activateGrave at hx
  dsimp only at hx
  split at hx
  · contradiction
  · rename_i c _
    split at hx
    · contradiction
    · rename_i g _
      have h1 : (s.gravePaid i c g d).ZonesOk :=
        State.ZonesOk.modifyPlayer (fun p => Player.graveAgain_monsters p c g)
          (fun p => Player.graveAgain_spellTraps p c g) (State.ZonesOk.payTributes (State.ZonesOk.modifyPlayer
            (fun p => Cost.pay_monsters g.cost d (p.fromGrave i c g))
            (fun p => Cost.pay_spellTraps g.cost d (p.fromGrave i c g)) h))
      split at hx
      · split at hx
        · contradiction
        · split at hx
          · simp only [Option.some.injEq] at hx
            subst hx
            exact State.ZonesOk.players h1 rfl rfl
          · contradiction
      · contradiction

/-- 记下用过了的卡（`Player.tap`）还在原来的地方：连着的怪兽、场地魔法的张数都不变；盖放的卡发动的话离开那里 -/
theorem Player.tap_zones (p : Player) (i k : Nat) :
    (∀ c ∈ (p.tap i k).spellTraps, ∃ c' ∈ p.spellTraps, c'.attached = c.attached) ∧
      fieldCount (p.tap i k).spellTraps ≤ fieldCount p.spellTraps := by
  have h : ∀ (l : List SetCard) (j : Nat),
      (∀ c ∈ updateAt (fun c => { c with spent := k :: c.spent }) l j, ∃ c' ∈ l, c'.attached = c.attached) ∧
        fieldCount (updateAt (fun c => { c with spent := k :: c.spent }) l j) = fieldCount l := by
    intro l
    induction l with
    | nil => exact fun j => ⟨fun c hc => by simp [updateAt] at hc, rfl⟩
    | cons a l ih =>
      intro j
      cases j with
      | zero =>
        refine ⟨fun c hc => ?_, by simp only [fieldCount, updateAt, List.countP_cons]⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨a, List.mem_cons_self, rfl⟩
        · exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
      | succ j =>
        obtain ⟨h1, h2⟩ := ih j
        refine ⟨fun c hc => ?_, ?_⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨c, List.mem_cons_self, rfl⟩
          · obtain ⟨c', hc', he⟩ := h1 c hc
            exact ⟨c', List.mem_cons_of_mem _ hc', he⟩
        · simp only [fieldCount, updateAt, List.countP_cons] at h2 ⊢
          rw [h2]
  unfold Player.tap
  split
  · split
    · exact ⟨(h _ _).1, Nat.le_of_eq (h _ _).2⟩
    · have hs : (p.spellTraps.eraseIdx i).Sublist p.spellTraps := List.eraseIdx_sublist _ _
      exact ⟨fun c hc => ⟨c, hs.subset hc, rfl⟩, hs.countP_le⟩
  · exact ⟨fun c hc => ⟨c, hc, rfl⟩, Nat.le_refl _⟩

theorem State.ZonesOk.tap {s : State} {side : Side} {i k : Nat} (h : s.ZonesOk) :
    (s.modifyPlayer side (·.tap i k)).ZonesOk where
  attached w c hc id hid := by
    have hon : ∀ id, s.onField id → (s.modifyPlayer side (·.tap i k)).onField id := by
      rintro id ⟨w, m, hm, hid⟩
      refine ⟨w, m, ?_, hid⟩
      have ht : ∀ p : Player, (p.tap i k).monsters = p.monsters := by
        intro p
        unfold Player.tap
        split
        · split <;> rfl
        · rfl
      rw [State.player_modifyPlayer]
      split
      · rw [ht]
        exact hm
      · exact hm
    rw [State.player_modifyPlayer] at hc
    split at hc
    · obtain ⟨c', hc', he⟩ := (Player.tap_zones _ i k).1 c hc
      exact hon id (h.attached _ c' hc' id (he.trans hid))
    · exact hon id (h.attached _ c hc id hid)
  field w := by
    rw [State.player_modifyPlayer]
    split
    · exact Nat.le_trans (Player.tap_zones _ i k).2 (h.field _)
    · exact h.field _

/-- 发动场上的魔法陷阱卡自己的效果：卡留在场上，支付代价（丢弃手卡、解放怪兽之类），加入连锁 -/
theorem State.ZonesOk.activateField {s x : State} {i k : Nat} {t : Option Target} {d : List Nat} (h : s.ZonesOk)
    (hx : s.activateField i k t d = some x) : x.ZonesOk := by
  unfold State.activateField at hx
  dsimp only at hx
  split at hx
  · contradiction
  · split at hx
    · contradiction
    · rename_i f _
      have h1 : (s.fieldPaid i k f d).ZonesOk := by
        have h2 : (((s.modifyPlayer s.priority (·.spend f.units)).modifyPlayer s.priority (·.tap i k)).modifyPlayer
            s.priority (f.cost.pay d)).ZonesOk :=
          State.ZonesOk.modifyPlayer (Cost.pay_monsters f.cost d) (Cost.pay_spellTraps f.cost d)
            (State.ZonesOk.tap h.spend)
        have h3 : (s.modifyPlayer s.priority fun p => f.cost.pay d ((p.spend f.units).tap i k)) =
            ((s.modifyPlayer s.priority (·.spend f.units)).modifyPlayer s.priority (·.tap i k)).modifyPlayer
              s.priority (f.cost.pay d) := by
          cases s.priority <;> rfl
        unfold State.fieldPaid
        rw [h3]
        exact State.ZonesOk.payTributes h2
      split at hx
      · split at hx
        · contradiction
        · split at hx
          · simp only [Option.some.injEq] at hx
            subst hx
            exact State.ZonesOk.players h1 rfl rfl
          · contradiction
      · contradiction

/-- 灵摆召唤：怪兽只会变多，魔法与陷阱区不变 -/
theorem State.ZonesOk.pendulum {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.ZonesOk) (hx : s.pendulum hs up = some x) : x.ZonesOk := by
  unfold State.pendulum at hx
  split at hx
  · contradiction
  · split at hx
    · contradiction
    · dsimp only at hx
      split at hx
      · simp only [Option.some.injEq] at hx
        subst hx
        refine State.ZonesOk.endSummon' ?_
        refine h.mono (fun side' => ?_) (fun id ⟨side', m', hm, hid⟩ => ⟨side', m', ?_, hid⟩)
        · cases side' <;> exact List.Sublist.refl _
        · cases side'
          · exact List.mem_append_left _ (List.mem_append_left _ hm)
          · exact hm
      · contradiction

/-- 支付召唤规则的特殊召唤的代价（`State.payProc`）之后格子还是合法的 -/
theorem State.ZonesOk.payProc {s : State} {c : ProcCost} {cs : List Nat} (h : s.ZonesOk) :
    (s.payProc c cs).ZonesOk := by
  cases c <;> simp only [State.payProc]
  · exact h
  · exact State.ZonesOk.notice (State.ZonesOk.missTiming (State.ZonesOk.addPending
      (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)))
  · exact State.ZonesOk.missTiming (State.ZonesOk.payCost (fun _ => rfl) h)
  · exact State.ZonesOk.notice (State.ZonesOk.modifyPlayer (fun _ => rfl) (fun _ => rfl) h)
  · exact State.ZonesOk.missTiming (State.ZonesOk.mourn (State.ZonesOk.removeSpellTraps h))
  · rename_i c _
    exact State.ZonesOk.notice (State.ZonesOk.missTiming (State.ZonesOk.addPending (State.ZonesOk.payTributes
      (State.ZonesOk.modifyPlayer (fun p => Cost.pay_monsters c cs p) (fun p => Cost.pay_spellTraps c cs p) h))))

/-- 召唤规则的特殊召唤：手卡离开（场上不变），代价丢弃手卡、解放怪兽、把对方的魔法陷阱卡送去墓地或者从墓地除外，之后怪兽区多一只 -/
theorem State.ZonesOk.procSummon {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (h : s.ZonesOk) (hx : s.procSummon i d cs o = some x) : x.ZonesOk := by
  unfold State.procSummon at hx
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at hx
  | some c =>
    rw [hc] at hx
    simp only at hx
    split at hx
    · split at hx
      · rename_i p hp
        split at hx
        · simp only [Option.some.injEq] at hx
          subst hx
          have h1 : ({ s.modifyPlayer .mine (fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath) with
              used := if p.once then (.mine, c.name, .proc) :: s.used else s.used } : State).ZonesOk :=
            State.ZonesOk.players (State.ZonesOk.modifyPlayer (side := .mine)
              (f := fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath) (fun _ => rfl) (fun _ => rfl) h)
              rfl rfl
          refine State.ZonesOk.endSummon' (State.ZonesOk.players (State.ZonesOk.addSpecial (side := .mine) ?_) rfl rfl)
          exact State.ZonesOk.payProc h1
        · contradiction
      · contradiction
    · contradiction

/-- 从卡组、墓地、额外卡组的召唤规则的特殊召唤：先把那张卡拿到手卡（场上不变），再召唤 -/
theorem State.ZonesOk.procFrom {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (h : s.ZonesOk) (hx : s.procFrom i d cs o = some x) : x.ZonesOk := by
  rcases State.procFrom_split hx with ⟨-, hx⟩ | ⟨q, hq, hx⟩
  · exact h.procSummon hx
  · have hf := Player.fetch_spec hq
    refine State.ZonesOk.procSummon ?_ hx
    exact State.ZonesOk.players (State.ZonesOk.modifyPlayer (side := .mine)
      (f := fun p => { q with monsters := p.monsters, spellTraps := p.spellTraps }) (fun _ => rfl) (fun _ => rfl) h)
      (by simp [State.modifyPlayer, ← hf.2.2.1, ← hf.2.2.2.1]) rfl

/-- 发动把自己特殊召唤的效果、支付代价（场上的卡可能离场）之后格子还是合法的 -/
theorem State.ZonesOk.rise {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat} (h : s.ZonesOk)
    (hx : s.rise g i t d = some x) : x.ZonesOk := by
  unfold State.rise at hx
  split at hx
  · contradiction
  · rename_i c _
    split at hx
    · split at hx
      · contradiction
      · rename_i r _
        have h1 : (s.risePaid g i c r d).ZonesOk := by
          refine State.ZonesOk.payTributes (State.ZonesOk.modifyPlayer (fun p => ?_) (fun p => ?_) h)
          · cases g <;> exact Cost.pay_monsters r.cost d _
          · cases g <;> exact Cost.pay_spellTraps r.cost d _
        split at hx
        · dsimp only at hx
          split at hx
          · contradiction
          · split at hx
            · simp only [Option.some.injEq] at hx
              subst hx
              exact State.ZonesOk.players h1 rfl rfl
            · contradiction
        · contradiction
    · contradiction

theorem State.ZonesOk.turnAction {s x : State} {a : Action} (h : s.ZonesOk) (hx : s.turnAction a = some x) :
    x.ZonesOk := by
  cases a with
  | extraSummon i ts d z => exact State.ZonesOk.extraSummon h hx
  | pendulum hs up => exact State.ZonesOk.pendulum h hx
  | proc i d cs o => exact State.ZonesOk.procFrom h hx
  | rise g i t d => exact State.ZonesOk.rise h hx
  | scale i =>
    obtain ⟨c, -, -, -, -, -, -, rfl⟩ := State.activateScale_spec hx
    exact State.ZonesOk.players (State.ZonesOk.modifyPlayer (side := .mine)
      (f := fun p => { p with hand := p.hand.eraseIdx i }) (fun _ => rfl) (fun _ => rfl) h) rfl rfl
  | summon i ts => exact State.ZonesOk.normalSummon h hx
  | set i ts => exact State.ZonesOk.normalSummon h hx
  | changePosition i =>
    simp only [State.turnAction, State.changePosition] at hx
    split at hx
    · split at hx
      · simp only [Option.some.injEq] at hx
        subst hx
        have h1 := State.ZonesOk.updateAt (who := .mine) (i := i)
          (f := Monster.flipped) (fun _ => rfl) h
        split <;> (try split) <;> exact h1.same fun side => by cases side <;> exact ⟨rfl, rfl⟩
      · contradiction
    · contradiction
  | again i =>
    obtain ⟨m, -, -, -, -, -, -, -, hx⟩ := State.again_spec hx
    dsimp only at hx
    have h1 := State.ZonesOk.updateAt (who := .mine) (i := i) (f := Monster.again) (fun _ => rfl) h
    split at hx <;> subst hx <;> exact h1.same fun side => by cases side <;> exact ⟨rfl, rfl⟩
  | attack i t =>
    simp only [State.turnAction, State.attack] at hx
    split at hx
    · split at hx
      · split at hx
        · split at hx
          · simp only [Option.some.injEq] at hx
            subst hx
            exact h.declare rfl rfl
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | toBattle =>
    simp only [State.turnAction] at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      exact State.ZonesOk.players (t := s.toBattle) h rfl rfl
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      exact h.endBattlePhase
    · contradiction
  | activate i t => simp [State.turnAction] at hx
  | activateSet i t => simp [State.turnAction] at hx
  | pass => simp [State.turnAction] at hx
  | trigger k t => simp [State.turnAction] at hx
  | choose t => simp [State.turnAction] at hx
  | quick i t ds => simp [State.turnAction] at hx
  | activateGrave i t d => simp [State.turnAction] at hx
  | activateField i k t d => simp [State.turnAction] at hx
  | ignite i ts t =>
    simp only [State.turnAction] at hx
    unfold State.ignite at hx
    split at hx
    · split at hx
      · split at hx
        · dsimp only at hx
          split at hx
          · split at hx
            · simp only [Option.some.injEq] at hx
              subst hx
              exact State.ZonesOk.players (State.ZonesOk.payIgn h) rfl rfl
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction

/-- 发动诱发的效果（`Player.payPend`）：卡的位置、连着的怪兽都不变 -/
theorem State.ZonesOk.payPend {s : State} (h : s.ZonesOk) (q : Pend) :
    (s.modifyPlayer q.who (·.payPend q)).ZonesOk := by
  have h1 := State.ZonesOk.wear h q.who q.base q.units
  cases hq : q.rise with
  | none =>
    have h2 := State.ZonesOk.modifyPlayer (side := q.who) (f := fun p => p.swearOath q.oath) (fun _ => rfl)
      (fun _ => rfl) h1
    have e : s.modifyPlayer q.who (·.payPend q) =
        (s.modifyPlayer q.who fun p => (p.wear q.base).spend q.units).modifyPlayer q.who
          (fun p => p.swearOath q.oath) := by
      cases q.who <;> simp only [State.modifyPlayer, Player.payPend, hq]
    rw [e]
    exact h2
  | some x =>
    have h2 := State.ZonesOk.modifyPlayer (side := q.who) (Cost.pay_monsters x.rise.cost [])
      (Cost.pay_spellTraps x.rise.cost []) h1
    have h3 := State.ZonesOk.modifyPlayer (side := q.who) (f := fun p => p.swearOath x.rise.vow) (fun _ => rfl)
      (fun _ => rfl) h2
    have e : s.modifyPlayer q.who (·.payPend q) =
        ((s.modifyPlayer q.who fun p => (p.wear q.base).spend q.units).modifyPlayer q.who
          (x.rise.cost.pay [])).modifyPlayer q.who (fun p => p.swearOath x.rise.vow) := by
      cases q.who <;> simp only [State.modifyPlayer, Player.payPend, hq]
    rw [e]
    exact h3

/-- 支付诱发的效果的代价（`State.payFee`）之后格子还是合法的 -/
theorem State.ZonesOk.payFee {s : State} (h : s.ZonesOk) (q : Pend) (cs : List Nat) : (s.payFee q cs).ZonesOk := by
  unfold State.payFee
  split
  · exact h
  · exact State.ZonesOk.payAct (use := id) (fun _ => rfl) (State.ZonesOk.players h rfl rfl)

/-- 处理诱发的效果：只改变连锁、待处理的队列、还能发动「会让局面变大的效果」的次数，代价让卡离场，格子还是合法的 -/
theorem State.ZonesOk.pendStep {s x : State} {p : Pend} {ps : List Pend} {a : Action} (hz : s.ZonesOk)
    (h : s.pendStep p ps a = some x) : x.ZonesOk := by
  have ha : ∀ u : State, u.ZonesOk → u.afterPend.ZonesOk := fun u hu =>
    State.ZonesOk.players hu (by unfold State.afterPend; split <;> rfl) (by unfold State.afterPend; split <;> rfl)
  cases a with
  | trigger k t cs =>
    simp only [State.pendStep] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ha _ (State.ZonesOk.players (State.ZonesOk.payPend (hz.payFee _ cs) _) rfl rfl)
        · contradiction
      · contradiction
    · contradiction
  | pass =>
    simp only [State.pendStep] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ha _ (State.ZonesOk.players hz rfl rfl)
    · contradiction
  | _ => simp [State.pendStep] at h

/-- 每个动作之后恢复控制权（`State.adjust`） -/
theorem State.ZonesOk.adjust {s : State} (h : s.ZonesOk) (dmg : Bool) : (s.adjust dmg).ZonesOk := by
  unfold State.adjust
  dsimp only
  split
  · exact State.ZonesOk.players h.regrip.outcast rfl rfl
  · exact State.ZonesOk.forget h.regrip.outcast

/-- 作为代价送去墓地的卡的效果诱发（`State.toll`）：场上不变 -/
theorem State.ZonesOk.toll {t : State} (h : t.ZonesOk) (s : State) (a : Action) : (t.toll s a).ZonesOk := by
  rcases State.toll_spec t s a with h1 | ⟨l, ls, qs, n, m, -, -, h1⟩
  · rw [h1]; exact h
  · rw [h1]; exact h.same fun side => by cases side <;> exact ⟨rfl, rfl⟩

/-- 主要阶段结束的时候发动效果（`State.mainEnd`）不改变场上的卡 -/
theorem State.ZonesOk.mainEnd {s : State} (h : s.ZonesOk) (b : Bool) : (s.mainEnd b).ZonesOk := by
  rcases s.mainEnd_cases b with he | ⟨-, -, -, -, -, -, he⟩ <;> rw [he]
  · exact h
  · exact State.ZonesOk.players (h.modifyPlayer (side := .opp) (f := (·.spend 1)) (fun _ => rfl) fun _ => rfl)
      rfl rfl

theorem State.ZonesOk.step {s s' : State} {a : Action} (h : s.ZonesOk) (hs : s.step a = some s') :
    s'.ZonesOk := by
  obtain ⟨u, hc, rfl⟩ := State.step_core hs
  refine State.ZonesOk.adjust (State.ZonesOk.notice (State.ZonesOk.toll ?_ s a)) _
  cases hr : s.resolving with
  | some neg =>
    cases a with
    | choose t =>
      simp only [State.stepCore, hr] at hc
      exact State.ZonesOk.chooseStep h hc
    | _ => simp [State.stepCore, hr] at hc
  | none =>
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at hc
    exact State.ZonesOk.pendStep h hc
  | nil =>
    replace hc := State.stepCore_main hr hp hc
    cases a with
    | pass => exact State.ZonesOk.pass h hc
    | activate i t => exact State.ZonesOk.activateFrom (h.mainEnd _) hc
    | activateSet i t => exact State.ZonesOk.activateFrom h hc
    | quick i t ds => exact State.ZonesOk.quickEffect (h.mainEnd _) hc
    | activateGrave i t d => exact State.ZonesOk.activateGrave h hc
    | activateField i k t d => exact State.ZonesOk.activateField h hc
    | trigger k t => simp [State.stepMain] at hc
    | choose t => simp [State.stepMain] at hc
    | attack i t =>
      simp only [State.stepMain] at hc
      split at hc
      · exact State.ZonesOk.reattack h hc
      · split at hc
        · exact State.ZonesOk.turnAction (a := .attack i t) h hc
        · contradiction
    | _ =>
      simp only [State.stepMain] at hc
      split at hc
      · exact State.ZonesOk.turnAction h hc
      · contradiction

theorem State.ZonesOk.run {s t : State} {as : List Action} (h : s.ZonesOk) (hr : s.run as = some t) :
    t.ZonesOk := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at hr
    subst hr
    exact h
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons hr
    exact ih (State.ZonesOk.step h hs) hr

/-! ## 规则定理 -/

/-- **连着的怪兽一定在场上**：装备卡、六芒星之咒缚、活死人的呼声连着的怪兽，在任何合法的动作序列之后
（包括对方的任何应对）都还在场上；怪兽离场时，连着它的卡已经一起送去墓地了 -/
theorem State.run_attached_onField {s t : State} {as : List Action} (h : s.ZonesOk)
    (hr : s.run as = some t) :
    ∀ side, ∀ c ∈ (t.player side).spellTraps, ∀ id, c.attached = some id →
      ∃ side', ∃ m ∈ (t.player side').monsters, m.id = id :=
  (State.ZonesOk.run h hr).attached

/-- **场地魔法每一方最多一张**：发动新的场地魔法时，自己原来的场地魔法送去墓地 -/
theorem State.run_fieldSpells_le_one {s t : State} {as : List Action} (h : s.ZonesOk)
    (hr : s.run as = some t) (side : Side) :
    ((t.player side).spellTraps.filter fun c => c.faceUp && c.card.kind.isField).length ≤ 1 := by
  have := (State.ZonesOk.run h hr).field side
  unfold fieldCount at this
  rwa [List.countP_eq_length_filter] at this

/-- **不能攻击的怪兽不能宣言攻击**：超重力网、和平使者、除虫网、六芒星之咒缚、暗之咒缚这些持续效果
禁止攻击的怪兽，攻击宣言不合法（重新选择攻击对象不是攻击宣言） -/
theorem State.attack_not_blocked {s s' : State} {i : Nat} {t : Option Nat} (h : s.step (.attack i t) = some s')
    (hw : s.window ≠ some .replay) : ∃ a, s.me.monsters[i]? = some a ∧ s.attackBlocked .mine a = false := by
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, hc⟩ := (State.stepCore_attack hu).2.resolve_right fun hr => hw hr.1
  unfold State.attack at hc
  split at hc
  · cases ha : s.me.monsters[i]? with
    | none => simp [ha] at hc
    | some a =>
      rw [ha] at hc
      simp only at hc
      split at hc
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        exact ⟨a, rfl, hok.1.2⟩
      · contradiction
  · contradiction

/-- **被束缚的怪兽不能改变表示形式**：六芒星之咒缚、暗之咒缚连着的怪兽 -/
theorem State.changePosition_not_locked {s s' : State} {i : Nat}
    (h : s.step (.changePosition i) = some s') :
    ∃ m, s.me.monsters[i]? = some m ∧ s.positionLocked m = false := by
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hu rfl
  simp only [State.turnAction, State.changePosition] at hc
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at hc
  | some m =>
    rw [hm] at hc
    simp only at hc
    split at hc
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact ⟨m, rfl, hok.1.1.2⟩
    · contradiction

end YuGiOh

import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 376～400

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 376：深海战士

自己场上有深海战士（攻 1600）和鱼雷鱼（攻 1000；「海」在场上表侧表示存在的场合，这两张卡都不受魔法卡的效果影响），手卡是海。对手
场上有和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 2600。

发动海：和平使者管不到深海战士，1600 + 1000 = 2600。海也不给它们加攻击力。 -/

def puzzle376 (lp : Nat) : State :=
  State.setup { monsters := [deepseaWarrior.toMonster, torpedoFish.toMonster], hand := [umi] }
    { lp, spellTraps := [Puzzles.faceUp messengerOfPeace] }

theorem puzzle376_line :
    (puzzle376 2600).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle376_wins : (puzzle376 2600).Wins := by win_search

theorem puzzle376_lp2601 : ¬ (puzzle376 2601).Wins := by no_win_search

/-- 海只给水伶女·灯鱼加攻击力；有海的时候黑洞只破坏它，对方的海、盖放的海（不算在场）都看。没有海、海先被旋风破坏的话都被黑洞破坏；
对方连锁黑洞用旋风破坏海也一样。陷阱卡的效果照样受（反射镜力） -/
theorem puzzle376_rules :
    (let s := fun h st ost => State.setup
        { monsters := [deepseaWarrior.toMonster, torpedoFish.toMonster, cannonballSpearShellfish.toMonster,
                       aquaactressTetra.toMonster], hand := h, spellTraps := st } { spellTraps := ost };
      let hole := [Action.activate 0 none, .pass, .pass];
      ((s [umi] [] []).run hole).map (·.atksOf .mine) = some [1600, 1000, 1000, 500] ∧
      ((s [umi, darkHole] [] []).run (hole ++ hole)).map (·.atksOf .mine) = some [1600, 1000, 1000] ∧
      ((s [darkHole] [] []).run hole).map (·.atksOf .mine) = some [] ∧
      ((s [darkHole] [] [Puzzles.faceUp umi]).run hole).map (·.atksOf .mine) = some [1600, 1000, 1000] ∧
      ((s [darkHole] [umi.toSet] []).run hole).map (·.atksOf .mine) = some [] ∧
      ((s [mysticalSpaceTyphoon, darkHole] [Puzzles.faceUp umi] []).run
        ([.activate 0 (some (.spellTrap .mine 0)), .pass, .pass] ++ hole)).map (·.atksOf .mine) = some [] ∧
      ((s [darkHole] [Puzzles.faceUp umi] [mysticalSpaceTyphoon.toSet]).run
        [.activate 0 none, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass]).map (·.atksOf .mine) =
        some [] ∧
      ((s [] [Puzzles.faceUp umi] [mirrorForce.toSet]).run [.toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (·.atksOf .mine) = some []) := by
  decide +kernel

/-! ## 残局 377：对流气圈鸟

自己场上有音速鸭（鸟兽族，攻 1700）和栗子球（攻 300），手卡是对流气圈鸟（6 星，攻 2400；上级召唤的场合，解放的怪兽必须是鸟兽族；
这张卡不受陷阱卡的效果影响）。对手盖着奈落的落穴，基本分 2700。

解放音速鸭召唤：落穴破坏不了它，2400 + 300 = 2700。 -/

def puzzle377 (lp : Nat) : State :=
  State.setup { monsters := [sonicDuck.toMonster, kuriboh.toMonster], hand := [troposphere] }
    { lp, spellTraps := [bottomlessTrapHole.toSet] }

theorem puzzle377_line :
    (puzzle377 2700).isLethal [.summon 0 [0], .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle377_wins : (puzzle377 2700).Wins := by win_search

theorem puzzle377_lp2701 : ¬ (puzzle377 2701).Wins := by no_win_search

/-- 不能解放栗子球召唤、盖放。自己的激流葬只破坏别的怪兽，黑洞照样破坏它。天下人 紫炎：不受反射镜力影响，和平使者照样让它不能
攻击 -/
theorem puzzle377_rules :
    (let s := State.setup { monsters := [sonicDuck.toMonster, kuriboh.toMonster], hand := [troposphere, darkHole],
                            spellTraps := [torrentialTribute.toSet] } { monsters := [celticGuardian.toMonster] };
      (s.run [.summon 0 [1]]).isSome = false ∧
      (s.run [.set 0 [1]]).isSome = false ∧
      (s.run [.set 0 [0]]).isSome = true ∧
      (s.run [.summon 0 [0], .activateSet 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([2400], []) ∧
      (s.run [.summon 0 [0], .pass, .pass, .activate 0 none, .pass, .pass]).map (·.atksOf .mine) = some []) ∧
    (let s := fun st => State.setup { monsters := [tenkabitoShien.toMonster, celticGuardian.toMonster] }
        { spellTraps := st };
      ((s [mirrorForce.toSet]).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass,
        .pass]).map (·.atksOf .mine) = some [1500] ∧
      ((s [Puzzles.faceUp messengerOfPeace]).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 378：荷鲁斯之黑炎龙 LV6

自己场上有荷鲁斯之黑炎龙 LV6（攻 2300，不受魔法卡的效果影响），手卡是黑洞。对手场上有青眼白龙和恶魔召唤，基本分 2300。

发动黑洞：只有荷鲁斯留下来，直接攻击。 -/

def puzzle378 (lp : Nat) : State :=
  State.setup { monsters := [horusTheBlackFlameDragonLV6.toMonster], hand := [darkHole] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle378_line :
    (puzzle378 2300).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle378_wins : (puzzle378 2300).Wins := by win_search

theorem puzzle378_lp2301 : ¬ (puzzle378 2301).Wins := by no_win_search

/-- 可以把荷鲁斯选成突进、禁忌的圣杯、黑项链的对象，但是没有效果；心变得不到控制权，月之书不能把它变成里侧守备表示，雷击破坏不了它。
究极昆虫 LV1 也一样。反射镜力照样破坏它们 -/
theorem puzzle378_rules :
    (let s := fun h => State.setup
        { monsters := [horusTheBlackFlameDragonLV6.toMonster, ultimateInsectLV1.toMonster, celticGuardian.toMonster],
          hand := h } { monsters := [horusTheBlackFlameDragonLV6.toMonster], spellTraps := [mirrorForce.toSet] };
      let on := fun (d : Side) (m : Nat) => [Action.activate 0 (some (.monster d m)), .pass, .pass];
      ((s [rushRecklessly]).run (on .mine 0)).map (·.atksOf .mine) = some [2300, 0, 1400] ∧
      ((s [rushRecklessly]).run (on .mine 1)).map (·.atksOf .mine) = some [2300, 0, 1400] ∧
      ((s [forbiddenChalice, darkHole]).run (on .mine 0 ++ [.activate 0 none, .pass, .pass])).map
        (·.atksOf .mine) = some [2300, 0] ∧
      ((s [blackPendant]).run (on .mine 0)).map (·.atksOf .mine) = some [2300, 0, 1400] ∧
      ((s [changeOfHeart]).run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass]).map (·.atksOf .opp) =
        some [2300] ∧
      ((s [bookOfMoon]).run (on .opp 0)).map (fun s => (s.player .opp).monsters.map (·.pos)) =
        some [Position.attack] ∧
      ((s [raigeki]).run [.activate 0 none, .pass, .pass]).map (·.atksOf .opp) = some [2300] ∧
      ((s []).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
        (·.atksOf .mine) = some []) := by
  decide +kernel

/-! ## 残局 379：白骨夫人

自己场上有白骨夫人（3 星，攻 0；「白骨夫人」以外的场上的 3 星以下的不死族怪兽不会被战斗破坏，不受魔法·陷阱卡的效果影响；这张卡的卡名
只要在墓地存在当作「白骨」使用）和 2 只白骨（1 星，攻 300），手卡是黑洞和守护神之矛（装备怪兽的攻击力上升双方墓地的同名卡数量
× 900）。对手场上有青眼白龙，基本分 1500。

发动黑洞：白骨夫人保护着 2 只白骨，自己和青眼白龙一起被破坏。墓地里的白骨夫人当作「白骨」，装备矛的白骨变成 1200：
1200 + 300 = 1500。先装备矛的话，白骨夫人还在场上，矛没有效果，结果一样。 -/

def puzzle379 (lp : Nat) : State :=
  State.setup { monsters := [theLadyInWight.toMonster, skullServant.toMonster, skullServant.toMonster],
                hand := [darkHole, phalanxPike] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle379_line :
    (puzzle379 1500).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle379_wins : (puzzle379 1500).Wins := by win_search

theorem puzzle379_lp1501 : ¬ (puzzle379 1501).Wins := by no_win_search

/-- 对方场上的 3 星以下的不死族怪兽也受保护，里侧表示的、4 星以上的（不死之魔王 骸骨恶魔）、白骨夫人自己不受保护。战斗也破坏不了白骨，
怪兽的效果（食人虫）可以破坏。白骨夫人还在的时候矛没有效果 -/
theorem puzzle379_rules :
    (let s := fun h => State.setup
        { monsters := [theLadyInWight.toMonster, skullServant.toMonster, manEaterBug.toMonster .faceDown,
                       skullServant.toMonster .faceDown], hand := h, grave := [skullServant] }
        { monsters := [skullServant.toMonster, celticGuardian.toMonster] };
      ((s [darkHole]).run [.activate 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([300], [300]) ∧
      ((s [phalanxPike]).run [.activate 0 (some (.monster .mine 1)), .pass, .pass]).map
        (fun s => (s.atksOf .mine).take 2) = some [0, 300] ∧
      ((s []).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass]).map
        (fun s => ((s.atksOf .mine).length, (s.player .mine).lp)) = some (4, 6900) ∧
      ((s []).run [.changePosition 2, .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map (·.atksOf .opp) =
        some [1400]) := by
  decide +kernel

/-! ## 残局 380：绝对魔法禁止区域

自己场上有黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是绝对魔法禁止区域（效果怪兽以外的表侧表示怪兽不受这张卡以外的魔法卡的
效果影响）和黑洞。对手场上有人造人-念力震慑者（攻 2400）和和平使者，基本分 3900。

先发动绝对魔法禁止区域，再发动黑洞：两只通常怪兽都留下来，和平使者也管不到它们，2500 + 1400 = 3900。 -/

def puzzle380 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster],
                hand := [nonSpellcastingArea, darkHole] }
    { lp, monsters := [jinzo.toMonster], spellTraps := [Puzzles.faceUp messengerOfPeace] }

theorem puzzle380_line :
    (puzzle380 3900).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle380_wins : (puzzle380 3900).Wins := by win_search

theorem puzzle380_lp3901 : ¬ (puzzle380 3901).Wins := by no_win_search

/-- 绝对魔法禁止区域：没有效果的融合怪兽（三眼小巫师）也不受影响，效果怪兽（三眼怪）、里侧表示的通常怪兽受影响；对方的通常怪兽也不受影响；
被旋风破坏的话就没有了。沙尘之结界：只有通常怪兽，只有对方的魔法卡；自己的黑洞照样破坏它们，对方的禁忌的圣枪没有效果，对方的和平使者
只管得到三眼小巫师 -/
theorem puzzle380_rules :
    (let s := fun h => State.setup
        { monsters := [darkMagician.toMonster, sanwitch.toMonster, sangan.toMonster,
                       celticGuardian.toMonster .faceDown], hand := h }
        { monsters := [celticGuardian.toMonster], spellTraps := [forbiddenLance.toSet] };
      let go := [Action.activate 0 none, .pass, .pass];
      ((s [nonSpellcastingArea, darkHole]).run (go ++ go)).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([2500, 2100], [1400]) ∧
      ((s [nonSpellcastingArea, mysticalSpaceTyphoon, darkHole]).run (go ++
        [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass] ++ go)).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([], []) ∧
      ((s [dustBarrier, darkHole]).run (go ++ go)).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([], []) ∧
      ((s [dustBarrier]).run (go ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
        .activateSet 0 (some (.monster .mine 0)), .pass, .pass])).map (fun s => (s.atksOf .mine).take 2) =
        some [2500, 2100] ∧
      ((s [dustBarrier]).run (go ++ [.toBattle, .pass, .pass, .attack 1 (some 0), .pass,
        .activateSet 0 (some (.monster .mine 1)), .pass, .pass])).map (fun s => (s.atksOf .mine).take 2) =
        some [2500, 1300]) ∧
    (let s := State.setup { monsters := [darkMagician.toMonster, sanwitch.toMonster], hand := [dustBarrier] }
        { spellTraps := [Puzzles.faceUp messengerOfPeace] };
      let go := [Action.activate 0 none, .pass, .pass, .toBattle, .pass, .pass];
      (s.run (go ++ [.attack 0 none])).isSome = true ∧ (s.run (go ++ [.attack 1 none])).isSome = false) := by
  decide +kernel

/-! ## 残局 381：暴君的威压

自己场上有恶魔召唤（攻 2500）、精灵剑士（攻 1400）和栗子球（攻 300），盖着暴君的威压（永续陷阱：把自己场上 1 只怪兽解放才能发动；
原本持有者是自己的场上的表侧表示怪兽不受这张卡以外的陷阱卡的效果影响）。对手盖着反射镜力，基本分 3900。

解放栗子球发动暴君的威压：2500 + 1400 = 3900。 -/

def puzzle381 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, celticGuardian.toMonster, kuriboh.toMonster],
                spellTraps := [tyrantsTemper.toSet] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle381_line :
    (puzzle381 3900).isLethal [.activateSet 0 none [2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle381_wins : (puzzle381 3900).Wins := by win_search

theorem puzzle381_lp3901 : ¬ (puzzle381 3901).Wins := by no_win_search

/-- 心变得到控制权的对方的怪兽不受保护：反射镜力只破坏它。可以解放里侧表示的怪兽。自己的激流葬只破坏对方的怪兽 -/
theorem puzzle381_rules :
    (let s := State.setup { monsters := [summonedSkull.toMonster, kuriboh.toMonster .faceDown],
                            spellTraps := [tyrantsTemper.toSet, torrentialTribute.toSet],
                            hand := [changeOfHeart, celticGuardian] }
        { monsters := [darkMagician.toMonster], spellTraps := [mirrorForce.toSet] };
      (s.run [.activateSet 0 none [1], .pass, .pass, .activate 0 (some (.take .opp 0 .main)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map (·.atksOf .mine) =
        some [2500] ∧
      (s.run [.activateSet 0 none [1], .pass, .pass, .summon 1 [], .activateSet 0 none, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2500, 1400], [])) := by
  decide +kernel

/-! ## 残局 382：No.81 超重型炮塔列车 优越多拉炮

自己场上有优越多拉炮（攻 3200，1 个超量素材；1 回合 1 次，双方的回合，把 1 个超量素材去除，以场上 1 只表侧表示怪兽为对象：这个回合那只
怪兽不受自身以外的卡的效果影响）和恶魔召唤（攻 2500）。对手盖着反射镜力，基本分 3200。

以它自己为对象发动：反射镜力只能破坏恶魔召唤，3200。 -/

def puzzle382 (lp : Nat) : State :=
  State.setup
    { monsters := [{ number81SuperdreadnoughtRailCannonSuperDora.toMonster with
                     xyzMats := [(cyberDragon, false)] }, summonedSkull.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle382_line :
    (puzzle382 3200).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .quick 0 (some (.monster .mine 0)) [0], .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle382_wins : (puzzle382 3200).Wins := by win_search

theorem puzzle382_lp3201 : ¬ (puzzle382 3201).Wins := by no_win_search

/-- 以恶魔召唤为对象的话，反射镜力只破坏优越多拉炮，之后的突进对恶魔召唤没有效果；以对方的怪兽为对象的话，雷击破坏不了它。1 回合只能用
1 次。神龙骑士 闪耀：对象的效果被无效，但是不受别的卡影响（黑魔术少女没有上升，黑洞破坏不了它） -/
theorem puzzle382_rules :
    (let s := fun h => State.setup
        { monsters := [{ number81SuperdreadnoughtRailCannonSuperDora.toMonster with
                         xyzMats := [(cyberDragon, false), (cyberDragon, false)] }, summonedSkull.toMonster],
          hand := h }
        { monsters := [summonedSkull.toMonster], spellTraps := [mirrorForce.toSet] };
      let q := fun (d : Side) (m : Nat) => [Action.quick 0 (some (.monster d m)) [0], .pass, .pass];
      ((s []).run (q .mine 1 ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass,
        .pass])).map (·.atksOf .mine) = some [2500] ∧
      ((s [rushRecklessly]).run (q .mine 1 ++ [.activate 0 (some (.monster .mine 1)), .pass, .pass])).map
        (·.atksOf .mine) = some [3200, 2500] ∧
      ((s [raigeki]).run (q .opp 0 ++ [.activate 0 none, .pass, .pass])).map (·.atksOf .opp) = some [2500] ∧
      ((s []).run (q .mine 1 ++ q .mine 1)).isSome = false) ∧
    (let s := State.setup
        { monsters := [{ divineDragonKnightFelgrand.toMonster with
                         xyzMats := [(cosmoQueen, false)] }, darkMagicianGirl.toMonster],
          grave := [darkMagician], hand := [darkHole] } { monsters := [summonedSkull.toMonster] };
      s.atksOf .mine = [2800, 2300] ∧
      (s.run [.quick 0 (some (.monster .mine 1)) [0], .pass, .pass, .activate 0 none, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2000], [])) := by
  decide +kernel

/-! ## 残局 383：入魔死神 塔那托斯

自己场上有塔那托斯（4 阶，攻 2350，1 个超量素材；1 回合 1 次，双方的回合，把 1 个超量素材去除：这个回合这张卡不受这张卡以外的怪兽的
效果影响）。对手场上有光角幻兔（攻 1600；场上的怪兽的攻击力·守备力下降自身的等级或者阶级 × 300），基本分 1650。

光角幻兔自己是 1600 − 900 = 700，塔那托斯是 2350 − 1200 = 1150。发动效果之后塔那托斯回到 2350：2350 − 700 = 1650。 -/

def puzzle383 (lp : Nat) : State :=
  State.setup { monsters := [{ evilswarmThanatos.toMonster with xyzMats := [(evilswarmHeliotrope, false)] }] }
    { lp, monsters := [alLumiraj.toMonster] }

theorem puzzle383_line :
    (puzzle383 1650).isLethal [.quick 0 none [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle383_wins : (puzzle383 1650).Wins := by win_search

theorem puzzle383_lp1651 : ¬ (puzzle383 1651).Wins := by no_win_search

/-- 发动效果之前食人虫可以破坏塔那托斯，之后（1 回合 1 次）破坏不了；魔法·陷阱卡的效果照样受（突进、反射镜力） -/
theorem puzzle383_rules :
    (let s := State.setup
        { monsters := [{ evilswarmThanatos.toMonster with
                         xyzMats := [(evilswarmHeliotrope, false), (evilswarmHeliotrope, false)] },
                       manEaterBug.toMonster .faceDown], hand := [rushRecklessly] }
        { monsters := [alLumiraj.toMonster], spellTraps := [mirrorForce.toSet] };
      let q := [Action.quick 0 none [0], .pass, .pass];
      let bug := [Action.changePosition 1, .trigger 0 (some (.monster .mine 0)), .pass, .pass];
      s.atksOf .mine = [1150, 450] ∧
      (s.run bug).map (·.atksOf .mine) = some [0] ∧
      (s.run (q ++ bug)).map (·.atksOf .mine) = some [2350, 0] ∧
      (s.run (q ++ q)).isSome = false ∧
      (s.run (q ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass])).map (fun s => (s.atksOf .mine).take 1) =
        some [3050] ∧
      (s.run (q ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass])).map
        (fun s => (s.player .mine).monsters.length) = some 1) := by
  decide +kernel

/-! ## 残局 384：极神圣帝 奥丁

自己场上有奥丁（攻 4000；1 回合 1 次，这张卡直到回合结束时不受魔法·陷阱卡的效果影响）和精灵剑士，手卡是黑洞。对手场上有青眼白龙和
和平使者，还盖着反射镜力，基本分 4000。

先发动奥丁的效果，再发动黑洞：和平使者、反射镜力都管不到奥丁，直接攻击 4000。 -/

def puzzle384 (lp : Nat) : State :=
  State.setup { monsters := [odinFatherOfTheAesir.toMonster, celticGuardian.toMonster], hand := [darkHole] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster],
      spellTraps := [Puzzles.faceUp messengerOfPeace, mirrorForce.toSet] }

theorem puzzle384_line :
    (puzzle384 4000).isLethal [.ignite 0 [] none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .activateSet 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle384_wins : (puzzle384 4000).Wins := by win_search

theorem puzzle384_lp4001 : ¬ (puzzle384 4001).Wins := by no_win_search

/-- 发动过效果的奥丁不受突进影响。最后的进军：同样的抗性，效果被无效，之后不能再给自己抗性（但是最后的进军给的还在）；没有「极神」怪兽不能
发动。不死之魔王 骸骨恶魔：自己的不死族怪兽不会被黑洞破坏，还是会被战斗破坏，对方的不死族怪兽不受保护 -/
theorem puzzle384_rules :
    (let s := fun h => State.setup { monsters := [odinFatherOfTheAesir.toMonster, celticGuardian.toMonster],
                                     hand := h } {};
      let ig := [Action.ignite 0 [] none, .pass, .pass];
      let on := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
      let hole := [Action.activate 0 none, .pass, .pass];
      ((s [darkHole]).run hole).map (·.atksOf .mine) = some [] ∧
      ((s [rushRecklessly, darkHole]).run (ig ++ on ++ hole)).map (·.atksOf .mine) = some [4000] ∧
      ((s []).run (ig ++ ig)).isSome = false ∧
      ((s [marchTowardsRagnarok, darkHole]).run (on ++ hole)).map (·.atksOf .mine) = some [4000] ∧
      ((s [marchTowardsRagnarok, darkHole]).run (on ++ ig ++ hole)).map (·.atksOf .mine) = some [4000] ∧
      ((s [marchTowardsRagnarok]).run [.activate 0 (some (.monster .mine 1))]).isSome = false) ∧
    (let s := State.setup { monsters := [archfiendZombieSkull.toMonster, skullServant.toMonster,
                                         celticGuardian.toMonster], hand := [darkHole] }
        { monsters := [skullServant.toMonster, summonedSkull.toMonster] };
      (s.run [.activate 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([2500, 300], []) ∧
      (s.run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([300, 1400], [300])) := by
  decide +kernel

/-! ## 残局 385：幻奏的幻像

自己场上有幻奏的歌姬 索萝（攻 1600），盖着幻奏的幻像（以自己场上 1 只「幻奏」怪兽为对象：这个回合那只怪兽不受对方的魔法·陷阱卡的效果
影响，在同 1 次的战斗阶段中可以作 2 次攻击）。对手盖着反射镜力，基本分 3200。

以索萝为对象发动：1600 × 2 = 3200。 -/

def puzzle385 (lp : Nat) : State :=
  State.setup { monsters := [soloTheMelodiousSongstress.toMonster], spellTraps := [melodiousIllusion.toSet] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle385_line :
    (puzzle385 3200).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .activateSet 0 (some (.monster .mine 0)), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle385_wins : (puzzle385 3200).Wins := by win_search

theorem puzzle385_lp3201 : ¬ (puzzle385 3201).Wins := by no_win_search

/-- 只有对方的魔法·陷阱卡没有效果：自己的突进、黑洞照样有效果，对方的强制脱出装置没有效果。只能选「幻奏」怪兽。先用了突进的话还在 -/
theorem puzzle385_rules :
    (let s := State.setup { monsters := [soloTheMelodiousSongstress.toMonster, celticGuardian.toMonster],
                            spellTraps := [melodiousIllusion.toSet], hand := [rushRecklessly, darkHole] }
        { spellTraps := [compulsoryEvacuationDevice.toSet] };
      let il := [Action.activateSet 0 (some (.monster .mine 0)), .pass, .pass];
      let rush := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
      (s.run [.activateSet 0 (some (.monster .mine 1))]).isSome = false ∧
      (s.run (il ++ rush)).map (·.atksOf .mine) = some [2300, 1400] ∧
      (s.run (rush ++ il)).map (·.atksOf .mine) = some [2300, 1400] ∧
      (s.run (il ++ [.activate 1 none, .pass, .pass])).map (·.atksOf .mine) = some [] ∧
      (s.run (il ++ [.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)), .pass, .pass])).map
        (·.atksOf .mine) = some [1600, 1400] ∧
      (s.run (il ++ [.toBattle, .pass, .activateSet 0 (some (.monster .mine 1)), .pass, .pass])).map
        (·.atksOf .mine) = some [1600]) := by
  decide +kernel

/-! ## 残局 386：黑魔导幻像

自己场上有黑魔术师（攻 2500）、宇宙女王（攻 2900）和精灵剑士，盖着黑魔导幻像（直到回合结束时，自己场上的全部攻击力 2000 以上的
暗属性·魔法师族怪兽不会被战斗破坏，效果无效化，不受对方的卡的效果影响）。对手盖着反射镜力，基本分 5400。

发动黑魔导幻像：反射镜力只能破坏精灵剑士，2500 + 2900 = 5400。 -/

def puzzle386 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, cosmoQueen.toMonster, celticGuardian.toMonster],
                spellTraps := [blackIllusion.toSet] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle386_line :
    (puzzle386 5400).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle386_wins : (puzzle386 5400).Wins := by win_search

theorem puzzle386_lp5401 : ¬ (puzzle386 5401).Wins := by no_win_search

/-- 黑魔术师攻击青眼白龙不会被战斗破坏。黑魔术少女的效果被无效：2000，还是受保护；攻击力不到 2000 的见习魔女不受保护。自己的黑洞照样
破坏它们。没有这样的怪兽不能发动 -/
theorem puzzle386_rules :
    (let s := State.setup
        { monsters := [darkMagician.toMonster, darkMagicianGirl.toMonster, witchsApprentice.toMonster],
          spellTraps := [blackIllusion.toSet], grave := [darkMagician], hand := [darkHole] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] };
      let il := [Action.activateSet 0 none, .pass, .pass];
      s.atksOf .mine = [3000, 2800, 1050] ∧
      (s.run (il ++ [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .activateSet 0 none, .pass, .pass])).map
        (·.atksOf .mine) = some [2500, 2000] ∧
      (s.run (il ++ [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass])).map
        (fun s => ((s.atksOf .mine).length, (s.player .mine).lp)) = some (3, 7900) ∧
      (s.run (il ++ [.activate 0 none, .pass, .pass])).map (·.atksOf .mine) = some []) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], spellTraps := [blackIllusion.toSet] } {}).run
      [.activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 387：水物语-浦岛

自己场上有精灵剑士（攻 1400），手卡是突进，墓地有水伶女·灯鱼，盖着水物语-浦岛（自己墓地有「水伶女」怪兽存在的场合，以场上 1 只怪兽
为对象：直到回合结束时那只怪兽的效果无效化，攻击力·守备力变成 100，不受对方的卡的效果影响）。对手场上有青眼白龙（攻 3000），
基本分 2000。

突进给精灵剑士，浦岛给青眼白龙：2100 − 100 = 2000。 -/

def puzzle387 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster], hand := [rushRecklessly], grave := [aquaactressTetra],
                spellTraps := [aquaStoryUrashima.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle387_line :
    (puzzle387 2000).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle387_wins : (puzzle387 2000).Wins := by win_search

theorem puzzle387_lp2001 : ¬ (puzzle387 2001).Wins := by no_win_search

/-- 「对方」是发动这张卡的玩家的对方：自己的突进、雷击对变成 100 的青眼白龙照样有效果。用在自己的怪兽上，对方的反射镜力破坏不了它；墓地没有
「水伶女」怪兽不能发动 -/
theorem puzzle387_rules :
    (let s := fun h g => State.setup { monsters := [celticGuardian.toMonster, kuriboh.toMonster], hand := h, grave := g,
                                       spellTraps := [aquaStoryUrashima.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] };
      let on := fun (d : Side) => [Action.activateSet 0 (some (.monster d 0)), .pass, .pass];
      ((s [] []).run (on .opp)).isSome = false ∧
      ((s [rushRecklessly] [aquaactressTetra]).run (on .opp ++ [.activate 0 (some (.monster .opp 0)), .pass,
        .pass])).map (fun s => (s.atksOf .opp, s.defsOf .opp)) = some ([800], [100]) ∧
      ((s [raigeki] [aquaactressTetra]).run (on .opp ++ [.activate 0 none, .pass, .pass])).map (·.atksOf .opp) =
        some [] ∧
      ((s [] [aquaactressTetra]).run (on .mine ++ [.toBattle, .pass, .pass, .attack 1 (some 0), .pass,
        .activateSet 0 none, .pass, .pass])).map (·.atksOf .mine) = some [100]) := by
  decide +kernel

/-! ## 残局 388：律法之魔导书

自己场上有黑魔术师（攻 2500），手卡是 2 张律法之魔导书（以场上 1 只魔法师族怪兽为对象，从以下效果选择 1 个发动：这个回合那只怪兽
不受这张卡以外的魔法卡的效果影响；或者不受陷阱卡的效果影响）和黑洞。对手场上有青眼白龙，盖着反射镜力，基本分 2500。

一张选魔法卡，一张选陷阱卡，再发动黑洞。选陷阱卡的那张要先处理：选了魔法卡以后，另一张魔导书的效果也不受了。 -/

def puzzle388 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [spellbookOfWisdom, spellbookOfWisdom, darkHole] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle388_line :
    (puzzle388 2500).isLethal [.activate 0 (some (.altAt 0 (.monster .mine 0))), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle388_wins : (puzzle388 2500).Wins := by win_search

theorem puzzle388_lp2501 : ¬ (puzzle388 2501).Wins := by no_win_search

/-- 选魔法卡：黑洞破坏不了，反射镜力可以；选陷阱卡：反过来。先处理选魔法卡的那张，后面的没有效果。对象只能是魔法师族怪兽，对方的也可以 -/
theorem puzzle388_rules :
    (let s := fun h => State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], hand := h }
        { monsters := [darkMagician.toMonster], spellTraps := [mirrorForce.toSet] };
      let sp := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
      let tr := [Action.activate 0 (some (.altAt 0 (.monster .mine 0))), .pass, .pass];
      let hole := [Action.activate 0 none, .pass, .pass];
      let mf := [Action.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass];
      let w := [spellbookOfWisdom, spellbookOfWisdom, raigeki];
      ((s [spellbookOfWisdom, darkHole]).run (sp ++ hole)).map (·.atksOf .mine) = some [2500] ∧
      ((s [spellbookOfWisdom, darkHole]).run (tr ++ hole)).map (·.atksOf .mine) = some [] ∧
      ((s [spellbookOfWisdom, raigeki]).run (sp ++ hole ++ mf)).map (·.atksOf .mine) = some [] ∧
      ((s [spellbookOfWisdom, raigeki]).run (tr ++ hole ++ mf)).map (·.atksOf .mine) = some [2500] ∧
      ((s w).run (sp ++ tr ++ hole ++ mf)).map (·.atksOf .mine) = some [] ∧
      ((s w).run (tr ++ sp ++ hole ++ mf)).map (·.atksOf .mine) = some [2500] ∧
      ((s [spellbookOfWisdom]).run [.activate 0 (some (.monster .mine 1))]).isSome = false ∧
      ((s [spellbookOfWisdom, raigeki]).run ([.activate 0 (some (.monster .opp 0)), .pass, .pass] ++ hole)).map
        (·.atksOf .opp) = some [2500]) := by
  decide +kernel

/-! ## 残局 389：侵略的泛发感染

自己场上有入魔鬼·血石（攻 1950）、入魔鲸人（攻 1750）和精灵剑士（攻 1400），手卡是侵略的泛发感染（这个回合，自己场上的全部「入魔」怪兽
不受这张卡以外的魔法·陷阱卡的效果影响）。对手场上有和平使者，盖着反射镜力，基本分 3700。

发动泛发感染：1950 + 1750 = 3700。 -/

def puzzle389 (lp : Nat) : State :=
  State.setup { monsters := [evilswarmHeliotrope.toMonster, evilswarmKetos.toMonster, celticGuardian.toMonster],
                hand := [infestationPandemic] }
    { lp, spellTraps := [mirrorForce.toSet, Puzzles.faceUp messengerOfPeace] }

theorem puzzle389_line :
    (puzzle389 3700).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle389_wins : (puzzle389 3700).Wins := by win_search

theorem puzzle389_lp3701 : ¬ (puzzle389 3701).Wins := by no_win_search

/-- 发动之后才召唤的「入魔」怪兽不受保护；没有「入魔」怪兽不能发动。星圣·欧米伽星云：自己场上的「星圣」怪兽（包括它自己），对方的不算。
卡池里没有王家长眠之谷、「圣像骑士」怪兽和「雾动机龙」怪兽：守墓的异端者没有抗性，圣像骑士的晨曲、雾动机龙突进不能发动 -/
theorem puzzle389_rules :
    (let s := fun ms => State.setup { monsters := ms, hand := [infestationPandemic, evilswarmHeliotrope, darkHole] } {};
      let go := [Action.activate 0 none, .pass, .pass];
      ((s [evilswarmKetos.toMonster]).run (go ++ [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass])).map
        (·.atksOf .mine) = some [1750] ∧
      ((s [celticGuardian.toMonster]).run go).isSome = false) ∧
    (let s := State.setup
        { monsters := [{ constellarOmega.toMonster with xyzMats := [(constellarAcubens, false)] },
                       constellarAcubens.toMonster, celticGuardian.toMonster], hand := [darkHole] }
        { monsters := [constellarAcubens.toMonster] };
      (s.run [.quick 0 none [0], .pass, .pass, .activate 0 none, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2400, 800], [])) ∧
    (let s := State.setup { monsters := [gravekeepersHeretic.toMonster], hand := [darkHole, crusadiaPower],
                            spellTraps := [dinomistRush.toSet], deck := [gravekeepersHeretic] } {};
      (s.run [.activate 1 (some (.monster .mine 0))]).isSome = false ∧
      (s.run [.activateSet 0 none]).isSome = false ∧
      (s.run [.activate 0 none, .pass, .pass]).map (·.atksOf .mine) = some []) := by
  decide +kernel

/-! ## 残局 390：科技属 喷气猎鹰

自己场上有科技属 喷气猎鹰（3 星调整，攻 1400；作为同调素材送去墓地的场合，给与对方 500 伤害）和精灵剑士（4 星，攻 1400），额外卡组是
废铁死亡恶魔（7 星，攻 2700）。对手场上什么也没有，基本分 3300。

先同调召唤的话是 500 + 2700 = 3200，差 100。先用两只怪兽直接攻击，在主要阶段 2 再同调召唤：1400 + 1400 + 500 = 3300。 -/

def puzzle390 (lp : Nat) : State :=
  State.setup { monsters := [tGJetFalcon.toMonster, celticGuardian.toMonster], extra := [scrapArchfiend] } { lp }

theorem puzzle390_line :
    (puzzle390 3300).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .toMain2, .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle390_wins : (puzzle390 3300).Wins := by win_search

theorem puzzle390_lp3301 : ¬ (puzzle390 3301).Wins := by no_win_search

/-- 同调召唤被神之宣告无效的话素材的效果不诱发（对手只付了一半基本分）。被黑洞破坏、为上级召唤解放的话也不诱发。用心变得到控制权的
对方的喷气猎鹰作为素材的话，效果由持有者（对手）发动，受到伤害的是自己 -/
theorem puzzle390_rules :
    (let s := fun h st => State.setup
        { monsters := [tGJetFalcon.toMonster, celticGuardian.toMonster], extra := [scrapArchfiend], hand := h }
        { spellTraps := st };
      let lp := fun s : State => (s.atksOf .mine, (s.player .opp).lp);
      ((s [] []).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map lp = some ([2700], 7500) ∧
      ((s [] []).run [.extraSummon 0 [0, 1] false, .pass]).isSome = false ∧
      ((s [] [solemnJudgment.toSet]).run [.extraSummon 0 [0, 1] false, .activateSet 0 none, .pass, .pass]).map lp =
        some ([], 4000) ∧
      ((s [] [solemnJudgment.toSet]).run [.extraSummon 0 [0, 1] false, .activateSet 0 none, .pass, .pass,
        .trigger 0 none]).isSome = false ∧
      ((s [darkHole] []).run [.activate 0 none, .pass, .pass, .trigger 0 none]).isSome = false ∧
      ((s [summonedSkull] []).run [.summon 0 [0], .trigger 0 none]).isSome = false) ∧
    (let s := State.setup { monsters := [celticGuardian.toMonster], hand := [changeOfHeart],
                            extra := [scrapArchfiend] } { monsters := [tGJetFalcon.toMonster] };
      (s.run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none,
        .pass, .pass]).map (fun s => (s.atksOf .mine, (s.player .mine).lp, (s.player .opp).lp)) =
        some ([2700], 7500, 8000)) := by
  decide +kernel

/-! ## 残局 391：暗黑链齿怪

自己场上有暗黑链齿怪（1 星调整，攻 400；为暗属性同调怪兽的同调召唤而送去墓地的场合，可以把场上 1 张表侧表示的魔法·陷阱卡破坏）和
乌鸦天狗（5 星，攻 1850），额外卡组是大地之骑士 盖亚骑士（6 星，地属性，攻 2600）和天狼王 苍狼星（6 星，暗属性，攻 2400）。对手场上
有和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 2400。

同调召唤攻击力低一点的苍狼星，破坏和平使者。 -/

def puzzle391 (lp : Nat) : State :=
  State.setup { monsters := [sinisterSprocket.toMonster, crowGoblin.toMonster],
                extra := [gaiaKnightTheForceOfEarth, celestialWolfLordBlueSirius] }
    { lp, spellTraps := [Puzzles.faceUp messengerOfPeace] }

theorem puzzle391_line :
    (puzzle391 2400).isLethal [.extraSummon 1 [0, 1] false, .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle391_wins : (puzzle391 2400).Wins := by win_search

theorem puzzle391_lp2401 : ¬ (puzzle391 2401).Wins := by no_win_search

/-- 盖亚骑士不是暗属性，效果不诱发。可以不发动；盖放的卡不能成为对象，自己表侧表示的卡可以。没有表侧表示的魔法·陷阱卡的话不能发动。
氮素同调士要「氮素」同调怪兽才诱发 -/
theorem puzzle391_rules :
    (let s := fun st ost => State.setup
        { monsters := [sinisterSprocket.toMonster, crowGoblin.toMonster], spellTraps := st,
          extra := [gaiaKnightTheForceOfEarth, celestialWolfLordBlueSirius] } { spellTraps := ost };
      let f := fun s : State => ((s.player .mine).spellTraps.length, (s.player .opp).spellTraps.length);
      let st := [Puzzles.faceUp umi];
      let ost := [Puzzles.faceUp messengerOfPeace, mirrorForce.toSet];
      ((s st ost).run [.extraSummon 0 [0, 1] false, .trigger 0 (some (.spellTrap .opp 0))]).isSome = false ∧
      ((s st ost).run [.extraSummon 1 [0, 1] false, .pass, .pass, .pass, .toBattle]).map f = some (1, 2) ∧
      ((s st ost).run [.extraSummon 1 [0, 1] false, .trigger 0 (some (.spellTrap .opp 1))]).isSome = false ∧
      ((s st ost).run [.extraSummon 1 [0, 1] false, .trigger 0 (some (.spellTrap .mine 0)), .pass, .pass]).map f =
        some (0, 2) ∧
      ((s [] [mirrorForce.toSet]).run [.extraSummon 1 [0, 1] false, .trigger 0 (some (.spellTrap .opp 0))]).isSome =
        false) ∧
    (let s := State.setup { monsters := [nitroSynchron.toMonster, celticGuardian.toMonster], deck := [darkHole],
                            extra := [gaiaKnightTheForceOfEarth] } {};
      (s.run [.extraSummon 0 [0, 1] false, .trigger 0 none]).isSome = false ∧
      (s.run [.extraSummon 0 [0, 1] false, .pass, .pass]).map (·.atksOf .mine) = some [2600]) := by
  decide +kernel

/-! ## 残局 392：高超同调士

自己场上有高超同调士（4 星调整，攻 1600；为龙族怪兽的同调召唤而送去墓地的场合，那只怪兽的攻击力上升 800）和同调融合者（2 星，
攻 800），额外卡组是东方龙（6 星，龙族，攻 2300；同调召唤成功时，把对方场上 1 只同调怪兽破坏）和大地之骑士 盖亚骑士（6 星，战士族，
攻 2600）。对手场上有盖亚骑士，基本分 3100。

同调召唤东方龙：两个效果都诱发，盖亚骑士被破坏，2300 + 800 = 3100。 -/

def puzzle392 (lp : Nat) : State :=
  State.setup { monsters := [hyperSynchron.toMonster, synchroFusionist.toMonster],
                extra := [orientDragon, gaiaKnightTheForceOfEarth] }
    { lp, monsters := [gaiaKnightTheForceOfEarth.toMonster] }

theorem puzzle392_line :
    (puzzle392 3100).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .trigger 0 (some (.monster .opp 0)),
      .pass, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle392_wins : (puzzle392 3100).Wins := by win_search

theorem puzzle392_lp3101 : ¬ (puzzle392 3101).Wins := by no_win_search

/-- 盖亚骑士不是龙族，高超同调士的效果不诱发。上升的 800 是高超同调士的效果，禁忌的圣杯把东方龙的效果无效了也还在（再上升 400）。
同调融合者的效果也一起诱发，三个效果组成一个连锁；对手连锁奈落的落穴把东方龙除外的话，上升不了，盖亚骑士照样被破坏 -/
theorem puzzle392_rules :
    (let s := fun h st => State.setup
        { monsters := [hyperSynchron.toMonster, synchroFusionist.toMonster], hand := h, deck := [polymerization],
          extra := [orientDragon, gaiaKnightTheForceOfEarth] }
        { monsters := [gaiaKnightTheForceOfEarth.toMonster], spellTraps := st };
      let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).hand.length);
      ((s [] []).run [.extraSummon 1 [0, 1] false, .trigger 0 none, .pass, .pass,
        .choose (some (.deck 0 false))]).map f = some ([2600], [2600], 1) ∧
      ((s [forbiddenChalice] []).run [.extraSummon 0 [0, 1] false, .trigger 0 none,
        .trigger 0 (some (.monster .opp 0)), .pass, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map f = some ([3500], [], 0) ∧
      ((s [] [bottomlessTrapHole.toSet]).run [.extraSummon 0 [0, 1] false,
        .trigger 0 none, .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .activateSet 0 none, .pass, .pass,
        .choose (some (.deck 0 false))]).map f = some ([], [], 1)) := by
  decide +kernel

/-! ## 残局 393：暗海救生艇

自己场上有曼陀罗天使号手（4 星调整，攻 1900）和暗海救生艇（1 星，攻 0；作为同调素材送去墓地的场合，自己抽 1 张），额外卡组是
魔力人造人（5 星，攻 2400），墓地有青眼白龙，卡组最上面是死者苏生。对手场上什么也没有，基本分 5400。

同调召唤魔力人造人，抽到死者苏生：2400 + 3000 = 5400。 -/

def puzzle393 (lp : Nat) : State :=
  State.setup { monsters := [angelTrumpeter.toMonster, darkseaRescue.toMonster],
                extra := [magicalAndroid], deck := [monsterReborn], grave := [blueEyesWhiteDragon] } { lp }

theorem puzzle393_line :
    (puzzle393 5400).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle393_wins : (puzzle393 5400).Wins := by win_search

theorem puzzle393_lp5401 : ¬ (puzzle393 5401).Wins := by no_win_search

/-- 2 只暗海救生艇都作为素材的话抽 2 张。必发：不能不发动。用心变得到控制权的对方的暗海救生艇的话，抽卡的是对手 -/
theorem puzzle393_rules :
    (let s := State.setup
        { monsters := [angelTrumpeter.toMonster, darkseaRescue.toMonster, darkseaRescue.toMonster],
          extra := [gaiaKnightTheForceOfEarth, magicalAndroid], deck := [darkHole, raigeki, monsterReborn] } {};
      let f := fun s : State => (s.player .mine).hand.map (·.name);
      (s.run [.extraSummon 0 [0, 1, 2] false, .trigger 0 none, .trigger 0 none, .pass, .pass]).map f =
        some ["黑洞", "雷击"] ∧
      (s.run [.extraSummon 0 [0, 1, 2] false, .trigger 0 none, .pass]).isSome = false ∧
      (s.run [.extraSummon 1 [0, 1] false, .trigger 0 none, .pass, .pass]).map f = some ["黑洞"]) ∧
    (let s := State.setup { monsters := [angelTrumpeter.toMonster], hand := [changeOfHeart],
                            extra := [magicalAndroid], deck := [raigeki] }
        { monsters := [darkseaRescue.toMonster], deck := [darkHole] };
      (s.run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none,
        .pass, .pass]).map (fun s => ((s.player .mine).hand.length, (s.player .opp).hand.length)) = some (0, 1)) := by
  decide +kernel

/-! ## 残局 394：变更同调士

自己场上有变更同调士（1 星调整，攻 0；作为同调素材送去墓地的场合，把对方场上 1 只怪兽的表示形式变更）和乌鸦天狗（5 星，攻 1850），
额外卡组是大地之骑士 盖亚骑士（6 星，攻 2600）。对手场上有守备表示的千年盾（攻 0 / 守 3000），基本分 2600。

同调召唤盖亚骑士，千年盾变成攻击表示：2600 − 0 = 2600。 -/

def puzzle394 (lp : Nat) : State :=
  State.setup { monsters := [changerSynchron.toMonster, crowGoblin.toMonster], extra := [gaiaKnightTheForceOfEarth] }
    { lp, monsters := [millenniumShield.toMonster .defense] }

theorem puzzle394_line :
    (puzzle394 2600).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle394_wins : (puzzle394 2600).Wins := by win_search

theorem puzzle394_lp2601 : ¬ (puzzle394 2601).Wins := by no_win_search

/-- 里侧守备表示的怪兽变成表侧攻击表示，食人虫的反转效果会诱发（对手发动，破坏盖亚骑士）；攻击表示的怪兽变成守备表示。不能以自己的
怪兽为对象 -/
theorem puzzle394_rules :
    (let s := State.setup
        { monsters := [changerSynchron.toMonster, crowGoblin.toMonster], extra := [gaiaKnightTheForceOfEarth] }
        { monsters := [manEaterBug.toMonster .faceDown, celticGuardian.toMonster] };
      let go := fun t => [Action.extraSummon 0 [0, 1] false, .trigger 0 (some t), .pass, .pass];
      (s.run (go (.monster .opp 0) ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass])).map
        (fun s => (s.atksOf .mine, (s.player .opp).monsters.map (·.pos))) =
        some ([], [Position.attack, Position.attack]) ∧
      (s.run (go (.monster .opp 1))).map (fun s => (s.player .opp).monsters.map (·.pos)) =
        some [Position.faceDown, Position.defense] ∧
      (s.run (go (.monster .mine 0))).isSome = false) := by
  decide +kernel

/-! ## 残局 395：攻击吸取者

自己场上有攻击吸取者（1 星调整，攻 0；作为同调素材送去墓地的场合，对方场上 1 只表侧表示怪兽的攻击力直到结束阶段下降 1000）、
精灵剑士（4 星，攻 1400）和 X-剑士 安娜佩瑞拉（攻 1800），额外卡组是魔力人造人（5 星，攻 2400）。对手场上有青眼白龙（攻 3000），
基本分 2200。

青眼白龙变成 2000：(2400 − 2000) + 1800 = 2200。 -/

def puzzle395 (lp : Nat) : State :=
  State.setup { monsters := [attackGainer.toMonster, celticGuardian.toMonster, xSaberAnuPiranha.toMonster],
                extra := [magicalAndroid] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle395_line :
    (puzzle395 2200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle395_wins : (puzzle395 2200).Wins := by win_search

theorem puzzle395_lp2201 : ¬ (puzzle395 2201).Wins := by no_win_search

/-- 速攻扳手骑士让攻击力下降 500，里侧表示的怪兽不能成为对象；两只调整先后用来同调召唤的话一共下降 1500。对象变成里侧守备表示的话，
下降的攻击力复原 -/
theorem puzzle395_rules :
    (let s := State.setup
        { monsters := [attackGainer.toMonster, celticGuardian.toMonster, quickSpanKnight.toMonster,
                       babyDragon.toMonster], extra := [magicalAndroid, gaiaKnightTheForceOfEarth],
          hand := [bookOfMoon] }
        { monsters := [blueEyesWhiteDragon.toMonster, manEaterBug.toMonster .faceDown] };
      let a := [Action.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp 0)), .pass, .pass];
      let b := fun t => [Action.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp t)), .pass, .pass];
      (s.run a).map (·.atksOf .opp) = some [2000, 450] ∧
      (s.run (a ++ b 0)).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2400, 2600], [1500, 450]) ∧
      (s.run (a ++ b 1)).isSome = false ∧
      (s.run (a ++ [.activate 0 (some (.monster .opp 0)), .pass, .pass])).map (·.atksOf .opp) =
        some [3000, 450]) := by
  decide +kernel

/-! ## 残局 396：大日立方体

自己场上有大日立方体（3 星调整，攻 800；为光属性怪兽的同调召唤而送去墓地的场合，可以从卡组把 1 张装备魔法卡加入手卡）和数字机灵
（2 星，攻 1500），额外卡组是魔力人造人（5 星，光属性，攻 2400），卡组里有光之城（光属性怪兽才能装备，攻击力上升 700）和黑项链
（攻击力上升 500）。对手场上什么也没有，基本分 3100。

同调召唤魔力人造人，把光之城加入手卡装备：2400 + 700 = 3100。 -/

def puzzle396 (lp : Nat) : State :=
  State.setup { monsters := [vylonCube.toMonster, digitron.toMonster],
                extra := [magicalAndroid], deck := [shinePalace, blackPendant] } { lp }

theorem puzzle396_line :
    (puzzle396 3100).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle396_wins : (puzzle396 3100).Wins := by win_search

theorem puzzle396_lp3101 : ¬ (puzzle396 3101).Wins := by no_win_search

/-- 伤痕战士（地属性）的话不诱发；卡组里没有装备魔法卡的话不能发动。阳光妖精：光属性的话回复 1000 基本分，伤痕战士的话不诱发。
奥火法师：卡组里没有「爆裂模式」的话不能发动 -/
theorem puzzle396_rules :
    (let s := fun ms deck => State.setup { monsters := ms, extra := [magicalAndroid, scarredWarrior], deck } {};
      let c := [vylonCube.toMonster, digitron.toMonster];
      let p := [sunnyPixie.toMonster, celticGuardian.toMonster];
      ((s c [darkHole, shinePalace]).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
        .choose (some (.deck 1 false))]).map (fun s => (s.player .mine).hand.map (·.name)) = some ["光之城"] ∧
      ((s c [darkHole, shinePalace]).run [.extraSummon 1 [0, 1] false, .trigger 0 none]).isSome = false ∧
      ((s c [darkHole]).run [.extraSummon 0 [0, 1] false, .trigger 0 none]).isSome = false ∧
      ((s p []).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map (fun s => (s.player .mine).lp) =
        some 9000 ∧
      ((s p []).run [.extraSummon 1 [0, 1] false, .trigger 0 none]).isSome = false ∧
      ((s [arcaneApprentice.toMonster, babyDragon.toMonster] [darkHole]).run [.extraSummon 0 [0, 1] false,
        .trigger 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 397：二角兽

自己场上有泽塔次元的魔术王（4 星调整，攻 1600）和二角兽（4 星，攻 800；作为同调素材送去墓地的场合，从对方卡组上面把 2 张卡送去墓地），
额外卡组是正义盟军 灯眼怪（8 星，攻 2400；对方墓地每有 1 只光属性怪兽，攻击力上升 200）。对手卡组最上面是青眼白龙和古代精灵，
基本分 2800。

两张都是光属性：2400 + 400 = 2800。 -/

def puzzle397 (lp : Nat) : State :=
  State.setup { monsters := [theMagicalKingOfDimensionZeta.toMonster, bicornReem.toMonster],
                extra := [allyOfJusticeLightGazer] }
    { lp, deck := [blueEyesWhiteDragon, ancientElf, ancientElf] }

theorem puzzle397_line :
    (puzzle397 2800).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle397_wins : (puzzle397 2800).Wins := by win_search

theorem puzzle397_lp2801 : ¬ (puzzle397 2801).Wins := by no_win_search

/-- 魔法卡不算光属性怪兽；卡组只剩 1 张的话只送 1 张。必发 -/
theorem puzzle397_rules :
    (let s := fun deck => State.setup { monsters := [theMagicalKingOfDimensionZeta.toMonster, bicornReem.toMonster],
                                        extra := [allyOfJusticeLightGazer] } { deck };
      let go := [Action.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass];
      let f := fun s : State => (s.atksOf .mine, (s.player .opp).grave.length, (s.player .opp).deck.length);
      ((s [darkHole, ancientElf, ancientElf]).run go).map f = some ([2600], 2, 1) ∧
      ((s [ancientElf]).run go).map f = some ([2600], 1, 0) ∧
      ((s [ancientElf]).run [.extraSummon 0 [0, 1] false, .pass]).isSome = false) := by
  decide +kernel

/-! ## 残局 398：同调融合者

自己场上有调整战士（3 星调整，攻 1600）和同调融合者（2 星，攻 800；作为同调素材送去墓地的场合，可以从卡组把 1 张「融合」魔法卡加入
手卡），手卡是暗黑骑士 盖亚和诅咒之龙，额外卡组是魔力人造人（5 星，攻 2400）和龙骑士 盖亚（攻 2600），卡组里有融合。对手场上什么也
没有，基本分 5000。

同调召唤魔力人造人，把融合加入手卡，融合召唤龙骑士 盖亚：2400 + 2600 = 5000。 -/

def puzzle398 (lp : Nat) : State :=
  State.setup { monsters := [tuneWarrior.toMonster, synchroFusionist.toMonster],
                hand := [gaiaTheFierceKnight, curseOfDragon],
                extra := [magicalAndroid, gaiaTheDragonChampion], deck := [polymerization] }
    { lp }

theorem puzzle398_line :
    (puzzle398 5000).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 2 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle398_wins : (puzzle398 5000).Wins := by win_search

theorem puzzle398_lp5001 : ¬ (puzzle398 5001).Wins := by no_win_search

/-- 瞬间融合、简易融合也是「融合」魔法卡；陷阱卡（融合体驱除装置）、没有「融合」字样的卡不行 -/
theorem puzzle398_rules :
    (let s := State.setup { monsters := [tuneWarrior.toMonster, synchroFusionist.toMonster], extra := [magicalAndroid],
                            deck := [antiFusionDevice, flashFusion, darkHole, instantFusion] } {};
      let go := fun i => (s.run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
        .choose (some (.deck i false))]).map (fun s => (s.player .mine).hand.map (·.name));
      go 0 = none ∧ go 1 = some ["瞬间融合"] ∧ go 2 = none ∧ go 3 = some ["简易融合"]) := by
  decide +kernel

/-! ## 残局 399：鲜花同调士

自己场上有鲜花同调士（2 星调整，攻 400；作为同调素材送去墓地的场合，可以从手卡把 1 只 2 星以下的怪兽特殊召唤），手卡是宝贝龙（3 星，
攻 1200）和数字机灵（2 星，攻 1500），额外卡组是魔力人造人（5 星，攻 2400）。对手场上什么也没有，基本分 3900。

召唤宝贝龙，同调召唤魔力人造人，再特殊召唤数字机灵：2400 + 1500 = 3900。 -/

def puzzle399 (lp : Nat) : State :=
  State.setup { monsters := [fleurSynchron.toMonster], hand := [babyDragon, digitron], extra := [magicalAndroid] }
    { lp }

theorem puzzle399_line :
    (puzzle399 3900).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .choose (some (.hand 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle399_wins : (puzzle399 3900).Wins := by win_search

theorem puzzle399_lp3901 : ¬ (puzzle399 3901).Wins := by no_win_search

/-- 可以守备表示特殊召唤；手卡里没有 2 星以下的怪兽的话不能发动 -/
theorem puzzle399_rules :
    (let s := fun h => State.setup { monsters := [fleurSynchron.toMonster, babyDragon.toMonster], hand := h,
                                     extra := [magicalAndroid] } {};
      ((s [babyDragon, digitron]).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
        .choose (some (.hand 1 true))]).map (fun s => (s.player .mine).monsters.map (·.pos)) =
        some [Position.attack, Position.defense] ∧
      ((s [babyDragon, digitron]).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
        .choose (some (.hand 0 false))]).isSome = false ∧
      ((s [babyDragon]).run [.extraSummon 0 [0, 1] false, .trigger 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 400：黑羽-突风之颪

自己场上有黑羽-苍炎之修罗（4 星，攻 1800），手卡是黑羽-突风之颪（1 星调整，攻 400；自己场上有「黑羽-突风之颪」以外的「黑羽」怪兽
存在的场合可以从手卡特殊召唤，1 回合只能有 1 次；作为同调素材送去墓地的场合，可以把场上 1 只怪兽的表示形式变更）和白骨（1 星，
攻 300），额外卡组是黑羽-兵翼鸦（6 星，攻 2300，贯穿；攻击守备表示怪兽的场合，攻击力上升 500）。对手场上有幻之狮鹫（攻 2000 / 守 0），
基本分 2800。

特殊召唤突风之颪，召唤白骨，用 3 只怪兽同调召唤兵翼鸦，把幻之狮鹫变成守备表示：2300 + 500 − 0 = 2800。 -/

def puzzle400 (lp : Nat) : State :=
  State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster], hand := [blackwingOroshiTheSquall, skullServant],
                extra := [blackwingArmedWing] }
    { lp, monsters := [phantomGryphon.toMonster] }

theorem puzzle400_line :
    (puzzle400 2800).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [], .pass, .pass,
      .extraSummon 0 [0, 1, 2] false, .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle400_wins : (puzzle400 2800).Wins := by win_search

theorem puzzle400_lp2801 : ¬ (puzzle400 2801).Wins := by no_win_search

/-- 1 回合只能这样特殊召唤 1 次；场上只有突风之颪自己、「黑羽」怪兽是里侧表示的话不行。也可以把自己的怪兽变成守备表示，可以不发动 -/
theorem puzzle400_rules :
    (let s := fun ms h => State.setup { monsters := ms, hand := h, extra := [vortexTheWhirlwind] }
        { monsters := [phantomGryphon.toMonster] };
      let two := [blackwingOroshiTheSquall, blackwingOroshiTheSquall];
      let f := fun s : State => ((s.player .mine).monsters.map (·.pos), (s.player .opp).monsters.map (·.pos));
      ((s [blackwingShuraTheBlueFlame.toMonster] two).run [.proc 0 false [], .pass, .pass]).isSome = true ∧
      ((s [blackwingShuraTheBlueFlame.toMonster] two).run [.proc 0 false [], .pass, .pass, .proc 0 false []]).isSome =
        false ∧
      ((s [blackwingOroshiTheSquall.toMonster] two).run [.proc 0 false []]).isSome = false ∧
      ((s [blackwingShuraTheBlueFlame.toMonster .faceDown] two).run [.proc 0 false []]).isSome = false ∧
      ((s [blackwingOroshiTheSquall.toMonster, blueWingedCrown.toMonster] []).run [.extraSummon 0 [0, 1] false,
        .trigger 0 (some (.monster .mine 0)), .pass, .pass]).map f = some ([Position.defense], [Position.attack]) ∧
      ((s [blackwingOroshiTheSquall.toMonster, blueWingedCrown.toMonster] []).run [.extraSummon 0 [0, 1] false, .pass,
        .pass, .pass]).map f = some ([Position.attack], [Position.attack])) := by
  decide +kernel

end YuGiOh.Puzzles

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

end YuGiOh.Puzzles

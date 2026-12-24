import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 401～425

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 401：电子界白帽客

自己场上有 X-剑士 安娜佩瑞拉（攻 1800）和精灵剑士（攻 1400），都是战士族，手卡是电子界白帽客（攻 1800；自己场上有 2 只以上同种族的
怪兽存在的场合可以从手卡特殊召唤，1 回合只能有 1 次；作为连接素材送去墓地的场合，可以让对方场上的全部怪兽的攻击力直到回合结束时
下降 1000），额外卡组是 LAN喙嘴龙（LINK-2，攻 1200）。对手场上有恶魔召唤（攻 2500），基本分 1500。

特殊召唤白帽客，和精灵剑士一起连接召唤 LAN喙嘴龙，恶魔召唤变成 1500：(1800 − 1500) + 1200 = 1500。 -/

def puzzle401 (lp : Nat) : State :=
  State.setup { monsters := [xSaberAnuPiranha.toMonster, celticGuardian.toMonster], hand := [cyberseWhiteHat],
                extra := [lANphorhynchus] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle401_line :
    (puzzle401 1500).isLethal [.proc 0 false [], .pass, .pass, .extraSummon 0 [1, 2] false (.emz false),
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle401_wins : (puzzle401 1500).Wins := by win_search

theorem puzzle401_lp1501 : ¬ (puzzle401 1501).Wins := by no_win_search

/-- 里侧表示的怪兽不算「同种族」，种族不同的怪兽不行。2 只白帽客作为素材的话下降 2000，里侧表示的怪兽不变；对方场上没有表侧表示的
怪兽的话不能发动。作为同调素材的话不诱发 -/
theorem puzzle401_rules :
    (let s := fun ms om => State.setup { monsters := ms, hand := [cyberseWhiteHat],
                                         extra := [lANphorhynchus, scrapArchfiend] } { monsters := om };
      let hats := [cyberseWhiteHat.toMonster, cyberseWhiteHat.toMonster, waterSpirit.toMonster];
      ((s [celticGuardian.toMonster, xSaberAnuPiranha.toMonster] []).run [.proc 0 false []]).isSome = true ∧
      ((s [celticGuardian.toMonster, xSaberAnuPiranha.toMonster .faceDown] []).run [.proc 0 false []]).isSome = false ∧
      ((s [celticGuardian.toMonster, babyDragon.toMonster] []).run [.proc 0 false []]).isSome = false ∧
      ((s hats [summonedSkull.toMonster, summonedSkull.toMonster .faceDown]).run
        [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none, .trigger 0 none, .pass, .pass]).map
        (·.atksOf .opp) = some [500, 2500] ∧
      ((s hats [summonedSkull.toMonster .faceDown]).run
        [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none]).isSome = false ∧
      ((s hats [summonedSkull.toMonster]).run [.extraSummon 1 [0, 2] false, .trigger 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 402：骷髅骑士

自己场上有骷髅骑士（3 星，攻 1000；把这张卡解放对恶魔族怪兽上级召唤的场合，从卡组把 1 只「骷髅骑士」特殊召唤），手卡是恶魔召唤
（6 星，恶魔族，攻 2500），卡组里还有 1 只骷髅骑士。对手场上什么也没有，基本分 3500。

解放骷髅骑士召唤恶魔召唤：2500 + 1000 = 3500。 -/

def puzzle402 (lp : Nat) : State :=
  State.setup { monsters := [skullKnight2.toMonster], hand := [summonedSkull], deck := [skullKnight2] } { lp }

theorem puzzle402_line :
    (puzzle402 3500).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle402_wins : (puzzle402 3500).Wins := by win_search

theorem puzzle402_lp3501 : ¬ (puzzle402 3501).Wins := by no_win_search

/-- 拉长石龙不是恶魔族，不诱发；盖放恶魔召唤、召唤被神之宣告无效的话也不诱发。侵入魔鬼的呼唤者要「侵入魔鬼」怪兽才诱发。必发：不能不
发动 -/
theorem puzzle402_rules :
    (let s := fun m h st => State.setup { monsters := [m], hand := [h], deck := [skullKnight2, steelswarmCaller] }
        { spellTraps := st };
      let t := Action.trigger 0 none;
      ((s skullKnight2.toMonster summonedSkull []).run [.summon 0 [0], t, .pass, .pass,
        .choose (some (.deck 0 true))]).map (·.atksOf .mine) = some [2500, 1000] ∧
      ((s skullKnight2.toMonster summonedSkull []).run [.summon 0 [0], .pass]).isSome = false ∧
      ((s skullKnight2.toMonster labradoriteDragon []).run [.summon 0 [0], t]).isSome = false ∧
      ((s skullKnight2.toMonster summonedSkull []).run [.set 0 [0], t]).isSome = false ∧
      ((s skullKnight2.toMonster summonedSkull [solemnJudgment.toSet]).run [.summon 0 [0], .activateSet 0 none, .pass,
        .pass, t]).isSome = false ∧
      ((s steelswarmCaller.toMonster summonedSkull []).run [.summon 0 [0], t]).isSome = false) := by
  decide +kernel

/-! ## 残局 403：念力王牌机师

自己场上有念力王牌机师（2 星，攻 1000；怪兽区域的这张卡被解放的场合，可以把场上 1 张卡破坏）和精灵剑士（攻 1400），手卡是恶魔召唤
（6 星，攻 2500）。对手场上有青眼白龙（攻 3000），基本分 3900。

解放念力王牌机师召唤恶魔召唤，破坏青眼白龙：2500 + 1400 = 3900。 -/

def puzzle403 (lp : Nat) : State :=
  State.setup { monsters := [psychicAce.toMonster, celticGuardian.toMonster], hand := [summonedSkull] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle403_line :
    (puzzle403 3900).isLethal [.summon 0 [0], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle403_wins : (puzzle403 3900).Wins := by win_search

theorem puzzle403_lp3901 : ¬ (puzzle403 3901).Wins := by no_win_search

/-- 为盖放而解放、作为加农炮兵的代价解放（500 伤害之后再发动）也诱发；可以破坏盖放的卡，也可以不发动。作为同调素材、被黑洞破坏的话不是
被解放，不诱发。进化虫·圣诱蛇：卡组里没有「进化龙」怪兽的话不能发动 -/
theorem puzzle403_rules :
    (let s := fun ms h => State.setup
        { monsters := ms, hand := [h], deck := [evoltileWestlo], extra := [magicalAndroid] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] };
      let f := fun s : State => (s.atksOf .opp, (s.player .opp).spellTraps.length, (s.player .opp).lp);
      let mirror := Action.trigger 0 (some (.spellTrap .opp 0));
      ((s [psychicAce.toMonster] summonedSkull).run [.set 0 [0], mirror, .pass, .pass]).map f =
        some ([3000], 0, 8000) ∧
      ((s [psychicAce.toMonster] summonedSkull).run [.summon 0 [0], .pass, .pass, .pass, .toBattle]).map f =
        some ([3000], 1, 8000) ∧
      ((s [psychicAce.toMonster, cannonSoldier.toMonster] summonedSkull).run [.ignite 1 [0] none, .pass, .pass,
        .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map f = some ([], 1, 7500) ∧
      ((s [psychicAce.toMonster, tuneWarrior.toMonster] summonedSkull).run [.extraSummon 0 [0, 1] false,
        mirror]).isSome = false ∧
      ((s [psychicAce.toMonster] darkHole).run [.activate 0 none, .pass, .pass, mirror]).isSome = false ∧
      ((s [evoltileNajasho.toMonster] summonedSkull).run [.summon 0 [0], .trigger 0 none]).isSome = false) := by
  decide +kernel

end YuGiOh.Puzzles

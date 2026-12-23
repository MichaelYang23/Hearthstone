import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 351～375

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 351：加速之光

手卡是精灵剑士（攻 1400）、加速之光（自己场上没有怪兽的场合，从卡组把 1 只 4 星以下的「光子」或「银河」怪兽特殊召唤；这张卡
发动的回合，自己不能通常召唤）和死者苏生，卡组里有光子粉碎者（4 星，攻 2000），墓地有黑魔术师（攻 2500）。对手场上什么也没有，
基本分 4500。

先发动加速之光，特殊召唤光子粉碎者，再用死者苏生：2000 + 2500 = 4500。先召唤精灵剑士、先用死者苏生的话都不能再发动加速之光。 -/

def puzzle351 (lp : Nat) : State :=
  State.setup { hand := [celticGuardian, accellight, monsterReborn], deck := [photonCrusher], grave := [darkMagician] }
    { lp }

theorem puzzle351_line :
    (puzzle351 4500).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 1 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle351_wins : (puzzle351 4500).Wins := by win_search

theorem puzzle351_lp4501 : ¬ (puzzle351 4501).Wins := by no_win_search

/-- 加速之光之后不能通常召唤，通常召唤之后不能发动加速之光；不能选 5 星以上的。银河远征：自己场上有 5 星以上的「光子」或「银河」
怪兽才能发动，从卡组特殊召唤 5 星以上的，守备表示。多样进化：检索「进化虫」或「进化龙」怪兽。缝合苏生：墓地没有「毛绒动物」或
「魔玩具」怪兽的话不能发动 -/
theorem puzzle351_rules :
    (let s := State.setup { hand := [celticGuardian, accellight], deck := [photonWyvern, photonCrusher] } {};
      (s.run [.activate 1 none, .pass, .pass, .choose (some (.deck 1 false)), .summon 0 []]).isSome = false ∧
      (s.run [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
      (s.run [.summon 0 [], .pass, .pass, .activate 0 none]).isSome = false) ∧
    (let s := State.setup { monsters := [photonCaesar.toMonster], hand := [galaxyExpedition, galaxyExpedition],
                            deck := [photonCrusher, photonWyvern, photonCaesar] } {};
      let go := [Action.activate 0 none, .pass, .pass];
      (s.run (go ++ [.choose (some (.deck 1 true))])).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
        some [("光子帝王", .attack), ("光子翼龙", .defense)] ∧
      (s.run (go ++ [.choose (some (.deck 1 false))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 0 true))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 1 true)), .activate 0 none])).isSome = false) ∧
    ((State.setup { monsters := [photonCrusher.toMonster], hand := [galaxyExpedition], deck := [photonWyvern] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [evoDiversity], deck := [celticGuardian, evoltileOdonto] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map (fun s => s.me.hand.map (·.name)) =
      some ["进化虫·半甲齿龟"] ∧
    ((State.setup { hand := [sutureRebirth], grave := [celticGuardian] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 352：灵魂释放和无限恐龙

自己场上有红莲魔兽 塔·伊沙（攻击力·守备力是自己除外的卡的数量 × 400），手卡是无限恐龙（4 星；原本的攻击力变成自己除外的恐龙族
怪兽的数量 × 1000）和灵魂释放（双方墓地的卡最多 5 张除外），墓地有沟壑伶盗龙（恐龙族）和精灵剑士。对手场上什么也没有，基本分
1800。

把 2 张都除外，再通常召唤无限恐龙：2 × 400 + 1 × 1000 = 1800。 -/

def puzzle352 (lp : Nat) : State :=
  State.setup { monsters := [grenMajuDaEiza.toMonster], hand := [tyrannoInfinity, soulRelease],
                grave := [uraby, celticGuardian] } { lp }

theorem puzzle352_line :
    (puzzle352 1800).isLethal [.activate 1 (some (.graves [0, 1] [])), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle352_wins : (puzzle352 1800).Wins := by win_search

theorem puzzle352_lp1801 : ¬ (puzzle352 1801).Wins := by no_win_search

/-- 收缩把无限恐龙原本的攻击力变成一半之后，除外的恐龙族怪兽增加也不变，没有收缩的话跟着变。原始太阳 赫利俄斯：双方除外的怪兽
每有 1 只 100，魔法卡不算。失落守护者：只有原本的守备力按自己除外的岩石族怪兽的数量 × 700。枯鲽叶 替代鲽：对方墓地的卡每有 1 张
200。寄生体 壁虱：场上的衍生物每有 1 只 500 -/
theorem puzzle352_rules :
    (let s := State.setup { monsters := [tyrannoInfinity.toMonster], hand := [shrink, soulRelease],
                            grave := [uraby, uraby], banished := [uraby] } {};
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.graves [0, 1] [])), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [500] ∧
      (s.run [.activate 1 (some (.graves [0, 1] [])), .pass, .pass]).map (fun s => s.atksOf .mine) = some [3000] ∧
      (s.run [.activate 1 (some (.graves [0, 1] [])), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [1500]) ∧
    ((State.setup { monsters := [heliosThePrimordialSun.toMonster, lostGuardian.toMonster, leafplacePlaice.toMonster,
                                 grenMajuDaEiza.toMonster],
                    hand := [soulRelease], grave := [giantSoldierOfStone, hinotama, uraby],
                    banished := [giantSoldierOfStone] }
        { grave := [darkMagician, hinotama], banished := [blueEyesWhiteDragon, hinotama] }).run
      [.activate 0 (some (.graves [0, 1] [0])), .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
      some ([400, 100, 200, 1200], [400, 1400, 200, 1200]) ∧
    ((State.setup { monsters := [parasiticTicky.toMonster], hand := [scapegoat] } {}).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine).head?) = some (some 2000) := by
  decide +kernel

end YuGiOh.Puzzles

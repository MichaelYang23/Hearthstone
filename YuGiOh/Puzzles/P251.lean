import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 251～275

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 251：指挥骑士

自己场上有黑魔术师（攻 2500）和双生精灵（攻 1900）。对手场上是攻击表示的指挥骑士和精灵剑士：指挥骑士让战士族怪兽的
攻击力上升 400，两只都是战士族，各是 1600 和 1800。

对手场上有别的怪兽时，指挥骑士不能被选择为攻击对象。黑魔术师先攻击精灵剑士（700），之后只剩指挥骑士，
双生精灵攻击它（300），1000。（能先攻击指挥骑士的话，精灵剑士就只剩 1400，可以打出 900 + 500。） -/

def puzzle251 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster] }
    { lp, monsters := [commandKnight.toMonster, celticGuardian.toMonster] }

/-- 黑魔术师攻击精灵剑士，双生精灵攻击指挥骑士 -/
theorem puzzle251_line :
    (puzzle251 1000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle251_wins : (puzzle251 1000).Wins := by win_search

theorem puzzle251_lp1001 : ¬ (puzzle251 1001).Wins := by no_win_search

/-- 指挥骑士不能被选择为攻击对象；精灵剑士被破坏之后可以。里侧表示的怪兽也算「其他怪兽」；只有指挥骑士的话可以攻击它 -/
theorem puzzle251_rules :
    ((puzzle251 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome)) = some (false, true) ∧
    ((puzzle251 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.opp.lp, (s.step (.attack 1 (some 0))).isSome)) =
      some (["指挥骑士"], 7300, true) ∧
    ((State.setup { monsters := [geminiElf.toMonster] }
      { monsters := [commandKnight.toMonster, mysticalElf.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [geminiElf.toMonster] } { monsters := [commandKnight.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) = some true := by
  decide

/-! ## 残局 252：两只冲锋陷阵的队长

自己场上有双生精灵（攻 1900）和精灵剑士（攻 1400），手卡是地割。对手场上是 2 只攻击表示的冲锋陷阵的队长（攻 1200）。

每只队长都保护另一只（战士族），两只都不能被选择为攻击对象；它们还在场上，也不能直接攻击。地割破坏 1 只
（攻击力一样，自己选），双生精灵攻击剩下的那只（700），精灵剑士直接攻击（1400），2100。 -/

def puzzle252 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, celticGuardian.toMonster], hand := [fissure] }
    { lp, monsters := [maraudingCaptain.toMonster, maraudingCaptain.toMonster] }

/-- 地割破坏 1 只队长；双生精灵攻击另一只，精灵剑士直接攻击 -/
theorem puzzle252_line :
    (puzzle252 2100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .opp 0)), .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle252_wins : (puzzle252 2100).Wins := by win_search

theorem puzzle252_lp2101 : ¬ (puzzle252 2101).Wins := by no_win_search

/-- 两只队长都在的话，哪只怪兽都不能攻击 -/
theorem puzzle252_rules :
    ((puzzle252 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome,
        (s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false, false, false) := by
  decide

/-! ## 残局 253：钢钻龙和电子化芭蕾裙

自己场上有钢钻龙（攻 1600）和电子化芭蕾裙（攻 1000），手卡是地割。对手场上是攻击表示的青眼白龙（攻 3000）和
精灵剑士（攻 1400）。

钢钻龙：对方的魔法与陷阱区没有卡、对方的怪兽全是攻击力 1600 以上的表侧表示怪兽的话，可以直接攻击。
电子化芭蕾裙：对方的怪兽全是攻击力比它高的表侧表示怪兽的话，可以直接攻击。精灵剑士只有 1400，钢钻龙不能直接攻击
（攻击精灵剑士只有 200，加上电子化芭蕾裙的 1000 是 1200）。地割破坏攻击力最低的精灵剑士，两只都直接攻击，2600。 -/

def puzzle253 (lp : Nat) : State :=
  State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster], hand := [fissure] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster] }

/-- 地割破坏精灵剑士；钢钻龙和电子化芭蕾裙都直接攻击 -/
theorem puzzle253_line :
    (puzzle253 2600).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle253_wins : (puzzle253 2600).Wins := by win_search

theorem puzzle253_lp2601 : ¬ (puzzle253 2601).Wins := by no_win_search

/-- 精灵剑士在的时候只有电子化芭蕾裙能直接攻击。对方盖放着卡的话钢钻龙不能直接攻击；对方有里侧表示的怪兽的话
两只都不能；对方怪兽的攻击力和电子化芭蕾裙一样（不比它高）的话也不能 -/
theorem puzzle253_rules :
    ((puzzle253 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [darkHole.toSet] }).run
      [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster, kozaky.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [cyberTutu.toMonster] } { monsters := [cyberTutu.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false := by
  decide

/-! ## 残局 254：暗之住人 暗影杀手和火箭弹跳手

自己场上有暗之住人 暗影杀手（攻 1400）和火箭弹跳手（攻 1000），手卡是『攻击』封禁和旋风。对手场上是攻击表示的
青眼白龙（攻 3000）和守备表示的千年盾（守 3000），魔法与陷阱区盖放着黑洞。

暗影杀手：对方场上没有攻击表示的怪兽的话，可以直接攻击。火箭弹跳手：对方场上只有守备表示的怪兽
（魔法与陷阱区也没有卡）的话，可以直接攻击。『攻击』封禁把青眼白龙变成守备表示，旋风破坏盖放的黑洞，
两只都直接攻击，2400。只用『攻击』封禁的话只有暗影杀手能直接攻击（1400）。 -/

def puzzle254 (lp : Nat) : State :=
  State.setup { monsters := [shadowslayer.toMonster, rocketJumper.toMonster],
                hand := [blockAttack, mysticalSpaceTyphoon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, millenniumShield.toMonster .defense],
      spellTraps := [darkHole.toSet] }

/-- 『攻击』封禁把青眼白龙变成守备表示，旋风破坏黑洞；两只都直接攻击 -/
theorem puzzle254_line :
    (puzzle254 2400).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle254_wins : (puzzle254 2400).Wins := by win_search

theorem puzzle254_lp2401 : ¬ (puzzle254 2401).Wins := by no_win_search

/-- 青眼白龙攻击表示的时候两只都不能直接攻击；变成守备表示之后，对方还盖放着黑洞，只有暗影杀手能。
里侧表示的怪兽也是守备表示 -/
theorem puzzle254_rules :
    ((puzzle254 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((puzzle254 8000).run [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((State.setup { monsters := [shadowslayer.toMonster, rocketJumper.toMonster] }
      { monsters := [kozaky.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, true) := by
  decide

/-! ## 残局 255：元素英雄 水手侠和冰结界的水影

自己场上有元素英雄 水手侠（攻 1400）和冰结界的水影（攻 1200），魔法与陷阱区盖放着月之书。对手场上是攻击表示的
青眼白龙（攻 3000）。

水手侠：自己的魔法与陷阱区有盖放的卡的话，可以直接攻击。冰结界的水影：自己场上表侧表示的怪兽全是 2 星以下的话，
可以直接攻击；5 星的水手侠表侧表示在场上的时候不行。水手侠先直接攻击（1400），之后发动月之书把水手侠变成
里侧守备表示，冰结界的水影再直接攻击（1200），2600。先发动月之书的话，水手侠不能直接攻击（变成里侧表示的话也不能攻击）。 -/

def puzzle255 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROMariner.toMonster, dewdarkOfTheIceBarrier.toMonster],
                spellTraps := [bookOfMoon.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 水手侠直接攻击；月之书把水手侠变成里侧守备表示，冰结界的水影直接攻击 -/
theorem puzzle255_line :
    (puzzle255 2600).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.monster .mine 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle255_wins : (puzzle255 2600).Wins := by win_search

theorem puzzle255_lp2601 : ¬ (puzzle255 2601).Wins := by no_win_search

/-- 开始只有水手侠能直接攻击；月之书先用在水手侠身上的话只有冰结界的水影能，用在青眼白龙身上的话两只都不能。
场地魔法卡盖放着不算。永火弓手：没有手卡的话可以直接攻击；6 星，表侧表示在场上的话冰结界的水影不能直接攻击 -/
theorem puzzle255_rules :
    ((puzzle255 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((puzzle255 8000).run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((puzzle255 8000).run [.activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [elementalHEROMariner.toMonster], spellTraps := [forest.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [infernityArcher.toMonster, dewdarkOfTheIceBarrier.toMonster], hand := [fissure] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [infernityArcher.toMonster, dewdarkOfTheIceBarrier.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((State.setup
      { monsters := [dewdarkOfTheIceBarrier.toMonster, kozaky.toMonster, infernityArcher.toMonster .faceDown] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some true := by
  decide +kernel

/-! ## 残局 256：古代的机械巨人和古代的机械士兵

自己场上有古代的机械士兵（攻 1300）和两只平庸鬼，手卡是古代的机械巨人（攻 3000，贯穿）。对手场上是守备表示的
精灵剑士（守 1200），魔法与陷阱区盖放着神圣防护罩 -反射镜力-和炸裂装甲。

古代的机械巨人和古代的机械士兵：这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动。
解放两只平庸鬼上级召唤古代的机械巨人，先攻击精灵剑士（贯穿 1800），古代的机械士兵再直接攻击（1300），3100。
古代的机械士兵先攻击精灵剑士的话没有伤害，古代的机械巨人直接攻击也只有 3000；平庸鬼攻击的话对手发动神圣防护罩。 -/

def puzzle256 (lp : Nat) : State :=
  State.setup { monsters := [ancientGearSoldier.toMonster, kozaky.toMonster, kozaky.toMonster],
                hand := [ancientGearGolem] }
    { lp, monsters := [celticGuardian.toMonster .defense],
      spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

/-- 解放两只平庸鬼召唤古代的机械巨人；巨人贯穿精灵剑士，士兵直接攻击 -/
theorem puzzle256_line :
    (puzzle256 3100).isLethal [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle256_wins : (puzzle256 3100).Wins := by win_search

theorem puzzle256_lp3101 : ¬ (puzzle256 3101).Wins := by no_win_search

/-- 古代的机械巨人、古代的机械士兵攻击的时候，对手两张陷阱卡都不能发动；平庸鬼攻击的时候都能。
不能发动只到下一次宣言攻击为止：士兵攻击之后平庸鬼再攻击的话，对手可以发动神圣防护罩 -/
theorem puzzle256_rules :
    ((puzzle256 8000).run [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (false, false) ∧
    ((puzzle256 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (true, true) ∧
    ((puzzle256 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [ancientGearSoldier.toMonster, kozaky.toMonster] }
      { spellTraps := [mirrorForce.toSet] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass]).map (fun s => (s.step (.activateSet 0 none)).isSome) = some true := by
  decide

/-! ## 残局 257：过迟的兽人和巨角猛犸

手卡是过迟的兽人（攻 2200）、死者苏生和地割，墓地里还有一只过迟的兽人。对手场上是表侧表示的巨角猛犸（攻 2000），
基本分 2200。

过迟的兽人：在通常召唤的回合不能攻击（特殊召唤的不受影响）。巨角猛犸：对方场上的怪兽在召唤·反转召唤·特殊召唤的回合
不能攻击。地割破坏巨角猛犸，死者苏生特殊召唤墓地里的过迟的兽人，直接攻击，2200。通常召唤的过迟的兽人不能攻击；
死者苏生特殊召唤巨角猛犸的话只有 2000。 -/

def puzzle257 (lp : Nat) : State :=
  State.setup { hand := [tardyOrc, monsterReborn, fissure], grave := [tardyOrc] }
    { lp, monsters := [bigTuskedMammoth.toMonster] }

/-- 地割破坏巨角猛犸；死者苏生特殊召唤过迟的兽人，直接攻击 -/
theorem puzzle257_line :
    (puzzle257 2200).isLethal [.activate 2 none, .pass, .pass, .activate 1 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle257_wins : (puzzle257 2200).Wins := by win_search

theorem puzzle257_lp2201 : ¬ (puzzle257 2201).Wins := by no_win_search

/-- 通常召唤的过迟的兽人不能攻击；巨角猛犸在场上的时候，特殊召唤的过迟的兽人、通常召唤的平庸鬼都不能攻击，
之前的回合就在场上的过迟的兽人可以。巨角猛犸只封锁对方的怪兽：自己特殊召唤的巨角猛犸可以攻击 -/
theorem puzzle257_rules :
    ((State.setup { hand := [tardyOrc] } {}).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((puzzle257 8000).run [.activate 1 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 (some 0))).isSome) = some false ∧
    ((State.setup { hand := [kozaky] } { monsters := [bigTuskedMammoth.toMonster] }).run
      [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) =
      some false ∧
    ((State.setup { monsters := [tardyOrc.toMonster] } { monsters := [bigTuskedMammoth.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) = some true ∧
    ((puzzle257 8000).run [.activate 2 none, .pass, .pass, .activate 1 (some (.grave .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some true := by
  decide

/-! ## 残局 258：怨灵的湿地带

自己场上有里侧守备表示的宝石骑士·红榴（攻 1900）和表侧守备表示的岩石巨兵（攻 1300），都是之前的回合就在场上的；
手卡是旋风和精灵剑士（攻 1400）。对手场上表侧表示的怨灵的湿地带（永续魔法），魔法与陷阱区还盖放着神圣防护罩
-反射镜力-，没有怪兽，基本分 1300。

怨灵的湿地带：全场的怪兽在召唤·反转召唤·特殊召唤的回合不能攻击。把岩石巨兵变成攻击表示不算召唤，可以攻击；
反转召唤的宝石骑士·红榴、通常召唤的精灵剑士都不能。旋风破坏神圣防护罩，岩石巨兵直接攻击，1300。
旋风破坏怨灵的湿地带的话，三只都能攻击，但是第一次宣言攻击时对手发动神圣防护罩，攻击表示的怪兽全被破坏。 -/

def puzzle258 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightGarnet.toMonster .faceDown, giantSoldierOfStone.toMonster .defense],
                hand := [mysticalSpaceTyphoon, celticGuardian] }
    { lp, spellTraps := [vengefulBogSpirit.toFaceUp, mirrorForce.toSet] }

/-- 旋风破坏神圣防护罩；岩石巨兵变成攻击表示，直接攻击 -/
theorem puzzle258_line :
    (puzzle258 1300).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .changePosition 1,
      .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle258_wins : (puzzle258 1300).Wins := by win_search

theorem puzzle258_lp1301 : ¬ (puzzle258 1301).Wins := by no_win_search

/-- 怨灵的湿地带在场上的时候，反转召唤的宝石骑士·红榴和通常召唤的精灵剑士不能攻击，变成攻击表示的岩石巨兵可以；
怨灵的湿地带被破坏之后三只都可以 -/
theorem puzzle258_rules :
    ((puzzle258 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome,
        (s.step (.attack 2 none)).isSome)) =
      some (false, true, false) ∧
    ((puzzle258 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome,
        (s.step (.attack 2 none)).isSome)) =
      some (true, true, true) := by
  decide +kernel

/-! ## 残局 259：因菲尔诺和恶魔铲土虫

手卡是因菲尔诺（攻 1100）和恶魔铲土虫（攻 2800），墓地里有新空间侠·火焰甲虫（炎属性、昆虫族）、昆虫人（昆虫族）
和火焰操纵者（炎属性）。对手场上是表侧守备表示的平庸鬼（守 400），基本分 4300。

两只都不能通常召唤：因菲尔诺从自己墓地把 1 只炎属性怪兽除外特殊召唤，恶魔铲土虫除外 2 只昆虫族怪兽。
新空间侠·火焰甲虫两样都是，给因菲尔诺用的话昆虫族只剩 1 只，恶魔铲土虫出不来。因菲尔诺除外火焰操纵者、
恶魔铲土虫除外另外两只；因菲尔诺战斗破坏平庸鬼，给与 1500 伤害，恶魔铲土虫直接攻击，2800。 -/

def puzzle259 (lp : Nat) : State :=
  State.setup { hand := [inferno, doomDozer], grave := [neoSpacianFlareScarab, basicInsect, flameManipulator] }
    { lp, monsters := [kozaky.toMonster .defense] }

/-- 因菲尔诺除外火焰操纵者、恶魔铲土虫除外另外两只特殊召唤；因菲尔诺战斗破坏平庸鬼（1500），恶魔铲土虫直接攻击 -/
theorem puzzle259_line :
    (puzzle259 4300).isLethal [.proc 0 false [2], .pass, .pass, .proc 0 false [0, 1], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle259_wins : (puzzle259 4300).Wins := by win_search

theorem puzzle259_lp4301 : ¬ (puzzle259 4301).Wins := by no_win_search

/-- 因菲尔诺不能通常召唤、盖放，要除外炎属性怪兽（昆虫人不行）；除外的卡从墓地到除外区。因菲尔诺除外
新空间侠·火焰甲虫的话，恶魔铲土虫没有 2 只昆虫族可以除外。死者苏生不能特殊召唤恶魔铲土虫（正规召唤过的也不行），
因菲尔诺要正规召唤过才行 -/
theorem puzzle259_rules :
    [((puzzle259 8000).run [.summon 0 []]).isSome, ((puzzle259 8000).run [.set 0 []]).isSome,
      ((puzzle259 8000).run [.proc 0 false [1]]).isSome, ((puzzle259 8000).run [.proc 0 false [0]]).isSome] =
      [false, false, false, true] ∧
    ((puzzle259 8000).run [.proc 0 false [2], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.banished.map Card.name)) =
      some (["新空间侠·火焰甲虫", "昆虫人"], ["火焰操纵者"]) ∧
    ((puzzle259 8000).run [.proc 0 false [0], .pass, .pass]).map
      (fun s => (s.step (.proc 0 false [0, 1])).isSome) = some false ∧
    [((State.setup { hand := [monsterReborn], grave := [{ doomDozer with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [inferno] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [{ inferno with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome] = [false, false, true] := by
  decide

/-! ## 残局 260：混沌巫师

手卡是混沌巫师（攻 2300）和死者苏生，墓地里有圣精灵（光属性）、黑魔术师（暗属性）和青眼白龙（光属性）。
对手场上是青眼白龙（攻 3000），基本分 3000。

混沌巫师从自己墓地把光属性和暗属性怪兽各 1 只除外特殊召唤；1 回合 1 次，可以把场上 1 只表侧表示怪兽除外，
这个效果发动的回合它不能攻击。除外圣精灵和黑魔术师特殊召唤混沌巫师，用效果除外对手的青眼白龙，
死者苏生特殊召唤自己墓地的青眼白龙，直接攻击，3000。除外青眼白龙作为代价的话死者苏生只剩圣精灵（800）；
先用死者苏生特殊召唤青眼白龙同归于尽的话，混沌巫师直接攻击只有 2300。 -/

def puzzle260 (lp : Nat) : State :=
  State.setup { hand := [chaosSorcerer, monsterReborn],
                grave := [mysticalElf, darkMagician, blueEyesWhiteDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 除外圣精灵和黑魔术师特殊召唤混沌巫师，用效果除外对手的青眼白龙；死者苏生特殊召唤自己墓地的青眼白龙，直接攻击 -/
theorem puzzle260_line :
    (puzzle260 3000).isLethal [.proc 0 false [0, 1], .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass,
      .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle260_wins : (puzzle260 3000).Wins := by win_search

theorem puzzle260_lp3001 : ¬ (puzzle260 3001).Wins := by no_win_search

/-- 混沌巫师要光属性和暗属性各 1 只（圣精灵和青眼白龙不行），不能通常召唤；发动效果的回合不能攻击，
攻击过的回合不能发动效果；死者苏生只能特殊召唤正规召唤过的混沌巫师 -/
theorem puzzle260_rules :
    [((puzzle260 8000).run [.proc 0 false [0, 2]]).isSome, ((puzzle260 8000).run [.proc 0 false [1, 2]]).isSome,
      ((puzzle260 8000).run [.summon 0 [0]]).isSome] = [false, true, false] ∧
    ((puzzle260 8000).run [.proc 0 false [0, 1], .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { hand := [chaosSorcerer], grave := [mysticalElf, darkMagician] }
      { monsters := [kozaky.toMonster] }).run [.proc 0 false [0, 1], .pass, .pass]).map
      (fun s => (s.step (.ignite 0 [] (some (.monster .mine 0)))).isSome) = some true ∧
    ((State.setup { hand := [chaosSorcerer], grave := [mysticalElf, darkMagician] }
      { monsters := [kozaky.toMonster] }).run [.proc 0 false [0, 1], .pass, .pass, .toBattle, .pass, .pass,
        .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2]).map
      (fun s => (s.step (.ignite 0 [] (some (.monster .mine 0)))).isSome) = some false ∧
    [((State.setup { hand := [monsterReborn], grave := [chaosSorcerer] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [{ chaosSorcerer with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome] = [false, true] := by
  decide

/-! ## 残局 261：辉白龙 暴源翼龙和暗黑龙 坍缩星蛇

手卡是辉白龙 暴源翼龙（光属性，攻 1700）、魔法攻击士（攻 600）和恶魔召唤（6 星，攻 2500），墓地里有黑魔术师
（暗属性）和强欲之壶，卡组里只有暗黑龙 坍缩星蛇（暗属性，攻 1800）。对手场上什么也没有，基本分 4900。

辉白龙 暴源翼龙除外自己墓地 1 只暗属性怪兽、暗黑龙 坍缩星蛇除外 1 只光属性怪兽特殊召唤，都是 1 回合 1 次，
不能通常召唤，也不能用别的方法特殊召唤；从场上送去墓地的话可以从卡组把另一只加入手卡。魔法攻击士除外 1 张魔法卡
特殊召唤（也可以通常召唤）。除外黑魔术师特殊召唤辉白龙，除外强欲之壶特殊召唤魔法攻击士，解放辉白龙上级召唤
恶魔召唤，辉白龙的效果把坍缩星蛇加入手卡，再除外墓地的辉白龙特殊召唤坍缩星蛇，三只直接攻击，2500 + 600 + 1800。
解放魔法攻击士的话只有 4200。 -/

def puzzle261 (lp : Nat) : State :=
  State.setup { hand := [whiteDragonWyverburster, spellStriker, summonedSkull], grave := [darkMagician, potOfGreed],
                deck := [blackDragonCollapserpent] }
    { lp }

/-- 辉白龙、魔法攻击士特殊召唤，解放辉白龙上级召唤恶魔召唤，辉白龙的效果检索坍缩星蛇，除外辉白龙特殊召唤
坍缩星蛇，三只直接攻击 -/
theorem puzzle261_line :
    (puzzle261 4900).isLethal [.proc 0 false [0], .pass, .pass, .proc 0 false [0], .pass, .pass, .summon 0 [0],
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .proc 0 false [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle261_wins : (puzzle261 4900).Wins := by win_search

theorem puzzle261_lp4901 : ¬ (puzzle261 4901).Wins := by no_win_search

/-- 辉白龙不能通常召唤，要除外暗属性怪兽（强欲之壶不行），魔法攻击士要除外魔法卡（黑魔术师不行），可以通常召唤；
辉白龙的召唤规则 1 回合只能用 1 次；正规召唤过的辉白龙也不能用死者苏生特殊召唤 -/
theorem puzzle261_rules :
    [((puzzle261 8000).run [.summon 0 []]).isSome, ((puzzle261 8000).run [.proc 0 false [1]]).isSome,
      ((puzzle261 8000).run [.proc 1 false [0]]).isSome, ((puzzle261 8000).run [.summon 1 []]).isSome] =
      [false, false, false, true] ∧
    ((State.setup { hand := [whiteDragonWyverburster, whiteDragonWyverburster], grave := [darkMagician, darkMagician] }
      {}).run [.proc 0 false [0], .pass, .pass]).map (fun s => (s.step (.proc 0 false [0])).isSome) = some false ∧
    ((State.setup { hand := [monsterReborn], grave := [{ whiteDragonWyverburster with proper := true }] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false := by
  decide

/-! ## 残局 262：流星之弓-烨焰和光学迷彩铠甲

自己场上有恶魔召唤（攻 2500），手卡是流星之弓-烨焰、光学迷彩铠甲和平庸鬼（1 星，攻 400）。对手场上有青眼白龙
（攻 3000），基本分 1900。

流星之弓-烨焰：装备怪兽攻击力下降 1000，可以直接攻击。光学迷彩铠甲只能装备 1 星怪兽，装备怪兽可以直接攻击。
召唤平庸鬼，光学迷彩铠甲装备给平庸鬼，流星之弓装备给恶魔召唤，两只都直接攻击，1500 + 400。光学迷彩铠甲不能装备给
恶魔召唤；流星之弓装备给青眼白龙的话，青眼白龙只剩 2000，恶魔召唤打过去只有 500，加平庸鬼 400 也不够。 -/

def puzzle262 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster], hand := [shootingStarBowCeal, optiCamouflageArmor, kozaky] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 召唤平庸鬼，光学迷彩铠甲装备给平庸鬼，流星之弓-烨焰装备给恶魔召唤，两只直接攻击 -/
theorem puzzle262_line :
    (puzzle262 1900).isLethal [.summon 2 [], .pass, .pass, .activate 1 (some (.monster .mine 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle262_wins : (puzzle262 1900).Wins := by win_search

theorem puzzle262_lp1901 : ¬ (puzzle262 1901).Wins := by no_win_search

/-- 光学迷彩铠甲只能装备 1 星怪兽（恶魔召唤不行），流星之弓-烨焰也可以装备给对手的怪兽；没有装备的恶魔召唤不能
直接攻击；对手的流星之弓-烨焰装备在自己的恶魔召唤上的话，攻击力照样下降，可是不能直接攻击（装备怪兽的控制者和装备卡的
控制者一样才可以直接攻击） -/
theorem puzzle262_rules :
    [((puzzle262 8000).run [.activate 1 (some (.monster .mine 0))]).isSome,
      ((puzzle262 8000).run [.activate 0 (some (.monster .opp 0))]).isSome] = [false, true] ∧
    ((puzzle262 8000).run [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [summonedSkull.toMonster] }
      { monsters := [kozaky.toMonster], spellTraps := [{ faceUp shootingStarBowCeal with attached := some 0 }] }).run
      [.toBattle, .pass, .pass]).map (fun s => ((s.step (.attack 0 none)).isSome, s.me.monsters.map (s.atkOf .mine))) =
      some (false, [1500]) := by
  decide

/-! ## 残局 263：麻药和雾状躯体

自己场上有青眼白龙（攻 3000）和精灵剑士（攻 1400），手卡只有旋风。对手场上有圣精灵（攻 800），基本分 2800；对手
的魔法与陷阱区有两张表侧的装备魔法：麻药装备在青眼白龙上（不是机械族的装备怪兽不能攻击），雾状躯体装备在圣精灵上
（装备怪兽不会被战斗破坏）。

旋风破坏麻药，青眼白龙攻击圣精灵，圣精灵不会被破坏，伤害 2200；精灵剑士再攻击圣精灵，伤害 600，一共 2800。旋风
破坏雾状躯体的话，青眼白龙还是不能攻击，精灵剑士战斗破坏圣精灵（600）之后对手场上没有怪兽，可是精灵剑士已经攻击过了，
只有 600。 -/

def puzzle263 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, { celticGuardian.toMonster with id := 1 }],
                hand := [mysticalSpaceTyphoon] }
    { lp, monsters := [{ mysticalElf.toMonster with id := 2 }],
      spellTraps := [{ faceUp paralyzingPotion with attached := some 0 }, { faceUp mistBody with attached := some 2 }] }

/-- 旋风破坏麻药，青眼白龙和精灵剑士先后攻击不会被战斗破坏的圣精灵 -/
theorem puzzle263_line :
    (puzzle263 2800).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle263_wins : (puzzle263 2800).Wins := by win_search

theorem puzzle263_lp2801 : ¬ (puzzle263 2801).Wins := by no_win_search

/-- 麻药只让装备怪兽不能攻击（精灵剑士照样可以攻击），不能装备给机械族怪兽（杂技猴不行，平庸鬼可以）；装备雾状躯体的
圣精灵不会被战斗破坏，战斗伤害照样计算 -/
theorem puzzle263_rules :
    ((puzzle263 8000).run [.toBattle, .pass, .pass]).map
      (fun s => [(s.step (.attack 0 (some 0))).isSome, (s.step (.attack 1 (some 0))).isSome]) = some [false, true] ∧
    [((State.setup { monsters := [acrobatMonkey.toMonster, { kozaky.toMonster with id := 1 }],
                     hand := [paralyzingPotion] } {}).run [.activate 0 (some (.monster .mine 0))]).isSome,
      ((State.setup { monsters := [acrobatMonkey.toMonster, { kozaky.toMonster with id := 1 }],
                      hand := [paralyzingPotion] } {}).run [.activate 0 (some (.monster .mine 1))]).isSome] =
      [false, true] ∧
    ((puzzle263 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.opp.lp, s.opp.monsters.length)) =
      some (5800, 1) := by
  decide +kernel

/-! ## 残局 264：团结之力和魔导师之力

自己场上有精灵剑士（攻 1400）、里侧守备表示的圣精灵（攻 800）和盖放的神圣防护罩 -反射镜力-，手卡是团结之力和
魔导师之力。对手场上有青眼白龙（攻 3000），基本分 2300。

团结之力：装备怪兽的攻击力·守备力上升自己场上表侧表示怪兽数量 × 800。魔导师之力：上升自己场上魔法·陷阱卡数量 × 500
（里侧的卡和这张卡自己也算）。反转召唤圣精灵，两张都装备给精灵剑士：1400 + 2 × 800 + 3 × 500 = 4500，战斗破坏青眼
白龙（1500），圣精灵直接攻击（800），一共 2300。不反转召唤圣精灵的话，团结之力只算 1 只，精灵剑士 3700，
只有 700。 -/

def puzzle264 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster, mysticalElf.toMonster .faceDown],
                spellTraps := [mirrorForce.toSet], hand := [unitedWeStand, magePower] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 反转召唤圣精灵，团结之力和魔导师之力都装备给精灵剑士，精灵剑士战斗破坏青眼白龙，圣精灵直接攻击 -/
theorem puzzle264_line :
    (puzzle264 2300).isLethal [.changePosition 1, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle264_wins : (puzzle264 2300).Wins := by win_search

theorem puzzle264_lp2301 : ¬ (puzzle264 2301).Wins := by no_win_search

/-- 团结之力只算表侧表示的怪兽（里侧的圣精灵不算，反转召唤之后才算）；魔导师之力连盖放的卡和自己也算；装备魔法不能
装备给里侧表示的怪兽；电子紧身衣只能装备给鹰身女郎（精灵剑士不行） -/
theorem puzzle264_rules :
    [((puzzle264 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle264 8000).run [.activate 1 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle264 8000).run [.changePosition 1, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine))] = [some [2200, 800], some [2400, 800], some [3000, 800]] ∧
    ((puzzle264 8000).run [.activate 0 (some (.monster .mine 1))]).isSome = false ∧
    [((State.setup { monsters := [harpieLady.toMonster, { celticGuardian.toMonster with id := 1 }],
                     hand := [cyberShield] } {}).run [.activate 0 (some (.monster .mine 0))]).isSome,
      ((State.setup { monsters := [harpieLady.toMonster, { celticGuardian.toMonster with id := 1 }],
                      hand := [cyberShield] } {}).run [.activate 0 (some (.monster .mine 1))]).isSome] =
      [true, false] := by
  decide

/-! ## 残局 265：奇异三叶草

自己场上有青眼白龙（攻 3000）和精灵剑士（攻 1400），手卡是奇异三叶草和豌豆战士（4 星植物族）。对手场上没有怪兽，
基本分 6000。

奇异三叶草：选择自己场上 1 只表侧表示的怪兽，从手卡把 1 只 4 星植物族怪兽送去墓地发动，选择的怪兽这回合可以攻击
2 次，自己场上别的怪兽不能攻击宣言（ygopro 在选择对象时登记这个限制）。把豌豆战士送去墓地，青眼白龙直接攻击两次，
一共 6000。不发动的话青眼白龙和精灵剑士各攻击一次，再通常召唤豌豆战士也只有 3000 + 1400 + 1400 = 5800。 -/

def puzzle265 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster],
                hand := [wonderClover, beanSoldier] }
    { lp }

/-- 奇异三叶草送去豌豆战士，青眼白龙直接攻击两次 -/
theorem puzzle265_line :
    (puzzle265 6000).isLethal [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle265_wins : (puzzle265 6000).Wins := by win_search

theorem puzzle265_lp6001 : ¬ (puzzle265 6001).Wins := by no_win_search

/-- 奇异三叶草之后只有选择的怪兽能攻击（精灵剑士不能攻击宣言），选择的怪兽攻击两次之后不能再攻击；手卡没有 4 星
植物族不能发动，不能选择已经可以攻击 2 次的怪兽（隼骑士），先攻第一回合不能进入战斗阶段也不能发动 -/
theorem puzzle265_rules :
    ((puzzle265 8000).run [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => [(s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome]) = some [true, false] ∧
    ((puzzle265 8000).run [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    [((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [wonderClover, kozaky] } {}).run
        [.activate 0 (some (.monster .mine 0)) [0]]).isSome,
      ((State.setup { monsters := [hayabusaKnight.toMonster, celticGuardian.toMonster],
                      hand := [wonderClover, beanSoldier] } {}).run [.activate 0 (some (.monster .mine 0)) [0]]).isSome,
      ((State.setup { monsters := [hayabusaKnight.toMonster, celticGuardian.toMonster],
                      hand := [wonderClover, beanSoldier] } {}).run [.activate 0 (some (.monster .mine 1)) [0]]).isSome,
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [wonderClover, beanSoldier] } {}
        true).run [.activate 0 (some (.monster .mine 0)) [0]]).isSome] = [false, false, true, false] := by
  decide

/-! ## 残局 266：人鱼骑士和闪光之双剑-雷震

自己场上有人鱼骑士（攻 1500，水族；「海」在场上表侧表示存在时可以攻击 2 次），手卡是海、闪光之双剑-雷震和平庸鬼。
对手场上有双生精灵（攻 1900），基本分 2000。

发动海，人鱼骑士 1700，可以攻击 2 次。闪光之双剑-雷震（从手卡把 1 张卡送去墓地才能装备，装备怪兽攻击力下降 500，
可以攻击 2 次）送去平庸鬼，装备给对手的双生精灵：1400。人鱼骑士战斗破坏双生精灵（300），再直接攻击（1700），一共
2000。雷震装备给人鱼骑士的话只有 1200，打不过双生精灵；不发动海的话人鱼骑士只能攻击 1 次。 -/

def puzzle266 (lp : Nat) : State :=
  State.setup { monsters := [mermaidKnight.toMonster], hand := [umi, twinSwordsOfFlashingLightTryce, kozaky] }
    { lp, monsters := [geminiElf.toMonster] }

/-- 发动海，雷震装备给双生精灵，人鱼骑士战斗破坏双生精灵再直接攻击 -/
theorem puzzle266_line :
    (puzzle266 2000).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle266_wins : (puzzle266 2000).Wins := by win_search

theorem puzzle266_lp2001 : ¬ (puzzle266 2001).Wins := by no_win_search

/-- 没有海的话人鱼骑士只能攻击 1 次，自己或对手的海都可以；海和雷震不叠加（还是 2 次）；雷震装备给哪一边的怪兽
都让它攻击力下降 500；手卡没有别的卡付不了代价 -/
theorem puzzle266_rules :
    [((State.setup { monsters := [mermaidKnight.toMonster] } {}).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster], spellTraps := [faceUp umi] } {}).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster] } { spellTraps := [faceUp umi] }).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster],
                      spellTraps := [faceUp umi, { faceUp twinSwordsOfFlashingLightTryce with attached := some 0 }] }
          {}).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
            .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome)] =
      [some false, some true, some true, some false] ∧
    ((puzzle266 8000).run [.activate 1 (some (.monster .mine 0)) [1], .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1000] ∧
    ((puzzle266 8000).run [.activate 1 (some (.monster .opp 0)) [1], .pass, .pass]).map
      (fun s => s.opp.monsters.map (s.atkOf .opp)) = some [1400] ∧
    ((State.setup { monsters := [mermaidKnight.toMonster], hand := [twinSwordsOfFlashingLightTryce] } {}).run
      [.activate 0 (some (.monster .mine 0))]).isSome = false := by
  decide

/-! ## 残局 267：灰翼龙和暗冥破坏神

自己场上有灰翼龙（攻 1300；主要阶段 1 丢弃 1 张手卡，这回合可以攻击 2 次）和暗冥破坏神（攻 2300，可以攻击 2 次，
贯穿伤害），手卡是闪光之双剑-雷震和豌豆战士（攻 1400）。对手场上有守备表示的鸟嘴蛇（守 900）和平庸鬼（守 400），
基本分 7300。

通常召唤豌豆战士，灰翼龙丢弃雷震。暗冥破坏神攻击鸟嘴蛇（贯穿 1400）、再攻击平庸鬼（贯穿 1900），灰翼龙直接攻击两次
（2600），豌豆战士直接攻击（1400），一共 7300。雷震装备给灰翼龙的话（送去豌豆战士）灰翼龙只有 800，也不能再发动
自己的效果（已经可以攻击 2 次）；装备给暗冥破坏神也不叠加。 -/

def puzzle267 (lp : Nat) : State :=
  State.setup { monsters := [grayWing.toMonster, darknessDestroyer.toMonster],
                hand := [twinSwordsOfFlashingLightTryce, beanSoldier] }
    { lp, monsters := [beakedSnake.toMonster .defense, kozaky.toMonster .defense] }

/-- 召唤豌豆战士，灰翼龙丢弃雷震；暗冥破坏神贯穿两次，灰翼龙直接攻击两次，豌豆战士直接攻击 -/
theorem puzzle267_line :
    (puzzle267 7300).isLethal [.summon 1 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle267_wins : (puzzle267 7300).Wins := by win_search

theorem puzzle267_lp7301 : ¬ (puzzle267 7301).Wins := by no_win_search

/-- 灰翼龙的效果一回合只能发动一次；手卡没有卡、先攻第一回合（不能进入战斗阶段）、已经装备雷震（已经可以攻击
2 次）都不能发动；发动之后灰翼龙攻击过一次还可以再攻击 -/
theorem puzzle267_rules :
    ((puzzle267 8000).run [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.step (.ignite 0 [0] none)).isSome) = some false ∧
    [((State.setup { monsters := [grayWing.toMonster] } {}).run [.ignite 0 [] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster], hand := [beanSoldier] } {} true).run
        [.ignite 0 [0] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster],
                      spellTraps := [{ faceUp twinSwordsOfFlashingLightTryce with attached := some 0 }],
                      hand := [beanSoldier] } {}).run [.ignite 0 [0] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster], hand := [beanSoldier] } {}).run
        [.ignite 0 [0] none]).isSome] = [false, false, false, true] ∧
    ((puzzle267 8000).run [.ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass]).map (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 1 (some 0))).isSome)) =
      some (true, true) := by
  decide

/-! ## 残局 268：闪光防护罩 -光明之力-

自己场上有攻击表示的青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400）。对手场上没有怪兽，盖放着
闪光防护罩 -光明之力-（对方怪兽的攻击宣言时，对方场上的攻击表示怪兽是 3 只以上的场合才能发动：对方场上的攻击表示
怪兽全部破坏），基本分 5500。

三只一起攻击的话第一次攻击宣言时就全部被破坏。把精灵剑士变成守备表示，攻击表示的只剩 2 只，对手不能发动，
青眼白龙和黑魔术师直接攻击，3000 + 2500 = 5500。 -/

def puzzle268 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [radiantMirrorForce.toSet] }

theorem puzzle268_line :
    (puzzle268 5500).isLethal [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle268_wins : (puzzle268 5500).Wins := by win_search

theorem puzzle268_lp5501 : ¬ (puzzle268 5501).Wins := by no_win_search

/-- 攻击表示的怪兽有 3 只的话可以发动，全部破坏；精灵剑士变成守备表示之后只有 2 只，不能发动 -/
theorem puzzle268_rules :
    ((puzzle268 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) = some (0, ["青眼白龙", "黑魔术师", "精灵剑士"]) ∧
    ((puzzle268 8000).run [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by
  decide

/-! ## 残局 269：业炎防护罩 -火焰之力-

自己基本分 2000，场上有攻击表示的青眼白龙（攻 3000）和黑魔术师（攻 2500），手卡是精灵剑士（攻 1400）。对手场上没有
怪兽，盖放着业炎防护罩 -火焰之力-（对方怪兽的攻击宣言时才能发动：对方场上的攻击表示怪兽全部破坏，自己受到破坏的
怪兽的原本攻击力合计一半的伤害，然后自己基本分还剩的话对方也受到同样的伤害），基本分 3450。

发动的一方先受到伤害。召唤精灵剑士，三只一起攻击：对手发动的话自己先受到 (3000 + 2500 + 1400) / 2 = 3450 伤害输掉；
不发动的话青眼白龙和黑魔术师的直接攻击就够了。不召唤的话合计一半只有 2750，对手发动之后还剩 700，自己受到 2750
伤害输掉；把怪兽变成守备表示、减少攻击表示怪兽的话对手也会发动。 -/

def puzzle269 (lp : Nat) : State :=
  State.setup { lp := 2000, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                hand := [celticGuardian] }
    { lp, spellTraps := [blazingMirrorForce.toSet] }

theorem puzzle269_line :
    (puzzle269 3450).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle269_wins : (puzzle269 3450).Wins := by win_search

theorem puzzle269_lp3451 : ¬ (puzzle269 3451).Wins := by no_win_search

/-- 对手基本分 3450 的话发动之后对手先输，自己不受伤害；3451 的话对手还剩 1，自己受到 3450 伤害输掉。
守备表示的怪兽不破坏，也不算进伤害 -/
theorem puzzle269_rules :
    [((puzzle269 3450).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.length)),
      ((puzzle269 3451).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.length))] =
      [some (2000, 0, 0), some (0, 1, 0)] ∧
    ((puzzle269 8000).run [.changePosition 1, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name))) =
      some (500, 6500, ["黑魔术师"]) := by
  decide

/-! ## 残局 270：分断之壁

自己场上有攻击表示的青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是青眼白龙。对手场上没有
怪兽，盖放着分断之壁（对方怪兽的攻击宣言时才能发动：对方场上的攻击表示怪兽的攻击力下降对方场上的怪兽数量 × 800），
基本分 2800。

三只怪兽的话每只下降 2400，只剩 600 + 100 + 0 = 700；把精灵剑士变成守备表示也还是数 3 只。解放黑魔术师和精灵剑士
上级召唤青眼白龙，只剩 2 只，每只下降 1600，1400 + 1400 = 2800。 -/

def puzzle270 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster],
                hand := [blueEyesWhiteDragon] }
    { lp, spellTraps := [wallOfDisruption.toSet] }

theorem puzzle270_line :
    (puzzle270 2800).isLethal [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle270_wins : (puzzle270 2800).Wins := by win_search

theorem puzzle270_lp2801 : ¬ (puzzle270 2801).Wins := by no_win_search

/-- 结算时数怪兽（守备表示的也数），只有攻击表示的怪兽攻击力下降 -/
theorem puzzle270_rules :
    [((puzzle270 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle270 8000).run [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
        .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle270 8000).run [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine))] =
      [some [600, 100, 0], some [600, 100, 1400], some [1400, 1400]] := by
  decide

/-! ## 残局 271：波塞冬之浪

自己基本分 1600，场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），手卡是雷击。对手场上有守备表示的 3万年的白龟和
岩石龟（都是水族），盖放着波塞冬之浪（对方怪兽的攻击宣言时，以那只攻击怪兽为对象才能发动：那次攻击无效，
然后给与对方自己场上表侧表示的鱼族·海龙族·水族怪兽数量 × 800 伤害），基本分 2500。

直接攻击的话攻击无效，自己受到 1600 伤害输掉。先发动雷击破坏两只水族怪兽，对手的波塞冬之浪只能无效一次攻击，
不给与伤害；对手无效青眼白龙的攻击，黑魔术师直接攻击 2500。 -/

def puzzle271 (lp : Nat) : State :=
  State.setup { lp := 1600, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster], hand := [raigeki] }
    { lp, monsters := [c30000YearWhiteTurtle.toMonster .defense, boulderTortoise.toMonster .defense],
      spellTraps := [poseidonWave.toSet] }

theorem puzzle271_line :
    (puzzle271 2500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle271_wins : (puzzle271 2500).Wins := by win_search

theorem puzzle271_lp2501 : ¬ (puzzle271 2501).Wins := by no_win_search

/-- 结算时数对手场上表侧表示的水族：2 只的话自己受到 1600 伤害输掉，雷击之后 0 只的话不受伤害；
里侧表示的不算 -/
theorem puzzle271_rules :
    [((puzzle271 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (·.me.lp),
      ((puzzle271 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [c30000YearWhiteTurtle.toMonster .faceDown, boulderTortoise.toMonster .defense],
          spellTraps := [poseidonWave.toSet] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .activateSet 0 none, .pass, .pass]).map (·.me.lp)] = [some 0, some 1600, some 7200] := by
  decide

/-! ## 残局 272：邪神之大灾害

自己场上有黑魔术师（攻 2500），手卡是过早的埋葬（支付 800 基本分，以自己墓地 1 只怪兽为对象，攻击表示特殊召唤并
装备；这张卡被破坏的话那只怪兽破坏）和恶魔召唤（6 星，攻 2500），墓地有青眼白龙。对手场上没有怪兽，盖放着
邪神之大灾害（对方怪兽的攻击宣言时才能发动：场上的魔法·陷阱卡全部破坏），基本分 5000。

用过早的埋葬特殊召唤青眼白龙去攻击的话，攻击宣言时对手发动邪神之大灾害，过早的埋葬被破坏，青眼白龙也被破坏，
只剩黑魔术师的 2500。特殊召唤青眼白龙之后把它解放，上级召唤恶魔召唤（过早的埋葬也送去墓地），场上只有邪神之大灾害
自己，对手不能发动，恶魔召唤和黑魔术师直接攻击，2500 + 2500 = 5000。 -/

def puzzle272 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [prematureBurial, summonedSkull],
                grave := [blueEyesWhiteDragon] }
    { lp, spellTraps := [malevolentCatastrophe.toSet] }

theorem puzzle272_line :
    (puzzle272 5000).isLethal [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .summon 0 [1], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by
  decide

theorem puzzle272_wins : (puzzle272 5000).Wins := by win_search

theorem puzzle272_lp5001 : ¬ (puzzle272 5001).Wins := by no_win_search

/-- 过早的埋葬被破坏，青眼白龙也被破坏；场上只有邪神之大灾害自己的话不能发动（大风暴也一样） -/
theorem puzzle272_rules :
    ((puzzle272 8000).run [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["黑魔术师"], ["过早的埋葬", "青眼白龙"], ["邪神之大灾害"]) ∧
    ((puzzle272 8000).run [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .summon 0 [1], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass]).map (fun s => (s.step (.activateSet 0 none)).isSome) =
      some false ∧
    [((State.setup { spellTraps := [heavyStorm.toSet] } {}).run [.activateSet 0 none]).isSome,
      ((State.setup { spellTraps := [heavyStorm.toSet] } { spellTraps := [mirrorForce.toSet] }).run
        [.activateSet 0 none]).isSome] = [false, true] := by
  decide +kernel

/-! ## 残局 273：英雄标记

自己场上有攻击表示的精灵剑士（攻 1400），盖放着英雄标记（自己场上的怪兽被战斗破坏送去墓地时才能发动：从手卡·卡组
把 1 只 4 星以下的「元素英雄」怪兽特殊召唤），卡组是元素英雄 羽翼侠（攻 1000）和元素英雄 电光侠（攻 1600）。
对手场上有攻击表示的精灵剑士，基本分 1600。

精灵剑士和对手的精灵剑士同归于尽，伤害计算之后（战斗破坏之后的窗口）发动英雄标记，从卡组特殊召唤电光侠，
还没有攻击过，直接攻击 1600。 -/

def puzzle273 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster], spellTraps := [heroSignal.toSet],
                deck := [elementalHEROAvian, elementalHEROSparkman] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle273_line :
    (puzzle273 1600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 0 none, .pass, .pass, .pass, .pass] =
      true := by
  decide

theorem puzzle273_wins : (puzzle273 1600).Wins := by win_search

theorem puzzle273_lp1601 : ¬ (puzzle273 1601).Wins := by no_win_search

/-- 从卡组选电光侠；没有盖放这样的陷阱卡的话不打开窗口。子机猎手回复原本攻击力：元素英雄 炽热侠场上是 1800，
被青眼白龙战斗破坏，自己受到 1200 伤害、回复 1600；被破坏的是对方的怪兽的话不能发动 -/
theorem puzzle273_rules :
    ((puzzle273 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.monsters.map (·.name), s.me.deck.map Card.name, s.me.grave.map Card.name)) =
      some (["元素英雄 电光侠"], ["元素英雄 羽翼侠"], ["精灵剑士", "英雄标记"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster] } { monsters := [celticGuardian.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.window.isNone, s.battle.isNone)) = some (true, true) ∧
    [((State.setup { monsters := [elementalHEROHeat.toMonster], spellTraps := [optionHunter.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
        .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [optionHunter.toSet] }
        { monsters := [celticGuardian.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
        .pass, .pass]).map (fun s => if s.window.isNone then s.me.lp else 0)] = [some 8400, some 8000] := by
  decide

/-! ## 残局 274：黑翼雷电

自己场上有黑羽-黑枪之布拉斯特（攻 1700）和黑魔术师（攻 2500），盖放着黑翼雷电（自己场上的「黑羽」怪兽被战斗破坏
送去墓地时才能发动：对方场上的卡每有 1 张，给与对方 400 伤害）。对手场上有攻击表示的青眼白龙（攻 3000）和精灵剑士
（攻 1400），盖放着雷击，基本分 2300。

先让布拉斯特攻击青眼白龙被破坏，对方场上还有 3 张卡，1200 伤害；然后黑魔术师攻击精灵剑士，1100。
先攻击精灵剑士的话只剩 2 张，800；黑魔术师（不是「黑羽」）被破坏的话不能发动。 -/

def puzzle274 (lp : Nat) : State :=
  State.setup { monsters := [blackwingBoraTheSpear.toMonster, darkMagician.toMonster],
                spellTraps := [blackThunder.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster], spellTraps := [raigeki.toSet] }

theorem puzzle274_line :
    (puzzle274 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle274_wins : (puzzle274 2300).Wins := by win_search

theorem puzzle274_lp2301 : ¬ (puzzle274 2301).Wins := by no_win_search

/-- 结算时数对方场上的卡：先破坏精灵剑士的话只给与 800；黑魔术师被破坏不能发动 -/
theorem puzzle274_rules :
    ((puzzle274 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.lp)) = some (6100, 6700) ∧
    ((puzzle274 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.window.isNone, s.me.monsters.map (·.name))) = some (true, ["黑羽-黑枪之布拉斯特"]) := by
  decide

/-! ## 残局 275：对手的英雄标记

自己场上有黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是雷击。对手场上有攻击表示的元素英雄 羽翼侠（攻 1000），
盖放着英雄标记，卡组是元素英雄 黏土侠（守 2000），基本分 3900。

战斗破坏羽翼侠的话对手发动英雄标记，守备表示特殊召唤黏土侠挡住另一只。雷击破坏的不是战斗破坏，对手不能发动，
两只直接攻击，2500 + 1400 = 3900。 -/

def puzzle275 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], hand := [raigeki] }
    { lp, monsters := [elementalHEROAvian.toMonster], spellTraps := [heroSignal.toSet],
      deck := [elementalHEROClayman] }

theorem puzzle275_line :
    (puzzle275 3900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle275_wins : (puzzle275 3900).Wins := by win_search

theorem puzzle275_lp3901 : ¬ (puzzle275 3901).Wins := by no_win_search

/-- 黑魔术师战斗破坏羽翼侠：回合玩家先（不能发动），然后对手发动英雄标记，守备表示特殊召唤黏土侠 -/
theorem puzzle275_rules :
    ((puzzle275 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => (s.opp.lp, s.opp.monsters.map (fun m => (m.name, m.pos)), s.opp.grave.map Card.name)) =
      some (6500, [("元素英雄 黏土侠", .defense)], ["元素英雄 羽翼侠", "英雄标记"]) := by
  decide

end YuGiOh.Puzzles

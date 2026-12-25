import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 576～600

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 576：V形蛇T301

自己场上有 X-首领加农（光属性机械族，攻 1800）和电子双生龙（光属性机械族，攻 2800，可以攻击两次），墓地有 V形蛇T301（攻 1200，怪兽之间的攻击宣言时可以从手卡、墓地特殊召唤，自己场上其他的
光属性机械族怪兽攻击力上升 1200）；对手场上有银牙狼（攻 1200）和青眼白龙（攻 3000），基本分 8000。

X-首领加农攻击银牙狼时特殊召唤 V形蛇T301，电子双生龙就能破坏青眼白龙，再直接攻击一次：1800 + 1000 + 4000 + 1200 = 8000。 -/

def puzzle576 (lp : Nat) : State :=
  State.setup { monsters := [xHeadCannon.toMonster, cyberTwinDragon.toMonster], grave := [vicViperT301] }
    { lp, monsters := [silverFang.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle576_line :
    (puzzle576 8000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 none, .pass, .pass,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle576_wins : (puzzle576 8000).Wins := by win_search

theorem puzzle576_lp8001 : ¬ (puzzle576 8001).Wins := by no_win_search

/-- V形蛇T301（怪兽和怪兽之间的攻击宣言时，可以从手卡、墓地特殊召唤，1 回合 1 次，离场时除外；自己场上其他的光属性机械族怪兽攻击力上升 1200）：直接攻击时不诱发；墓地有两张也只能特殊召唤一张；
对手手卡里的在自己攻击时也诱发，对手的 X-首领加农变成 3000，重新选择攻击对象时还选它的话，和青眼白龙同归于尽。场上有两只的话互相上升。被黑洞破坏的话除外。
结果是（双方的怪兽和是不是守备表示，[自己的攻击力，对手的攻击力，[对手的基本分，自己除外的张数]]） -/
theorem puzzle576_rules :
    let s := fun (y x g z h : List Card) => State.setup
      { monsters := y.map (·.toMonster), hand := x, grave := g }
      { monsters := z.map (·.toMonster), spellTraps := [mysticalSpaceTyphoon.toSet], hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense),
        [t.atksOf .mine, t.atksOf .opp, [t.opp.lp, t.me.banished.length]]);
    let snake := vicViperT301;
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i j];
    let a := s [xHeadCannon, geminiElf] [snake] [] [hyo, blueEyesWhiteDragon] [];
    let b := s [xHeadCannon, blueEyesWhiteDragon] [] [snake, snake] [geminiElf, hyo] [];
    let c := s [blueEyesWhiteDragon] [] [] [xHeadCannon] [snake];
    [see a (go 0 (some 0) ++ .trigger 0 none :: end2), see a (go 1 (some 0) ++ .trigger 0 (some (.alt 0)) :: end2),
      see b (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2),
      see b (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2 ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [xHeadCannon] [snake] [snake] [] []) (go 0 none ++ [.trigger 0 none]),
      see c (go 0 (some 0) ++ .trigger 0 none :: end2 ++ [.attack 0 (some 0)] ++ end2 ++ end2),
      see (s [snake, geminiElf] [] [snake] [hyo] []) (go 1 (some 0) ++ .trigger 0 none :: end2),
      see (s [xHeadCannon, geminiElf] [darkHole] [snake] [axeRaider, hyo] [])
        (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2 ++ [.toMain2, .activate 0 none] ++ end2)] =
    [some ([[("X-首领加农", false), ("双生精灵", false), ("V形蛇T301", false)], [("冰", false), ("青眼白龙", false)]], [[3000,
      1900, 1200], [800, 3000], [8000, 0]]), some ([[("X-首领加农", false), ("双生精灵", false), ("V形蛇T301", true)],
      [("冰", false), ("青眼白龙", false)]], [[3000, 1900, 1200], [800, 3000], [8000, 0]]), some ([[("X-首领加农",
      false), ("青眼白龙", false), ("V形蛇T301", false)], [("冰", false)]], [[3000, 3000, 1200], [800], [6900, 0]]),
      none, none, some ([[], [("V形蛇T301", false)]], [[], [1200], [8000, 0]]), some ([[("V形蛇T301", false),
      ("双生精灵", false), ("V形蛇T301", false)], [("冰", false)]], [[2400, 1900, 2400], [800], [8000, 0]]), some ([[],
      []], [[], [], [6700, 1]])] := by decide +kernel

/-! ## 残局 577：疾行机人 出局画片（对方的）

自己场上有巨斧袭击者（攻 1700）、双生精灵（攻 1900）和盖放的活死人的呼声，墓地有恶魔召唤（攻 2500）；对手场上没有怪兽，手卡有疾行机人 出局画片（攻 100，对方直接攻击宣言时可以特殊召唤，
对方场上攻击表示的怪兽全部变成守备表示），基本分 2400。

活死人的呼声要留到出局画片用掉之后再发动：恶魔召唤攻击出局画片，2500 - 100 = 2400。 -/

def puzzle577 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, geminiElf.toMonster], grave := [summonedSkull],
                spellTraps := [callOfTheHaunted.toSet] }
    { lp, hand := [speedroidMenko] }

theorem puzzle577_line :
    (puzzle577 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle577_wins : (puzzle577 2400).Wins := by win_search

theorem puzzle577_lp2401 : ¬ (puzzle577 2401).Wins := by no_win_search

/-- 对手手卡里看攻击宣言的五张：疾行机人 出局画片、废品防御者、黑羽-热风之基布利只看直接攻击，校验和龙（特殊召唤之后回复 1200）和美西螈绅士什么攻击都看。出局画片把自己攻击表示的怪兽全部变成守备表示，
它只能攻击表示特殊召唤；别的可以选守备表示。同一个连锁上只能发动一张。结果是（双方的怪兽和是不是守备表示，对手的基本分） -/
theorem puzzle577_rules :
    let s := fun (y : List Monster) (h : List Card) => State.setup
      { monsters := [geminiElf.toMonster, axeRaider.toMonster] }
      { monsters := y, hand := h, spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.opp.lp);
    let end2 := [Action.pass, .pass];
    let go := fun j => [Action.toBattle, .pass, .pass, .attack 0 j];
    let menko := speedroidMenko;
    let elf := [mysticalElf.toMonster];
    [see (s [] [menko]) (go none ++ .trigger 0 none :: end2),
      see (s [] [menko]) (go none ++ [.trigger 0 (some (.alt 0))]),
      see (s [] [junkDefender]) (go none ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [blackwingGhibliTheSearingWind]) (go none ++ .trigger 0 none :: end2),
      see (s [] [checksumDragon]) (go none ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [gentlemander]) (go none ++ .trigger 0 none :: end2),
      see (s [] [menko, checksumDragon]) (go none ++ .pass :: .trigger 0 none :: end2),
      see (s [] [menko, checksumDragon]) (go none ++ [.trigger 0 none, .trigger 0 none]),
      see (s elf [menko]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [junkDefender]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [blackwingGhibliTheSearingWind]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [checksumDragon]) (go (some 0) ++ .trigger 0 none :: end2),
      see (s elf [gentlemander]) (go (some 0) ++ .trigger 0 (some (.alt 0)) :: end2)] =
    [some ([[("双生精灵", true), ("巨斧袭击者", true)], [("疾行机人 出局画片", false)]], 8000), none, some ([[("双生精灵", false),
      ("巨斧袭击者", false)], [("废品防御者", true)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("黑羽-热风之基布利",
      false)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("校验和龙", true)]], 9200), some ([[("双生精灵",
      false), ("巨斧袭击者", false)], [("美西螈绅士", false)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)],
      [("校验和龙", false)]], 9200), none, none, none, none, some ([[("双生精灵", false), ("巨斧袭击者", false)], [("圣精灵",
      false), ("校验和龙", false)]], 9200), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("圣精灵", false), ("美西螈绅士",
      true)]], 8000)] := by decide +kernel

/-- 这几张卡在场上的效果：黑羽-热风之基布利交换原本的攻守（1 回合 1 次），废品防御者守备力上升 300（1 回合 1 次，对方回合也能用），校验和龙攻击表示时不会被战斗破坏，
美西螈绅士表侧表示在场上时，对方不能选别的怪兽（里侧表示的也不能）作为攻击对象。结果是（双方的怪兽，[自己的攻击力，自己的守备力，双方的基本分]） -/
theorem puzzle577_field_rules :
    let s := fun (x y : List Monster) => State.setup
      { monsters := x } { monsters := y, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map (·.name),
        [t.atksOf .mine, t.me.monsters.map (t.defOf .mine ·), [t.me.lp, t.opp.lp]]);
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let elf := geminiElf.toMonster;
    [see (s [blackwingGhibliTheSearingWind.toMonster] []) (.ignite 0 [] none :: end2),
      see (s [blackwingGhibliTheSearingWind.toMonster] []) (.ignite 0 [] none :: end2 ++ [.ignite 0 [] none]),
      see (s [junkDefender.toMonster .defense] []) (.quick 0 none :: end2),
      see (s [junkDefender.toMonster .defense] []) (.quick 0 none :: end2 ++ [.quick 0 none]),
      see (s [elf] [checksumDragon.toMonster]) (go 0 0),
      see (s [blueEyesWhiteDragon.toMonster] [checksumDragon.toMonster .defense]) (go 0 0),
      see (s [elf] [gentlemander.toMonster, hyo.toMonster .faceDown]) (go 0 1),
      see (s [elf] [gentlemander.toMonster, hyo.toMonster .faceDown]) (go 0 0),
      see (s [elf] [gentlemander.toMonster .faceDown, hyo.toMonster .faceDown]) (go 0 1)] =
    [some ([["黑羽-热风之基布利"], []], [[1600], [0], [8000, 8000]]), none, some ([["废品防御者"], []], [[500], [2100],
      [8000, 8000]]), none, some ([["双生精灵"], ["校验和龙"]], [[1900], [900], [8000, 6500]]), some ([["青眼白龙"], []],
      [[3000], [2500], [8000, 8000]]), none, some ([["双生精灵"], ["冰"]], [[1900], [900], [8000, 7300]]),
      some ([["双生精灵"], ["美西螈绅士"]], [[1900], [900], [8000, 8000]])] := by decide +kernel

/-! ## 残局 578：同调磁铁头

自己场上有调整战士（3 星调整，战士族）和埴轮（2 星），手卡有同调磁铁头（3 星调整，自己同调召唤成功时可以从手卡特殊召唤），额外卡组有魔力人造人（5 星，攻 2400）和巨人斗士（8 星，攻 2800，
双方墓地每有 1 只战士族怪兽上升 100）；对手场上有黑魔术师（攻 2500），基本分 400。

先同调召唤魔力人造人，特殊召唤同调磁铁头，两只再同调召唤巨人斗士：2900 - 2500 = 400。 -/

def puzzle578 (lp : Nat) : State :=
  State.setup { monsters := [tuneWarrior.toMonster, haniwa.toMonster], hand := [synchroMagnet],
                extra := [magicalAndroid, colossalFighter] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle578_line :
    (puzzle578 400).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle578_wins : (puzzle578 400).Wins := by win_search

theorem puzzle578_lp401 : ¬ (puzzle578 401).Wins := by no_win_search

/-- 同调磁铁头（自己同调召唤成功时，可以从手卡特殊召唤；不能通常召唤）：特殊召唤之后可以当调整，超量召唤时不诱发。疯帽黑客（对方特殊召唤怪兽的场合，可以从手卡特殊召唤）和电子恐龙（对方从手卡把怪兽特殊召唤时，
可以从手卡特殊召唤）在对手手卡里：同调召唤时疯帽黑客诱发；死者苏生从墓地特殊召唤时电子恐龙不诱发，科技属 突击兵按召唤规则从手卡特殊召唤时诱发；通常召唤时都不诱发。
结果是双方的怪兽和是不是守备表示 -/
theorem puzzle578_rules :
    let s := fun (y : List Monster) (x h : List Card) => State.setup
      { monsters := y, hand := x, grave := [summonedSkull],
        extra := [gaiaKnightTheForceOfEarth, magicalAndroid, gemKnightPearl] }
      { monsters := [darkMagician.toMonster], hand := h, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense);
    let end2 := [Action.pass, .pass];
    let two := [tuneWarrior.toMonster, solitude.toMonster];
    let up := fun i => Action.extraSummon i [0, 1] false;
    [see (s two [synchroMagnet] []) (up 0 :: .trigger 0 (some (.alt 0)) :: end2),
      see (s (two ++ [haniwa.toMonster]) [synchroMagnet] [])
        (up 0 :: .trigger 0 none :: end2 ++ .extraSummon 0 [0, 2] false :: end2),
      see (s [geminiElf.toMonster, axeRaider.toMonster] [synchroMagnet] []) [up 2, .trigger 0 none],
      see (s two [synchroMagnet] []) [.summon 0 []],
      see (s two [synchroMagnet] [madHacker]) (up 0 :: .trigger 0 none :: .trigger 0 (some (.alt 0)) :: end2),
      see (s two [geminiElf] [madHacker]) [.summon 0 [], .trigger 0 none],
      see (s two [monsterReborn] [madHacker, cyberDinosaur])
        (.activate 0 (some (.grave .mine 0)) :: end2 ++ .trigger 0 none :: end2),
      see (s two [monsterReborn] [cyberDinosaur]) (.activate 0 (some (.grave .mine 0)) :: end2 ++ [.trigger 0 none]),
      see (s [] [tGStriker] [cyberDinosaur]) (.proc 0 false [] :: .trigger 0 none :: end2),
      see (s two [geminiElf] [cyberDinosaur]) [.summon 0 [], .trigger 0 none]] =
    [some [[("大地之骑士 盖亚骑士", false), ("同调磁铁头", true)], [("黑魔术师", false)]], some [[("大地之骑士 盖亚骑士", false), ("魔力人造人",
      false)], [("黑魔术师", false)]], none, none, some [[("大地之骑士 盖亚骑士", false), ("同调磁铁头", false)], [("黑魔术师",
      false), ("疯帽黑客", true)]], none, some [[("调整战士", false), ("孤寂", false), ("恶魔召唤", false)], [("黑魔术师", false),
      ("疯帽黑客", false)]], none, some [[("科技属 突击兵", false)], [("黑魔术师", false), ("电子恐龙", false)]], none] := by
      decide +kernel

/-! ## 残局 579：暗绿芽、除草兽

自己场上有除草兽（攻 100，解放 1 只植物族怪兽，破坏对方 1 张表侧表示的卡），手卡有曼陀罗天使号手（植物族调整，攻 1900），墓地有暗绿芽（植物族，自己场上通常召唤植物族调整成功时可以特殊召唤）；
对手场上有黑魔术师（攻 2500），基本分 2000。

召唤曼陀罗天使号手，特殊召唤暗绿芽，把它解放来破坏黑魔术师：100 + 1900 = 2000。 -/

def puzzle579 (lp : Nat) : State :=
  State.setup { monsters := [snyffus.toMonster], hand := [angelTrumpeter],
                grave := [darkVerger] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle579_line :
    (puzzle579 2000).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .ignite 0 [2] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle579_wins : (puzzle579 2000).Wins := by win_search

theorem puzzle579_lp2001 : ¬ (puzzle579 2001).Wins := by no_win_search

/-- 墓地里的三张：暗绿芽（自己场上通常召唤植物族调整成功时，攻击表示特殊召唤）、再开的大朵蔷薇（自己场上 5 星以上的植物族怪兽被破坏的场合）和除草兽（场上的植物族怪兽被破坏的场合，离场时除外）：
暗绿芽不能选守备表示，召唤豌豆战士（不是调整）、调整战士（不是植物族）时不诱发；再开的大朵蔷薇不看 4 星的豌豆战士，也不看对手场上的曼陀林草龙；为上级召唤解放时都不诱发；
对手的豌豆战士被破坏时除草兽诱发，之后为上级召唤解放的话除外。结果是（双方的怪兽和是不是守备表示，自己除外的卡） -/
theorem puzzle579_rules :
    let s := fun (y : List Monster) (x g : List Card) (z : List Monster) => State.setup
      { monsters := y, hand := x, grave := g }
      { monsters := z, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.me.banished.map (·.name));
    let end2 := [Action.pass, .pass];
    let hole := Action.activate 0 none :: end2;
    let a := s [] [angelTrumpeter, beanSoldier, tuneWarrior] [darkVerger] [];
    let grass := mandragon.toMonster;
    [see a (.summon 0 [] :: .trigger 0 none :: end2), see a [.summon 0 [], .trigger 0 (some (.alt 0))],
      see a [.summon 1 [], .trigger 0 none], see a [.summon 2 [], .trigger 0 none],
      see (s [grass] [darkHole] [revivalRose] []) (hole ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [grass, geminiElf.toMonster] [darkHole] [revivalRose] [hyo.toMonster])
        ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ end2 ++ end2 ++ [.toMain2] ++ hole ++
          .trigger 0 none :: end2),
      see (s [beanSoldier.toMonster] [darkHole] [revivalRose] []) (hole ++ [.trigger 0 none]),
      see (s [] [darkHole] [revivalRose] [grass]) (hole ++ [.trigger 0 none]),
      see (s [grass] [blueEyesWhiteDragon] [revivalRose, snyffus] []) [.summon 0 [0], .trigger 0 none],
      see (s [] [darkHole] [snyffus] [beanSoldier.toMonster]) (hole ++ .trigger 0 none :: end2),
      see (s [grass] [darkHole, summonedSkull] [snyffus] [])
        (hole ++ .trigger 0 none :: end2 ++ .summon 0 [0] :: end2)] =
    [some ([[("曼陀罗天使号手", false), ("暗绿芽", false)], []], []), none, none, none, some ([[("再开的大朵蔷薇", true)], []],
      []), some ([[("再开的大朵蔷薇", false)], []], []), none, none, none, some ([[("除草兽", false)], []], []),
      some ([[("恶魔召唤", false)], []], ["除草兽"])] := by decide +kernel

/-- 除草兽在场上的效果（解放 1 只植物族怪兽，破坏对方 1 张表侧表示的卡，1 回合 1 次）：不能解放双生精灵，不能选里侧表示的怪兽。自然甜菜菊（对方通常召唤、盖放怪兽时，可以从手卡特殊召唤）在对手手卡里时，
召唤、盖放都诱发，特殊召唤、反转召唤不诱发，自己手卡里的不看自己的召唤。结果是双方的怪兽和是不是守备表示 -/
theorem puzzle579_field_rules :
    let s := fun (y : List Monster) (x h : List Card) => State.setup
      { monsters := y, hand := x } { monsters := [darkMagician.toMonster, hyo.toMonster .faceDown], hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense);
    let end2 := [Action.pass, .pass];
    let a := s [snyffus.toMonster, beanSoldier.toMonster, copyPlant.toMonster, geminiElf.toMonster] [] [];
    let beet := naturiaCosmobeet;
    [see a (.ignite 0 [1] (some (.monster .opp 0)) :: end2), see a [.ignite 0 [3] (some (.monster .opp 0))],
      see a [.ignite 0 [1] (some (.monster .opp 1))],
      see a (.ignite 0 [1] (some (.monster .opp 0)) :: end2 ++ [.ignite 0 [1] (some (.monster .opp 0))]),
      see (s [] [axeRaider] [beet]) (.summon 0 [] :: .trigger 0 none :: end2),
      see (s [] [axeRaider] [beet]) (.set 0 [] :: .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [tGStriker] [beet]) [.proc 0 false [], .trigger 0 none],
      see (s [axeRaider.toMonster .faceDown] [] [beet]) [.changePosition 0, .trigger 0 none],
      see (s [] [axeRaider, beet] []) [.summon 0 [], .trigger 0 none]] =
    [some [[("除草兽", false), ("复制植物", false), ("双生精灵", false)], [("冰", false)]], none, none, none,
      some [[("巨斧袭击者", false)], [("黑魔术师", false), ("冰", false), ("自然甜菜菊", false)]], some [[("巨斧袭击者", false)],
      [("黑魔术师", false), ("冰", false), ("自然甜菜菊", true)]], none, none, none] := by decide +kernel

/-! ## 残局 580：燃烧拳击手 脱险拳手（对方的）

自己场上有双生精灵（攻 1900）和冰（攻 800），手卡有加农炮兵（攻 1400，解放 1 只怪兽给与对方 500 伤害）；对手场上没有怪兽，手卡有燃烧拳击手 脱险拳手（受到战斗伤害时可以特殊召唤，
回复受到的伤害的数值），基本分 2900。

战斗伤害都会被回复，只有最后一次攻击算数。先召唤加农炮兵，解放冰和它自己，双生精灵再攻击：500 + 500 + 1900 = 2900。 -/

def puzzle580 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, hyo.toMonster], hand := [cannonSoldier] }
    { lp, hand := [battlinBoxerVeil] }

theorem puzzle580_line :
    (puzzle580 2900).isLethal [.summon 0 [], .pass, .pass, .ignite 2 [1] none, .pass, .pass, .ignite 1 [1] none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle580_wins : (puzzle580 2900).Wins := by win_search

theorem puzzle580_lp2901 : ¬ (puzzle580 2901).Wins := by no_win_search

/-- 燃烧拳击手 脱险拳手（自己受到战斗伤害时，可以从手卡特殊召唤，回复受到的伤害的数值）：直接攻击、攻击表示的怪兽被攻击都算；第一次放弃了，第二次还可以发动，只回复那一次的 800；
昼夜的大火灾的效果伤害、攻击守备表示的怪兽时不诱发。自己攻击时受到的战斗伤害也算，这时诱发的是自己手卡里的。结果是（双方的怪兽和是不是守备表示，双方的基本分） -/
theorem puzzle580_rules :
    let s := fun (y : List Monster) (x h : List Card) (z : List Monster) => State.setup
      { lp := 5000, monsters := y, hand := x } { lp := 5000, monsters := z, hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), [t.me.lp, t.opp.lp]);
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i j, .pass, .pass, .pass, .pass];
    let veil := battlinBoxerVeil;
    let a := s [geminiElf.toMonster, hyo.toMonster] [ookazi] [veil] [];
    [see a (go 0 none ++ .trigger 0 none :: end2), see a (go 0 none ++ .trigger 0 (some (.alt 0)) :: end2),
      see a (go 0 none ++ .pass :: end2 ++ .attack 1 none :: end2 ++ end2 ++ .trigger 0 none :: end2),
      see a [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [geminiElf.toMonster] [] [veil] [hyo.toMonster]) (go 0 (some 0) ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [geminiElf.toMonster] [] [veil] [hyo.toMonster .defense]) (go 0 (some 0) ++ [.trigger 0 none]),
      see (s [hyo.toMonster] [veil] [veil] [geminiElf.toMonster]) (go 0 (some 0) ++ .trigger 0 none :: end2),
      see (s [hyo.toMonster] [veil] [veil] [geminiElf.toMonster]) (go 0 (some 0) ++ [.pass, .trigger 0 none])] =
    [some ([[("双生精灵", false), ("冰", false)], [("燃烧拳击手 脱险拳手", false)]], [5000, 5000]), some ([[("双生精灵", false),
      ("冰", false)], [("燃烧拳击手 脱险拳手", true)]], [5000, 5000]), some ([[("双生精灵", false), ("冰", false)],
      [("燃烧拳击手 脱险拳手", false)]], [5000, 3100]), none, some ([[("双生精灵", false)], [("燃烧拳击手 脱险拳手", true)]], [5000,
      5000]), none, some ([[("燃烧拳击手 脱险拳手", false)], [("双生精灵", false)]], [5000, 5000]), none] := by decide +kernel

/-- X-剑士 巴勒姆罗（自己场上的「剑士」怪兽被战斗破坏送去墓地时，付 500 基本分可以从墓地特殊召唤）：受到 100 战斗伤害之后还剩 500 以上（不到 500 的话不能发动）；
被黑洞破坏、不是「剑士」的怪兽被战斗破坏时不诱发。结果是（自己的基本分，自己的怪兽和是不是守备表示） -/
theorem puzzle580_saber_rules :
    let s := fun (y : List Monster) (x : List Card) (lp : Nat) => State.setup
      { lp, monsters := y, hand := x, grave := [xSaberPalomuro] }
      { monsters := [axeRaider.toMonster, geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.me.monsters.map fun m => (m.name, m.pos == .defense));
    let end2 := [Action.pass, .pass];
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass];
    let y := [xSaberAnuPiranha.toMonster];
    [see (s y [] 8000) (go ++ .trigger 0 none :: end2), see (s y [] 8000) (go ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s y [] 700) (go ++ .trigger 0 none :: end2), see (s y [] 599) (go ++ [.trigger 0 none]),
      see (s y [darkHole] 8000) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [axeRaider.toMonster] [] 8000) (go ++ [.trigger 0 none])] =
    [some (7400, [("X-剑士 巴勒姆罗", false)]), some (7400, [("X-剑士 巴勒姆罗", true)]), some (100, [("X-剑士 巴勒姆罗",
      false)]), none, none, none] := by decide +kernel

/-- 抢救代理驱动员（自己场上的电子界族连接怪兽被对方的效果破坏的场合，可以从手卡、墓地特殊召唤）：对手用雷破破坏 LAN喙嘴龙的话诱发，破坏骑狮机兽（不是连接怪兽）、自己用黑洞破坏、被战斗破坏的话不诱发。
它在场上可以丢弃 1 张魔法卡，从墓地把电子界族怪兽特殊召唤（不能直接攻击，攻击怪兽可以）。结果是（自己的怪兽和是不是守备表示，手卡的张数） -/
theorem puzzle580_link_rules :
    let link : Monster := { lANphorhynchus.toMonster with zone := .emz false };
    let s := fun (y : List Monster) (x g : List Card) (z : List SetCard) => State.setup
      { monsters := y, hand := x, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := z, hand := [axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.me.hand.length);
    let end2 := [Action.pass, .pass];
    let boss := salvagentDriver;
    let shot := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    [see (s [link] [boss] [] [raigekiBreak.toSet]) (shot ++ .trigger 0 none :: end2),
      see (s [link] [] [boss] [raigekiBreak.toSet]) (shot ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [leotron.toMonster] [boss] [] [raigekiBreak.toSet]) (shot ++ [.trigger 0 none]),
      see (s [link] [darkHole, boss] [] []) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [link] [boss] [] [])
        ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ end2 ++ end2 ++ [.trigger 0 none]),
      see (s [boss.toMonster] [darkHole] [leotron] []) (.ignite 0 [0] (some (.grave .mine 0)) :: end2),
      see (s [boss.toMonster] [darkHole] [leotron] [])
        (.ignite 0 [0] (some (.grave .mine 0)) :: end2 ++ [.toBattle, .pass, .pass, .attack 1 (some 0)]),
      see (s [boss.toMonster] [axeRaider] [leotron] []) [.ignite 0 [0] (some (.grave .mine 0))]] =
    [some ([("抢救代理驱动员", false)], 0), some ([("抢救代理驱动员", true)], 0), none, none, none, some ([("抢救代理驱动员", false),
      ("骑狮机兽", false)], 0), some ([("抢救代理驱动员", false), ("骑狮机兽", false)], 0), none] := by decide +kernel

/-! ## 残局 581：重新选择攻击对象（活死人的呼声）

自己场上有青眼白龙（攻 3000）和双生精灵（攻 1900）；对手场上没有怪兽，盖放着活死人的呼声，墓地有黑魔术师（攻 2500），基本分 2400。

青眼白龙先直接攻击。对手这时用活死人的呼声把黑魔术师特殊召唤的话，攻击的怪兽可以重新选择攻击对象：青眼白龙攻击黑魔术师，双生精灵再直接攻击，500 + 1900 = 2400。
双生精灵先攻击的话，黑魔术师出来之后只能停止攻击，基本分就不够了。 -/

def puzzle581 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster] }
    { lp, grave := [darkMagician], spellTraps := [callOfTheHaunted.toSet] }

theorem puzzle581_line :
    (puzzle581 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.grave .opp 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle581_wins : (puzzle581 2400).Wins := by win_search

theorem puzzle581_lp2401 : ¬ (puzzle581 2401).Wins := by no_win_search

/-- 重新选择攻击对象：攻击宣言时对方场上的怪兽变多、变少了的话，攻击的怪兽可以再选一次攻击对象，或者停止攻击。对手有怪兽了就不能再直接攻击，对手没有怪兽了就可以直接攻击；
别的怪兽不能代替它攻击；选原来的怪兽也可以；停止攻击的话这次攻击也算用掉了。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle581_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet] }
      { monsters := o, grave := [darkMagician, trent], spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let call := fun i => [Action.pass, .activateSet 0 (some (.grave .opp i)), .pass, .pass];
    let a := s [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    let b := s [silverFang.toMonster] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    [see a (go ++ .attack 0 none :: call 0 ++ .attack 0 (some 0) :: end4),
      see a (go ++ .attack 0 none :: call 0 ++ [.attack 0 none]),
      see a (go ++ .attack 0 none :: call 0 ++ [.attack 1 (some 0)]),
      see a (go ++ .attack 0 none :: call 0 ++ [.pass]),
      see a (go ++ .attack 0 none :: call 0 ++ [.pass, .attack 0 (some 0)]),
      see a (go ++ .attack 0 none :: call 1 ++ .pass :: .attack 1 (some 0) :: end4),
      see b (go ++ .attack 1 (some 0) :: call 0 ++ .attack 1 (some 0) :: end4),
      see b (go ++ .attack 1 (some 0) :: call 0 ++ .attack 1 (some 1) :: end4),
      see b (go ++ [.attack 0 (some 0), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass] ++
        .attack 0 none :: end4),
      see b (go ++
        [.attack 0 (some 0), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass, .attack 0 (some 0)])] =
    [some ([8000, 7500], [["青眼白龙", "双生精灵"], []]), none, none, some ([8000, 8000], [["青眼白龙", "双生精灵"], ["黑魔术师"]]),
      none, some ([8000, 7600], [["青眼白龙", "双生精灵"], []]), some ([8000, 7300], [["青眼白龙", "双生精灵"], ["黑魔术师"]]),
      some ([7400, 8000], [["青眼白龙"], ["银牙狼", "黑魔术师"]]), some ([8000, 5000], [["青眼白龙", "双生精灵"], []]), none] := by
      decide +kernel

/-- 重新选择攻击对象之后，不再是攻击宣言时：神圣防护罩 -反射镜力- 第一次的攻击宣言时可以发动，重新选择之后不能，炸裂装甲也不能；「被选择作为攻击对象时」的棘之壁反过来，直接攻击时不能发动，
重新选择了植物族的特伦特之后可以发动（选了黑魔术师的话不能）。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle581_window_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet] }
      { monsters := o, grave := [darkMagician, trent], spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let call := fun i => [Action.pass, .activateSet 0 (some (.grave .opp i)), .pass, .pass];
    let a := fun (x : Card) => s [] [callOfTheHaunted.toSet, x.toSet, mysticalSpaceTyphoon.toSet];
    let r := fun i => go ++ .attack 0 none :: call i ++ [.attack 0 (some 0), .pass];
    [see (a mirrorForce) (go ++ [.attack 0 none, .pass, .activateSet 1 none, .pass, .pass]),
      see (a mirrorForce) (r 0 ++ [.activateSet 0 none]),
      see (a wallOfThorns) (r 1 ++ [.activateSet 0 none, .pass, .pass]),
      see (a wallOfThorns) (r 0 ++ [.activateSet 0 none]),
      see (a wallOfThorns) (go ++ [.attack 0 none, .pass, .activateSet 1 none]),
      see (a sakuretsuArmor) (r 0 ++ [.activateSet 0 none])] =
    [some ([8000, 8000], [[], []]), none, some ([8000, 8000], [[], ["特伦特"]]), none, none, none] := by decide +kernel

/-! ## 残局 582：机巧兵 二三六、机巧大暴走

自己场上有机巧兵 二三六（攻 1400，可以攻击的场合必须攻击，被战斗破坏送去墓地时从卡组把 4 星以下的「机巧」怪兽攻击表示特殊召唤）和加农炮兵（攻 1400，解放 1 只怪兽给与 500 伤害），
卡组有机巧无双 八一八（攻 2100）和机巧忍者 九一九，手卡有机巧大暴走（「机巧」怪兽的攻击力上升 1000，效果无效）；对手场上有黑魔术师（攻 2500），基本分 3000。

二三六攻击黑魔术师，被破坏之后特殊召唤八一八，用机巧大暴走上升到 3100，再攻击：600 + 1400 + 500 + 500 = 3000。 -/

def puzzle582 (lp : Nat) : State :=
  State.setup { monsters := [karakuriSoldierMdl236Nisamu.toMonster, cannonSoldier.toMonster],
                deck := [karakuriMusoMdl818Haipa, karakuriNinjaMdl919Kuick], hand := [runawayKarakuri] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle582_line :
    (puzzle582 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.monster .mine 1)),
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle582_wins : (puzzle582 3000).Wins := by win_search

theorem puzzle582_lp3001 : ¬ (puzzle582 3001).Wins := by no_win_search

/-- 「可以攻击的场合必须作出攻击」（机巧兵 二三六）：有能攻击的二三六时不能进入主要阶段 2，别的怪兽先攻击没关系；特殊召唤出来的八一八也必须攻击；守备表示、里侧表示的话不用攻击。
重新选择攻击对象时，双生精灵可以停止攻击，二三六不能，必须再选一只攻击。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle582_rules :
    let s := fun (x : List Monster) (o : List Monster) (d : List SetCard) => State.setup
      { monsters := x, deck := [karakuriMusoMdl818Haipa, geminiElf] }
      { monsters := o, grave := [darkMagician], spellTraps := d };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let a := s [karakuriSoldierMdl236Nisamu.toMonster, geminiElf.toMonster] [darkMagician.toMonster]
      [mysticalSpaceTyphoon.toSet];
    let b := s [karakuriSoldierMdl236Nisamu.toMonster] [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    let call := [Action.pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    let up := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))];
    [see a (go ++ [.toMain2]), see a (go ++ .attack 1 (some 0) :: end4 ++ [.toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.pass, .pass, .pass, .toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ up ++ [.toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ up ++ .attack 1 (some 0) :: end4 ++ [.toMain2]),
      see a (.changePosition 0 :: go ++ [.toMain2]),
      see b (go ++ .attack 0 none :: call ++ [.pass]),
      see b (go ++ .attack 0 none :: call ++ .attack 0 (some 0) :: end4),
      see (s [geminiElf.toMonster] [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet])
        (go ++ .attack 0 none :: call ++ [.pass, .toMain2]),
      see (s [{ karakuriSoldierMdl236Nisamu.toMonster with pos := .faceDown }] [darkMagician.toMonster]
        [mysticalSpaceTyphoon.toSet]) (go ++ [.toMain2])] =
    [none, none, some ([6900, 8000], [[("双生精灵", false)], [("黑魔术师", false)]]), none, some ([6500, 8000],
      [[("双生精灵", false)], [("黑魔术师", false)]]), some ([8000, 8000], [[("机巧兵 二三六", true), ("双生精灵", false)],
      [("黑魔术师", false)]]), none, some ([6900, 8000], [[], [("黑魔术师", false)]]), some ([8000, 8000], [[("双生精灵",
      false)], [("黑魔术师", false)]]), some ([8000, 8000], [[("机巧兵 二三六", false)], [("黑魔术师", false)]])] := by decide +kernel

/-! ## 残局 583：机巧忍者 九一九

自己基本分 1000，场上有机巧忍者 九一九（攻 1700，可以攻击的场合必须攻击，战斗破坏怪兽送去墓地时，从墓地把 4 星以下的「机巧」怪兽守备表示特殊召唤）和加农炮兵（解放 1 只怪兽给与 500 伤害），
墓地有机巧无双 八一八；对手场上有银牙狼（攻 1200）和黑魔术师（攻 2500），基本分 2000。

九一九攻击银牙狼，特殊召唤八一八，主要阶段 2 用加农炮兵解放三只：500 + 500 × 3 = 2000。 -/

def puzzle583 (lp : Nat) : State :=
  State.setup { lp := 1000, monsters := [karakuriNinjaMdl919Kuick.toMonster, cannonSoldier.toMonster],
                grave := [karakuriMusoMdl818Haipa] }
    { lp, monsters := [silverFang.toMonster, darkMagician.toMonster] }

theorem puzzle583_line :
    (puzzle583 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .toMain2, .ignite 1 [0] none, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle583_wins : (puzzle583 2000).Wins := by win_search

theorem puzzle583_lp2001 : ¬ (puzzle583 2001).Wins := by no_win_search

/-- 机巧忍者 九一九：战斗破坏怪兽送去墓地时，必须从墓地把 4 星以下的「机巧」怪兽守备表示特殊召唤（7 星的无零、不是「机巧」的银牙狼不行，不能放弃）；自己被选择作为攻击对象时变更表示形式，
攻击表示变成守备表示，守备表示变成攻击表示，里侧表示的时候不诱发。已经是守备表示的八一八不诱发。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle583_rules :
    let s := fun (x : List Monster) (g : List Card) (o : List Monster) => State.setup
      { monsters := x, grave := g } { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let k := karakuriNinjaMdl919Kuick;
    let a := s [k.toMonster] [karakuriShogunMdl00Burei, silverFang, karakuriMusoMdl818Haipa] [silverFang.toMonster];
    let b := fun (p : Position) => s [darkMagician.toMonster] [] [k.toMonster p];
    let hit := go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass];
    [see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 2)), .pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 0))]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 1))]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.pass]),
      see (b .attack) hit, see (b .defense) hit, see (b .faceDown) (go ++ .attack 0 (some 0) :: end4),
      see (s [silverFang.toMonster] [] [karakuriMusoMdl818Haipa.toMonster .defense])
        (go ++ .attack 0 (some 0) :: end4)] =
    [some ([8000, 7500], [[("机巧忍者 九一九", false), ("机巧无双 八一八", true)], []]), none, none, none, some ([8000, 8000],
      [[("黑魔术师", false)], []]), some ([8000, 7200], [[("黑魔术师", false)], []]), some ([8000, 8000], [[("黑魔术师",
      false)], []]), some ([8000, 8000], [[("银牙狼", false)], []])] := by decide +kernel

/-! ## 残局 584：棘之壁

自己场上有黑魔术师、双生精灵和巨斧袭击者（攻 1700），盖放着活死人的呼声，墓地有电子科技翼龙（攻 2500）；对手场上有特伦特（植物族，攻 1500），
盖放着棘之壁（植物族怪兽被选择作为攻击对象时，对方攻击表示的怪兽全部破坏），基本分 1000。

活死人的呼声要留着：对手发动棘之壁之后，再在战斗阶段把电子科技翼龙特殊召唤，2500 - 1500 = 1000。 -/

def puzzle584 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, axeRaider.toMonster],
                spellTraps := [callOfTheHaunted.toSet], grave := [cyberTechAlligator] }
    { lp, monsters := [trent.toMonster], spellTraps := [wallOfThorns.toSet] }

theorem puzzle584_line :
    (puzzle584 1000).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .pass, .activateSet 0 none, .pass,
      .pass, .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle584_wins : (puzzle584 1000).Wins := by win_search

theorem puzzle584_lp1001 : ¬ (puzzle584 1001).Wins := by no_win_search

/-- 「……被选择作为攻击对象时」的陷阱：棘之壁要表侧表示的植物族怪兽（守备表示也可以），只破坏攻击表示的怪兽；蛙类防护罩要「青蛙」怪兽；D-反击要「命运英雄」怪兽，破坏攻击的怪兽；
神圣之铠 -反射镜甲- 要表侧表示的怪兽，把攻击力变成和攻击的怪兽一样。没有攻击的时候都不能发动。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle584_rules :
    let s := fun (o : List Monster) (c : Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster .defense] }
      { monsters := o, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass];
    let set := fun i => go i ++ [.activateSet 0 none, .pass, .pass];
    let hero := destinyHEROFearMonger;
    [see (s [trent.toMonster, silverFang.toMonster] wallOfThorns) (set 0),
      see (s [trent.toMonster, silverFang.toMonster] wallOfThorns) (set 1),
      see (s [{ trent.toMonster with pos := .faceDown }] wallOfThorns) (set 0),
      see (s [trent.toMonster .defense] wallOfThorns) (set 0),
      see (s [submarineFrog.toMonster] froggyForcefield) (set 0),
      see (s [silverFang.toMonster] froggyForcefield) (set 0),
      see (s [hero.toMonster] dCounter) (go 0 ++ [.activateSet 0 none, .pass, .pass]),
      see (s [silverFang.toMonster] dCounter) (set 0),
      see (s [silverFang.toMonster] mirrorMail) (set 0 ++ [.pass, .pass]),
      see (s [{ silverFang.toMonster with pos := .faceDown }] mirrorMail) (set 0),
      see (s [silverFang.toMonster] mirrorMail) [.toBattle, .activateSet 0 none]] =
    [some ([8000, 8000], [["双生精灵"], ["特伦特", "银牙狼"]]), none, none, some ([8000, 8000], [["双生精灵"], ["特伦特"]]),
      some ([8000, 8000], [["双生精灵"], ["未知青蛙"]]), none, some ([8000, 8000], [["双生精灵"], ["命运英雄 破灭人"]]), none,
      some ([8000, 8000], [["双生精灵"], []]), none, none] := by decide +kernel

/-! ## 残局 585：娱乐伙伴 小艇水黾

自己场上有黑魔术师、双生精灵（攻 1900）和银牙狼（攻 1200）；对手场上有娱乐伙伴 小艇水黾（攻 500 / 守 1600，攻击表示被选择作为攻击对象时，可以变成守备表示，那次攻击无效），基本分 2500。

先用银牙狼攻击。对手让那次攻击无效的话，小艇水黾已经是守备表示，不能再用效果：双生精灵把它破坏，黑魔术师直接攻击，2500。 -/

def puzzle585 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [performapalSkeeterSkimmer.toMonster] }

theorem puzzle585_line :
    (puzzle585 2500).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .trigger 0 none, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle585_wins : (puzzle585 2500).Wins := by win_search

theorem puzzle585_lp2501 : ¬ (puzzle585 2501).Wins := by no_win_search

/-- 攻击表示被选择作为攻击对象时变成守备表示的怪兽：娱乐伙伴 小艇水黾可以选不发动，变了的话攻击无效，那只怪兽的攻击也用掉了，守备表示时不诱发；加把劲骑士可以选不发动，攻击继续；
暗黑剑龙、狂暴恶魔必须发动。恶忍攻击表示被选择时抽 1 张卡，守备表示时不抽。结果是（[双方的基本分，自己怪兽的数目，对手的手卡]，对手的怪兽和是不是守备表示） -/
theorem puzzle585_rules :
    let s := fun (o : Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [o], deck := [geminiElf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.me.monsters.length, t.opp.hand.length],
        t.opp.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack i (some 0), .trigger 0 none, .pass, .pass];
    let no := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let k := performapalSkeeterSkimmer;
    let end2 := [Action.pass, .pass];
    [see (s k.toMonster) (go ++ hit 0 ++ no 1), see (s k.toMonster) (go ++ hit 0 ++ [.attack 0 (some 0)]),
      see (s k.toMonster) (go ++ hit 0 ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s k.toMonster) (go ++ .attack 0 (some 0) :: .pass :: end2 ++ end2),
      see (s (k.toMonster .defense)) (go ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s ganbaraKnight.toMonster) (go ++ hit 0 ++ end2),
      see (s ganbaraKnight.toMonster) (go ++ .attack 0 (some 0) :: .pass :: end2 ++ end2),
      see (s blackStego.toMonster) (go ++ hit 1 ++ end2),
      see (s blackStego.toMonster) (go ++ [.attack 1 (some 0), .pass]),
      see (s (blackStego.toMonster .defense)) (go ++ no 1),
      see (s madArchfiend.toMonster) (go ++ hit 0 ++ end2), see (s vengefulShinobi.toMonster) (go ++ hit 1 ++ end2),
      see (s (vengefulShinobi.toMonster .defense)) (go ++ no 1)] =
    [some ([8000, 8000, 2, 0], []), none, none, some ([8000, 7300, 2, 0], []), none, some ([7400, 8000, 2, 0],
      [("加把劲骑士", true)]), some ([8000, 6800, 2, 0], []), some ([8000, 8000, 2, 0], []), none, some ([8000, 8000,
      2, 0], []), some ([8000, 8000, 2, 0], []), some ([8000, 5900, 2, 1], []), some ([8000, 8000, 2, 0], [])] := by
      decide +kernel

/-! ## 残局 586：自然豆一族

自己基本分 1500，场上有黑魔术师、双生精灵和银牙狼；对手场上有两只自然豆一族（攻 100 / 守 1200，1 回合 1 次不会被战斗破坏，被选择作为攻击对象时给与对方 500 伤害），一只攻击表示，
一只守备表示，基本分 4200。

每攻击一次就受到 500 伤害，只能攻击两次。两次都攻击攻击表示的那只，第一次它不会被破坏：2400 + 1800 = 4200。 -/

def puzzle586 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [naturiaBeans.toMonster, naturiaBeans.toMonster .defense] }

theorem puzzle586_line :
    (puzzle586 4200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 none, .pass, .pass,
      .pass, .pass, .attack 1 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle586_wins : (puzzle586 4200).Wins := by win_search

theorem puzzle586_lp4201 : ¬ (puzzle586 4201).Wins := by no_win_search

/-- 自然豆一族被选择作为攻击对象时给与 500 伤害（必须发动，守备表示也可以，里侧表示时不诱发），1 回合 1 次不会被战斗破坏；重新选择攻击对象时又选了它的话，再诱发一次。
电子幼体被选择作为攻击对象之后，这回合对手不受战斗伤害（之后的直接攻击也是），被战斗破坏时从卡组把另一只特殊召唤。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle586_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, grave := [geminiElf], deck := [cyberLarva, axeRaider],
        spellTraps := [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack i (some 0), .trigger 0 none, .pass, .pass, .pass, .pass];
    let call := [Action.attack 1 (some 0), .trigger 0 none, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    let b := s [naturiaBeans.toMonster];
    let c := s [cyberLarva.toMonster];
    [see b (go ++ hit 1), see b (go ++ hit 1 ++ hit 0), see (s [naturiaBeans.toMonster .defense]) (go ++ hit 1),
      see b (go ++ [.attack 1 (some 0), .pass]),
      see (s [{ naturiaBeans.toMonster with pos := .faceDown }])
        (go ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see b (go ++ call), see b (go ++ call ++ [.attack 1 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass]),
      see b (go ++ call ++ [.attack 1 (some 1), .pass, .pass, .pass, .pass]),
      see c (go ++ hit 1), see c (go ++ hit 1 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see c (go ++ hit 1 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))] ++ hit 0),
      see c (go ++ hit 1 ++ [.pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass])] =
    [some ([7500, 5600], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), some ([7000, 4500], [["银牙狼", "黑魔术师"], []]), some ([7500,
      8000], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), none, some ([8000, 8000], [["银牙狼", "黑魔术师"], ["自然豆一族"]]),
      some ([7500, 8000], [["银牙狼", "黑魔术师"], ["自然豆一族", "双生精灵"]]), some ([7000, 5600], [["银牙狼", "黑魔术师"], ["自然豆一族",
      "双生精灵"]]), some ([7500, 7400], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], []]),
      some ([8000, 8000], [["银牙狼", "黑魔术师"], ["电子幼体"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], []]), some ([8000,
      8000], [["银牙狼", "黑魔术师"], []])] := by decide +kernel

/-! ## 残局 587：发条骑士

自己场上有黑魔术师、双生精灵和银牙狼；对手场上有发条骑士（攻 1800，自己场上的「发条」怪兽被选择作为攻击对象时，可以让那次攻击无效，在场上表侧表示存在期间只能用 1 次）和发条犬（攻 1200），
基本分 1300。

先用双生精灵攻击发条骑士，不让攻击无效的话发条骑士就被破坏；攻击无效的话，这个效果已经用掉。之后黑魔术师攻击发条犬：1300。 -/

def puzzle587 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [windUpKnight.toMonster, windUpDog.toMonster] }

theorem puzzle587_line :
    (puzzle587 1300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .trigger 0 none, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle587_wins : (puzzle587 1300).Wins := by win_search

theorem puzzle587_lp1301 : ¬ (puzzle587 1301).Wins := by no_win_search

/-- 发条骑士：自己、别的「发条」怪兽被选择作为攻击对象时都可以让攻击无效，守备表示也可以；两只发条骑士各有一次；银牙狼、里侧表示的发条犬被攻击时不诱发，自己里侧表示时也不行。
发动之后发条骑士被雷破破坏，攻击还是无效。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle587_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet, mysticalSpaceTyphoon.toSet] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let stop := fun i j => [Action.attack i (some j), .trigger 0 none, .pass, .pass];
    let k := windUpKnight.toMonster;
    let d := windUpDog.toMonster;
    [see (s [k, d]) (go ++ stop 1 1), see (s [k, d]) (go ++ stop 1 0), see (s [k]) (go ++ stop 1 0 ++ [.toMain2]),
      see (s [k, d]) (go ++ stop 0 1 ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, k]) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass] ++ stop 1 0),
      see (s [k, silverFang.toMonster]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, { d with pos := .faceDown }]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [{ k with pos := .defense }, { d with pos := .defense }]) (go ++ stop 1 1),
      see (s [{ k with pos := .faceDown }, d]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, d]) (go ++ [.attack 1 (some 1), .trigger 0 none,
        .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass])] =
    [some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士", "发条犬"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士",
      "发条犬"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士"]]), none, some ([8000, 8000], [["银牙狼", "黑魔术师"],
      ["发条骑士", "发条骑士"]]), none, none, some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士", "发条犬"]]), none,
      some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条犬"]])] := by decide +kernel

/-! ## 残局 588：斗争本能

自己场上有黑魔术师、双生精灵和银牙狼；对手场上没有怪兽，手卡有暗黑之狂犬（兽族 4 星，攻 1900），盖放着斗争本能（对方直接攻击宣言时，自己场上没有怪兽的场合，从手卡把 4 星以下的兽族怪兽
攻击表示特殊召唤），基本分 3700。

黑魔术师先攻击，暗黑之狂犬出来之后重新选择它作为攻击对象：600 + 1900 + 1200 = 3700。 -/

def puzzle588 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, hand := [madDogOfDarkness], spellTraps := [battleInstinct.toSet] }

theorem puzzle588_line :
    (puzzle588 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass, .choose (some (.hand 0 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle588_wins : (puzzle588 3700).Wins := by win_search

theorem puzzle588_lp3701 : ¬ (puzzle588 3701).Wins := by no_win_search

/-- 斗争本能只能特殊召唤 4 星以下的兽族怪兽，只能攻击表示，手卡没有这样的怪兽、自己场上有怪兽、不是直接攻击的话不能发动。黑羽-反闪在直接攻击时、墓地有 5 只以上的「黑羽」怪兽才能发动，
对方场上的怪兽全部破坏。混沌炸裂解放 1 只怪兽（被攻击的那只也可以），破坏攻击的怪兽，再给与 1000 伤害；没有怪兽可以解放的话不能发动。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle588_rules :
    let s := fun (o : List Monster) (c : Card) (h g : List Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster .defense] }
      { monsters := o, hand := h, grave := g, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let direct := go ++ [.attack 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let w := [blackwingGaleTheWhirlwind, blackwingBoraTheSpear, blackwingShuraTheBlueFlame, blackwingJinTheRainShadow];
    let i := battleInstinct;
    let hand := [hyo, madDogOfDarkness, bigKoala];
    [see (s [] i hand []) (direct ++ [.choose (some (.hand 1 false))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 1 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 1 true))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 0 false))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 2 false))]), see (s [] i [hyo] []) direct,
      see (s [silverFang.toMonster] i hand []) (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [] blackwingBacklash [] (blackwingOroshiTheSquall :: w)) direct, see (s [] blackwingBacklash [] w) direct,
      see (s [silverFang.toMonster] blackwingBacklash [] (blackwingOroshiTheSquall :: w))
        (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [silverFang.toMonster] chaosBurst [] [])
        (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none [0], .pass, .pass]),
      see (s [] chaosBurst [] []) (go ++ [.attack 0 none, .pass, .activateSet 0 none])] =
    [some ([8000, 8000], [[("黑魔术师", false), ("双生精灵", true)], [("暗黑之狂犬", false)]]), some ([8000, 7400],
      [[("黑魔术师", false), ("双生精灵", true)], []]), none, none, none, none, none, some ([8000, 8000], [[], []]),
      none, none, some ([7000, 8000], [[("双生精灵", true)], []]), none] := by decide +kernel

/-! ## 残局 589：机巧参谋 二四八

自己场上有黑魔术师，手卡有机巧参谋 二四八（攻 500，召唤成功时把场上 1 只怪兽的表示形式变更）和机巧大暴走（「机巧」怪兽的攻击力上升 1000，效果无效）；
对手场上有守备表示的岩石巨兵（攻 1300 / 守 2000），基本分 2700。

二四八把岩石巨兵变成攻击表示，黑魔术师攻击它，上升到 1500 的二四八直接攻击：1200 + 1500 = 2700。 -/

def puzzle589 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [karakuriStrategistMdl248Nishipachi, runawayKarakuri] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle589_line :
    (puzzle589 2700).isLethal [.summon 0 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle589_wins : (puzzle589 2700).Wins := by win_search

theorem puzzle589_lp2701 : ¬ (puzzle589 2701).Wins := by no_win_search

/-- 机巧参谋 二四八召唤成功时必须把场上 1 只怪兽（它自己也可以）的表示形式变更：攻击表示的变成守备表示，守备表示的变成攻击表示，里侧守备表示的变成表侧攻击表示。不能放弃；盖放时不诱发。
结果是双方的怪兽和表示形式 -/
theorem puzzle589_rules :
    let s := fun (h : List Card) (o : List Monster) => State.setup { hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos);
    let up := fun side i => [Action.summon 0 [], .trigger 0 (some (.monster side i)), .pass, .pass];
    let a := s [karakuriStrategistMdl248Nishipachi]
      [darkMagician.toMonster, { silverFang.toMonster with pos := .faceDown }, giantSoldierOfStone.toMonster .defense];
    [see a (up .opp 0), see a (up .opp 1), see a (up .opp 2), see a (up .mine 0), see a [.summon 0 [], .pass],
      see a [.set 0 [], .trigger 0 (some (.monster .opp 0))]] =
    [some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .defense), ("银牙狼", .faceDown), ("岩石巨兵", .defense)]],
      some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .attack), ("银牙狼", .attack), ("岩石巨兵", .defense)]],
      some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .attack), ("银牙狼", .faceDown), ("岩石巨兵", .attack)]],
      some [[("机巧参谋 二四八", .defense)], [("黑魔术师", .attack), ("银牙狼", .faceDown), ("岩石巨兵", .defense)]], none, none] := by
      decide +kernel

/-- 机巧大暴走只能选「机巧」怪兽，攻击力上升 1000。机巧商人 一七七召唤成功时必须从卡组把 1 张「机巧」卡加入手卡（陷阱卡也可以，银牙狼不行），盖放时不诱发。
结果是（自己的攻击力，自己的手卡） -/
theorem puzzle589_deck_rules :
    let s := fun (x : List Monster) (h : List Card) => State.setup
      { monsters := x, hand := h, deck := [karakuriNinjaMdl919Kuick, silverFang, karakuriCashShed] }
      { monsters := [darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.atksOf .mine, t.me.hand.map (·.name));
    let m := s [] [karakuriMerchantMdl177Inashichi];
    let burst := fun i => [Action.activate 0 (some (.monster .mine i)), .pass, .pass];
    let b := s [karakuriSoldierMdl236Nisamu.toMonster, silverFang.toMonster] [runawayKarakuri];
    let get := fun i => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see b (burst 0), see b (burst 1), see m (get 2), see m (get 0), see m (get 1), see m [.summon 0 [], .pass],
      see m [.set 0 [], .trigger 0 none]] =
    [some ([2400, 1200], []), none, some ([500], ["借机巧整备藏"]), some ([500], ["机巧忍者 九一九"]), none, none, none] := by
      decide +kernel

/-! ## 残局 590：借机巧整备藏

自己场上有黑魔术师和双生精灵（攻 1900），手卡有地割（破坏对方攻击力最低的表侧表示怪兽），盖放着活死人的呼声，墓地有青眼白龙（攻 3000）；对手场上有守备表示的机巧无双 八一八（攻 2100 / 守 1100）和
银牙狼（攻 1200），盖放着借机巧整备藏（自己场上有表侧守备表示的「机巧」怪兽的场合，对方的魔法·陷阱卡的发动无效并破坏），基本分 4300。

八一八还在的时候，活死人的呼声会被无效。双生精灵先攻击八一八，把它破坏，之后再把青眼白龙特殊召唤：1300 + 3000 = 4300。先发动地割也可以，对手无效它的话，借机巧整备藏就用掉了。 -/

def puzzle590 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster], hand := [fissure],
                spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }
    { lp, monsters := [karakuriMusoMdl818Haipa.toMonster .defense, silverFang.toMonster],
      spellTraps := [karakuriCashShed.toSet] }

theorem puzzle590_line :
    (puzzle590 4300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle590_wins : (puzzle590 4300).Wins := by win_search

theorem puzzle590_lp4301 : ¬ (puzzle590 4301).Wins := by no_win_search

/-- 借机巧整备藏要自己场上有表侧守备表示的「机巧」怪兽：攻击表示的、里侧守备表示的九一九都不行，不是「机巧」的也不行。时限机巧爆弹要表侧守备表示的「机巧」怪兽被选择作为攻击对象：
攻击表示的九一九被选择时不能发动；真九六第一次被攻击时变成守备表示，不会被破坏，第二次被攻击时就可以发动。结果是（双方的怪兽和是不是守备表示，自己的墓地） -/
theorem puzzle590_rules :
    let s := fun (h : List Card) (o : List Monster) (c : Card) => State.setup
      { monsters := [darkMagician.toMonster, silverFang.toMonster], hand := h }
      { monsters := o, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.me.grave.map (·.name));
    let k := karakuriNinjaMdl919Kuick;
    let no := [Action.activate 0 none, .activateSet 0 none, .pass, .pass];
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack 0 (some i), .trigger 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let b := karakuriBarrelMdl96Shinkuro.toMonster;
    [see (s [fissure] [k.toMonster .defense] karakuriCashShed) no, see (s [fissure] [k.toMonster] karakuriCashShed) no,
      see (s [fissure] [{ k.toMonster with pos := .faceDown }, silverFang.toMonster] karakuriCashShed) no,
      see (s [fissure] [silverFang.toMonster .defense] karakuriCashShed) no,
      see (s [] [k.toMonster .defense] karakuriKlock) (go ++ hit 0),
      see (s [] [k.toMonster] karakuriKlock) (go ++ hit 0),
      see (s [] [k.toMonster .defense, silverFang.toMonster] karakuriKlock)
        (go ++ [.attack 0 (some 1), .pass, .activateSet 0 none]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass,
        .attack 1 (some 0), .pass, .activateSet 0 none, .pass, .pass]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass,
        .attack 1 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([[("黑魔术师", false), ("银牙狼", false)], [("机巧忍者 九一九", true)]], ["地割"]), none, none, none, some ([[],
      [("机巧忍者 九一九", false)]], ["黑魔术师", "银牙狼"]), none, none, some ([[("黑魔术师", false), ("银牙狼", false)],
      [("机巧桶 真九六", true)]], []), some ([[], [("机巧桶 真九六", true)]], ["黑魔术师", "银牙狼"]), some ([[("黑魔术师", false),
      ("银牙狼", false)], []], [])] := by decide +kernel

end YuGiOh.Puzzles

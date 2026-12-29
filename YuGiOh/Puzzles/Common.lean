import YuGiOh.Zones
import YuGiOh.RealCards
import YuGiOh.SplitSearch

/-!
# 游戏王：几个残局文件都要用的定义
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-- 收录的手坑的效果都是规则允许发动的（`CardKind.effect?`、`Card.altEffect`）：没有哪张卡收录了效果，却因为回合必定结束的证明
（`TurnBound.lean`）管不了它而永远不能发动。怪兽在场上、墓地的效果没有这种限制，会让局面变大的效果用掉
`Player.effectsLeft`。怪兽卡从手卡发动的效果的栏目在 `Card` 和 `MonsterSpec.handUse` 里写的一样，所以回到手卡时恢复原样
（`Card.handUse_back`） -/
theorem monsters_ok : (monsters ++ extraMonsters).all (fun c => match c.kind with
    | .monster m => (m.handTrap.isNone || c.kind.effect?.isSome) && c.handUse == m.handUse
    | _ => false) = true := by decide +kernel

/-- 收录的魔法卡、陷阱卡的效果（每一个可以选的效果，从场上送去墓地时的效果）也一样。前半句、后半句会让局面变大的话，
发动时另外用掉次数（`Card.fee`、`GraveFx.units`、`LeaveFx.units`），摆残局时按卡给够（`Card.uses`） -/
theorem spellTraps_ok : (spells ++ traps).all (fun c =>
    c.kind.effect?.isSome && (c.leaveFx.isNone || c.leaveAbility.isSome) &&
      (List.range c.alt.length).all fun k => (c.altEffect k).isSome) = true := by decide +kernel

/-- 表侧表示放在魔法与陷阱区的卡 -/
def faceUp (c : Card) : SetCard := { c.toSet with faceUp := true }

/-- 特殊召唤的怪兽（`Monster.sp`）：`o` 是从哪里特殊召唤的（不写的话是手卡） -/
def special (m : Monster) (o : Birth := .hand) : Monster := { m with sp := some o }

/-- 甲虫装机 艾可萨锹甲（密码 26211048）的替身：光虫信号从额外卡组特殊召唤它。

导入不了（把对方的怪兽当作装备卡给自己装备），这里只写卡名、数值和素材。 -/
def inzektorExaStag : Card :=
  { name := "甲虫装机 艾可萨锹甲",
    kind := .monster
      { level := 0, atk := 800, dfn := 800, race := .insect, attr := .dark,
        extra := some (.xyz 5 5 2 false { races := [.insect] }) },
    series := ["Inzektor"] }

/-- 龙辉巧-右枢α（密码 97148796）的替身：极超之龙辉巧从卡组选它。

导入不了（解放别的「龙辉巧」怪兽或者仪式怪兽把自己特殊召唤），这里只写卡名、数值，还有「不能通常召唤，
必须用「龙辉巧」卡的效果特殊召唤」。 -/
def drytronAlphaThuban : Card :=
  { name := "龙辉巧-右枢α",
    kind := .monster
      { level := 1, atk := 2000, dfn := 0, race := .machine, attr := .light, nomi := true, noSpecial := true,
        only := some "Drytron" },
    series := ["Drytron"] }

/-- 核成兽的钢核（Iron Core of Koa'ki Meiru）· 通常魔法 · 密码 36623431

没有发动时的效果，只有自己的抽卡阶段的两个（在墓地代替通常抽卡加入手卡；把手卡 1 只「核成」怪兽送去墓地，从墓地加入手卡）。

导入不了（抽卡阶段的效果），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）：核成风神的代价要它，核成海豹的代价也可以用它。 -/
def ironCoreOfKoakiMeiru : Card :=
  { name := "核成兽的钢核", kind := .spell .normal .nothing, series := ["Koa'ki Meiru"],
    ifControl := [{ count := 99 }] }

/-- 恐啡肽狂龙·镰刀龙（密码 92133240）的替身：恐啡肽狂龙领域的融合素材。

导入不了（从卡组把陷阱卡盖放），这里只写卡名和数值。 -/
def dinomorphiaTherizia : Card :=
  { name := "恐啡肽狂龙·镰刀龙",
    kind := .monster { level := 4, atk := 1500, dfn := 0, race := .dinosaur, attr := .dark },
    series := ["Dinomorphia"] }

/-- 恐啡肽狂龙·梁龙（密码 38628859）的替身：恐啡肽狂龙领域的融合素材。

导入不了（自己基本分 2000 以下时追加的伤害），这里只写卡名和数值。 -/
def dinomorphiaDiplos : Card :=
  { name := "恐啡肽狂龙·梁龙",
    kind := .monster { level := 4, atk := 1000, dfn := 0, race := .dinosaur, attr := .dark },
    series := ["Dinomorphia"] }

/-- 恐啡肽狂龙·乔斯坦伯格隐形翼龙（密码 74936480）的替身：恐啡肽狂龙领域融合召唤的怪兽。

导入不了（不用支付基本分的效果），这里只写卡名、数值和融合素材（写成两只替身卡）。 -/
def dinomorphiaStealthbergia : Card :=
  { name := "恐啡肽狂龙·乔斯坦伯格隐形翼龙",
    kind := .monster
      { level := 6, atk := 0, dfn := 2500, race := .dinosaur, attr := .dark,
        extra := some (.fusion [{ name := some "恐啡肽狂龙·镰刀龙" }, { name := some "恐啡肽狂龙·梁龙" }]) },
    series := ["Dinomorphia"] }

/-- 机械天使的仪式（Machine Angel Ritual）· 仪式魔法 · 密码 39996157

仪式召唤「电子化天使」怪兽；自己场上的光属性怪兽被破坏的场合，可以把墓地的这张卡除外代替。

导入不了（代替破坏），这里只写卡名和种类，写成总是不能发动（用例里没有「电子化天使」仪式怪兽）：用到它的规则只把它从卡组加入手卡。 -/
def machineAngelRitual : Card :=
  { name := "机械天使的仪式", kind := .spell .ritual .nothing, series := ["Machine Angel"],
    ifControl := [{ count := 99 }] }

/-- 王家长眠之谷（密码 47355498）的替身：告知不幸的黑猫、告知幸运的白鸮、守墓的暗杀者的效果看它在不在场上。

导入不了（把移动墓地的卡的效果无效），这里只写场上的「守墓」怪兽的攻击力·守备力上升 500，写成总是不能发动
（`ifControl`：要 99 只怪兽）。 -/
def necrovalley : Card :=
  { name := "王家长眠之谷", series := ["Necrovalley"], ifControl := [{ count := 99 }],
    kind := .spell .field .nothing (auras := [.stats { series := some "Gravekeeper's" } 500 0 500 0]) }

end YuGiOh.Puzzles

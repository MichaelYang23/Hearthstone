# 游戏王卡牌数据

为以后把炉石这边的形式化工作移植到游戏王（OCG/TCG）准备的卡牌数据：
名称、效果文本、种类、属性、种族、等级/阶级/连接、攻击力/守备力、灵摆刻度、字段（archetype）、禁限状态。
不含卡图。

| 文件 | 内容 |
|---|---|
| `cards.json` | 全部 14472 张卡（含尚未发售的预发布卡）和 241 个衍生物的数据快照，一张卡一行 |
| `STATS.md` | 统计：卡牌种类、数据完整度、效果文本长度、效果分类、禁限卡表 |
| `COVERAGE.md` | 覆盖率报告：Lean 模型（`YuGiOh/`）收录了哪些卡，其余的卡缺什么机制 |
| `../../scripts/import_yugioh.py` | 下载数据、生成快照和统计、把模型能表示的卡翻译成 Lean（`YuGiOh/RealCards.lean`） |

重新生成（在仓库根目录，需要联网和 `git`）：

```bash
python3 scripts/import_yugioh.py fetch --raw-dir /path/to/raw     # 下载原始文件并生成快照
python3 scripts/import_yugioh.py snapshot --raw-dir /path/to/raw  # 用下载好的原始文件重新生成
python3 scripts/import_yugioh.py generate                         # 生成 YuGiOh/RealCards.lean 和 COVERAGE.md（不需要联网）
```

`generate` 只收录模型能**精确**表示的卡，判断标准是英文效果文本：通常怪兽（灵摆怪兽只收录没有灵摆效果的，记下刻度 `scale := some N`；发动到灵摆区和灵摆召唤建模了，灵摆效果还没有）；
效果文本的每一句都是贯穿、直接攻击、两次攻击的固定写法的效果怪兽，以及按张数上升攻击力的效果怪兽（`atkPer := some { f, n, … }`，`StatPer`）：破坏之剑士的「Gains 500 ATK for each Dragon monster your opponent controls or is in their GY.」记为 `{ f := { races := [.dragon] }, n := 500, oppField := true, oppGrave := true }`（对方场上表侧表示的和对方墓地里满足条件的怪兽每有 1 只，攻击力上升 500）；数的地方还有「you control」（`myField`，元素英雄 炽热侠）、「on the field」（双方场上，机械王）、「in your GY」（`myGrave`，影之食尸鬼）、「banished」（`myBanished`，旗鱼战士），「other」「except this card」不数自己（`other`，完美机械王），「ATK and DEF」守备力也上升（`dfn`，机械王-原型、深海之怒）；场上的怪兽只数表侧表示的，朱罗纪原角龙的「for each monster your opponent controls」在 ygopro 里数的是怪兽的数量（`GetFieldGroupCount`），里侧表示的也算（`faceDown`）；「All LIGHT monsters on the field gain 500 ATK, also all DARK monsters on the field lose 400 ATK.」（超级流星）这样给场上的怪兽加减攻击力的持续效果记为 `boosts := [{ f, atkUp }, { f, atkDown }]`（`Boost`，表侧表示的这张卡给表侧表示的怪兽加减，满足条件的话也给它自己），「monsters you control」是 `side := some .mine`（刺鱼人），「"Genex" monsters」是字段（`series`，次世代涡轮机）；「不会被战斗破坏」记为 `battleProof := some { minAtk, times, pos, noHand }`（`BattleProof`，见 `State.battleGuard`）：「Cannot be destroyed by battle.」是 `{}`，「… with a monster that has 1900 or more ATK.」（翻弄敌人的精灵剑士）是 `minAtk := some 1900`（ygopro 的 `EFFECT_INDESTRUCTABLE_BATTLE` 看战斗的对方怪兽现在的攻击力），「The first time this card would be destroyed by battle each turn, it is not destroyed.」（旋翼机人）和「Once / Twice per turn, this card cannot be destroyed by battle.」（重型战士、盾翼怪鸟）是 `times := some 1 / 2`（ygopro 的 `EFFECT_INDESTRUCTABLE_COUNT`：先看没有次数限制的保护，都不适用时才用掉次数，变成里侧表示时次数重新计算），「this Defense Position card」（隆隆隆石人）是 `pos := some .defense`，「While you have no cards in your hand and this card is in Attack Position, …」（再生僵尸）是 `pos := some .attack, noHand := true`；「"Amazoness" monsters you control cannot be destroyed by battle.」（亚马逊女王，也包括它自己）、「Other Beast, Beast-Warrior, and Winged Beast-Type monsters you control …」（武神器-足）这样保护自己场上的怪兽的持续效果记为 `shields := [{ f, other }]`（`Shield`）；「You take no battle damage from attacks involving this card.」（亚马逊格斗战士、重型战士）是 `noBattleDamage`（ygopro 的 `EFFECT_AVOID_BATTLE_DAMAGE`：这张卡进行的战斗中它的控制者不受战斗伤害）；「… or by card effects」（永火守护者、时钟共鸣者：时钟共鸣者的次数还和效果破坏共用）这样连效果破坏也管的不收录；
以及第一句是召唤规则的特殊召唤、其余每一句都是上面这几种能力的（黑羽-黑枪之布拉斯特还有贯穿；召唤规则记为 `proc := some { cond, cost, pos, once }`，`MonsterSpec.proc`）：
「If only your opponent controls a monster, you can Special Summon this card (from your hand).」（电子龙）是 `.noMonsters true`，
「If you control no monsters, …」（废品前锋）是 `.noMonsters false`，「If your opponent controls no monsters, …」是 `.oppNone`，
「If your opponent controls (at least 2) more monsters than you do, …」是 `.oppMore n`，
「If your opponent controls a monster with 2000 or more ATK, …」是 `.oppAtk 2000`，
「If you control a DARK monster, …」「If you control 2 or more "Heraldic Beast" monsters, …」「If you control a "Gagaga" monster
other than "Gagaga Clerk", …」「If you control an "Ancient Gear", …」（引号后面没有「monster」的是卡名）是 `.control 条件 只数 false`，
前面再加「your opponent controls a monster and」的是 `.control 条件 只数 true`（似耳怪）。ygopro 的脚本数自己、对方场上的怪兽时
里侧表示的也算（`GetFieldGroupCount`），「If you control a … monster」要表侧表示的（`IsFaceup`），模型也一样。
「You can Special Summon this card (from your hand) by discarding 1 card.」（诡术师）是代价 `.discard`，「… by Tributing 1 WATER
monster.」（触腕鲨）是代价 `.tribute 条件`（自己场上的怪兽，里侧表示的也行）。「in (face-up) Attack/Defense Position」是
`pos := some .attack / .defense`（ygopro 的 `EFFECT_FLAG_SPSUM_PARAM`），后面紧跟着「You can only Special Summon "这张卡" once per turn
this way.」的是 `once := true`。看双方场上·墓地·除外的卡有几张的条件是 `.count { f := 条件, 哪些地方 := true } 至少 (some 最多)`（`ProcCond.count`；数的地方和 `StatPer` 一样）：
「by having exactly 3 DARK monsters in your GY」（暗黑武装龙）是 `.count { f := { attrs := [.dark] }, myGrave := true } 3 (some 3)`，
「5 or more …」没有最多，「you have no Spell/Trap Cards in your GY」（超重武者 大草鞋-G）是 0 张到 0 张；
「4 or more "Lightsworn" monsters with different names」（裁决之龙）是 `.grave 条件 4`；场上的怪兽只数表侧表示的，除非有 `faceDown := true`，
墓地的二重怪兽当作通常怪兽，和 ygopro 的脚本一样。两个条件用 `.both`（「…, and you control no monsters」）、`.either`（「or」）合起来，
「you control no monsters, or all monsters you control are "Gouki" monsters」（刚鬼 闪光斧踢蝎的不解放作召唤）是 `.onlyMine 条件`，
「a Level/Rank 2 monster」（卫星闪灵·蓝色喷流灵）是条件里的 `only := some (.levelRank 2)`。
后面跟着「If you do, you cannot conduct your Battle Phase for the rest of this turn.」这样的限制的记为 `oath := { … }`（`Proc.oath`：从这次特殊召唤之后开始，不看之前）。
召唤规则后面的句子不是上面这几种能力的话，当作没有前面的召唤规则再判断一次（黑羽-疾风之盖尔的起动效果、英豪挑战者 强袭之戟兵的贯穿和诱发效果）。
「If a face-up Xyz Monster is on the field, …」（光子杀戮者）、「If 2 or more Beast-Warrior monsters are on the field, …」（流水刺拳大熊猫）是 `.count` 里 `myField`、`oppField` 都是 `true`；
「your opponent controls a face-up Synchro Monster(s) and you control no face-up Synchro Monsters」（领头蝴蝶）是两个 `.count` 用 `.both` 合起来；
「all monsters you control are face-up "Gimmick Puppet" monsters (min. 1)」（机关傀儡-磁力人偶）是 `.control … 1 false` 加 `.onlyMine …`。
代价和卡的发动的代价一样的记为 `.pay 代价`（`ProcCost.pay`）：「by discarding 1 Level 5 or higher DARK monster」（暗黑战士 格雷法）是 `.pay (.discard 1 …)`，
「by sending 3 other monsters from your hand to the Graveyard」（合成龙）是 `.pay (.pick { n := 3, f, hand := true })`，「1 or more」（机甲大炮）再加 `more := true`，
「by banishing 1 face-up monster you control」（异次元的精灵）是 `how := .banish`，「by Tributing all monsters you control」（真魔兽 加泽特）是 `all := true`；
「by Tributing 1 "Sanga of the Thunder", "Kazejin", and "Suijin"」（门之守护神）后面再写三个条件，选的卡要和它们一一对上。
「Gains 800 ATK for each monster sent to the GY for this Special Summon」（机甲大炮）、「it gains ATK equal to the Tributed monster's original ATK」（炮塔战士）、
「This card's ATK becomes the combined original Levels of the sent monsters x 300」（合成龙）、「this card's Level becomes 8」（半月龙 半径龙）是召唤规则的 `made`（`ProcMade`）。
「If you have "Mystical Space Typhoon" in your GY, or your opponent controls no Spells/Traps」（绚岚之达维）是 `.either`；
「by having exactly 5 FIRE monsters in your GY」（炎灵神 派罗雷克斯）是 `.count … 5 (some 5)`；几个 `Control` 都要满足的（光波双颚机）是 `.fields […]`。
代价是让怪兽回到手卡·卡组、从卡组里选的，从墓地特殊召唤的，看场上怪兽现在的攻击力的（风来王 野风的「with 1500 or less ATK」），
带着「but its original ATK/DEF become halved」这样的附加条件的不收录；
效果文本整段符合一个模板（比如「Draw 2 cards.」「Destroy all monsters on the field.」）的通常魔法和速攻魔法、
通常陷阱和反击陷阱（比如「When an opponent's monster declares an attack: Destroy all your opponent's Attack Position monsters.」）；
留在场上的永续魔法、装备魔法、场地魔法和永续陷阱，它们的持续效果是攻击力、守备力的修正（比如「Equip only to a Warrior monster.
It gains 300 ATK/DEF.」「All EARTH monsters on the field gain 500 ATK and lose 400 DEF.」）、
「不能宣言攻击」（比如超重力网的「Level 4 or higher monsters cannot attack.」）、束缚（六芒星之咒缚），
或者特殊召唤并且连着那只怪兽（活死人的呼声、过早的埋葬），
手坑（比如栗子球的「During damage calculation, if your opponent's monster attacks (Quick Effect): You can discard this card; you take no battle damage from that battle.」），
以及效果是一个诱发效果的效果怪兽（比如食人虫的「FLIP: Target 1 monster on the field; destroy it.」、
杀人番茄的「When this card is destroyed by battle and sent to the GY: You can Special Summon 1 DARK monster with 1500 or less ATK from your Deck in Attack Position.」；
「When …: You can」的选发效果会「错过时点」，记为 `canMiss`），
或者是一个起动效果的效果怪兽（比如加农炮兵的「You can Tribute 1 monster; inflict 500 damage to your opponent.」、
弹射龟的「Once per turn: You can Tribute 1 monster; inflict damage to your opponent equal to half the Tributed monster's ATK on the field.」；
没有代价的起动效果只收录「Once per turn」或者按卡名计算的「You can only use this effect of … once per turn」的；
代价从手卡、场上选卡的，自己和另一只怪兽一起解放、除外的，也可以没有次数限制（重力击龙、小蜜蜂）；
只支付基本分的可以没有次数限制：创造之代行者 维纳斯的「You can pay 500 LP; Special Summon 1 "Mystical Shine Ball"
from your hand or Deck.」；代价还可以是把自己墓地的怪兽除外，记为 `cost := .banish 只数 条件`：未来侍、宝石骑士·堇青），
或者是一个从场上发动的诱发即时效果的效果怪兽（比如陷阱处理班 A组的「When your opponent activates a Trap Card, Tribute this face-up card to negate the activation of the Trap Card and destroy it.」、
雷魔神-桑迦的「Once while face-up on the field, during damage calculation in your opponent's turn, if this card is being attacked (Quick Effect): You can target the attacking monster; make that target's ATK 0 during damage calculation only.」；
代价和起动效果一样写在 `cost`（下面说）；死灵骑士的「Cannot be Special Summoned. When a monster effect is activated (Quick Effect): Tribute this face-up card; negate the activation, and if you do, destroy that monster.」
让怪兽效果的发动无效、破坏那只怪兽，「Cannot be Special Summoned.」记为 `noSpecial`；
核成守护者结束阶段的维持代价在建模的回合之外，不处理）。
反击陷阱无偿交换（「When your opponent activates a monster effect: Your opponent draws 1 card, also negate the activation, and if you do, destroy it.」）
也是怪兽效果的发动无效；天罚（「When a monster effect is activated: Discard 1 card; negate the activation, and if you do, destroy that monster.」）、
魔法干扰阵（「When a Spell Card is activated: Discard 1 card; …」）的代价是丢弃 1 张手卡，记为 `cost := .discard 1`；
叠返（「When a monster effect is activated that activates when a monster is Normal Summoned: …」）的时点是 `.summonEffect`。
「When …, activates」这一族的条件都写在 `.chaining { … }`（`Chaining`）里：是不是对方发动的 `opp`，什么卡 `card`，怪兽的效果 `monster`，
在哪里发动的 `spot`（透破拔的「in the hand or GY」、骷髅大王的「in the GY」），什么样的怪兽发动的 `doer`（神影依·舍金纳迦的「a Special Summoned monster on the field」），
效果做什么 `does`：「that would destroy 2 or more cards on the field」（反大革命）是 `.wrecks { least := 2 }`，「that would inflict damage」（废品栗子球、生命协调体）是 `.hurts`，
灰流丽的三条（从卡组加入手卡、特殊召唤、送去墓地；抽卡也算从卡组加入手卡）合起来是 `.digs`，屋敷童的三条（从墓地加入手卡·卡组·额外卡组、特殊召唤、除外）是 `.robs`，角笛粉碎的「that negates the Summon」是 `.foils`；
以什么为对象 `aims`（自然地星狮的「that targets exactly 1 card on the field」是 `.field (only := true)`）；
「discard the same type of card (Monster, Spell, or Trap)」（天位骑士、神之摄理、召唤兽 梅尔卡巴）是 `kin := true`。
这些条件和脚本对照过：脚本看的是 `Duel.GetOperationInfo` 里别的卡自己标的分类，模型看的是效果本身。
无效之后怎么样写在 `Negation` 里：「negate the activation, and if you do, destroy it」是默认的，「negate that effect」只把效果无效（`soft := true`），
「banish it」「return it to the hand」「shuffle that card into the Deck」是 `to := some .banish`、`.hand`、`.deck`，
「your opponent cannot activate cards with the same name …」（电脑网冲突、封魔的咒印）是 `ban := true`；
后面的「then …」和别的卡一样是 `follow`，「and if you do, … that monster's original ATK」（吸血鬼的支配）是 `Next.healAtk`。
不是反击陷阱的卡，脚本里没有 `EFFECT_FLAG_DAMAGE_STEP` 的（灰流丽、星光大道……）标上 `noStep := true`。
召唤无效的反击陷阱（神之宣告的「When a monster(s) would be Summoned, OR a Spell/Trap Card is activated: Pay half your LP;
negate the Summon or activation, and if you do, destroy that card.」、升天之角笛的「When a monster(s) would be Summoned: Tribute 1 monster;
negate the Summon, and if you do, destroy that monster(s).」）的时点是 `.summoning w`：`w` 记着能无效哪几种召唤
（「Summoned」是通常召唤、反转召唤、特殊召唤，「Normal or Special Summoned」没有反转召唤，「Special Summoned」只有特殊召唤）、
是不是只能无效对手的（「When your opponent would …」）、是不是只能无效 1 只的（升天之黑角笛「exactly 1 monster」）、
另外还能无效什么的发动（「OR a Spell/Trap Card is activated」「OR a monster effect is activated」，神之警告的
「that includes an effect that Special Summons a monster(s)」）；效果是 `.negateSummon f fate`（混沌落穴只无效光·暗属性的、
除外，反冲回到手卡）；代价是支付基本分（「Pay half your LP」记为 `.halfLP`）、解放 1 只怪兽（「Tribute 1 Psychic-Type monster」：
里侧表示的也可以）或者丢弃 1 张手卡。剑之落穴的「…, while you control an "X-Saber" monster:」是发动条件
（和魔弹-亡命之徒一样记为 `ifControl`）。
改变表示形式的卡记为 `.positions 自己 对方 m`（场上的全部怪兽）或者 `.repos 自己 对方 m`（以 1 只怪兽为对象），`m : PosMap` 记着攻击表示、守备表示、里侧守备表示的怪兽分别变成什么（`atk`、`dfn` 为真时攻击 ↔ 守备，`down` 是里侧表示的翻成表侧攻击表示还是表侧守备表示）。
伊塔库亚的暴风、重力解除的「Change the battle positions of all face-up monsters …」只改变表侧表示的怪兽（ygopro 的脚本是 `ChangePosition(g, POS_FACEUP_DEFENSE, 0, POS_FACEUP_ATTACK, 0)`），地震、进入禁止！No Entry！！把攻击表示的变成守备表示，沙漠之光的「changed to face-up Defense Position」也把里侧表示的翻开，卡片反转者（旧的写法「Send 1 card from your hand to the Graveyard. …」：第一句是代价）把对方里侧表示的怪兽翻成表侧攻击表示；怪兽有重力球（反转）、巴尔萨斯异虫（「When this card is Normal Summoned: Target …」没有「You can」，必须发动）、星圣·毕星团（取除 1 个超量素材）、侍刀男爵（「Once per turn, you can select …」，旧的写法里 select 就是取对象）。暗之拜访（「Discard 2 cards from your hand. Select 1 face-up monster …」）和月之书一样记为 `.toFaceDown`，代价是丢弃 2 张手卡。连接怪兽不能改变表示形式（`IsCanChangePosition`），ygopro 的脚本要求有会改变的怪兽才能发动，模型也是；卡片反转者、重力解除在 ygopro 里只要对方（场上）有怪兽就能发动，场上只有连接怪兽时模型不能发动，ygopro 能发动但什么都不做。十手武士的类型行（Warrior/Tuner）没有「Effect」，按非效果怪兽的规则不收录；石像怪道化师「When this card is Summoned」包括特殊召唤，诱发的时机没有，不收录。
抽卡和丢弃：天使的施舍的「Draw 3 cards, then discard 2 cards.」记为 `.drawDiscard 3 2`（ygopro 的脚本 `if Duel.Draw(p,d,REASON_EFFECT)==3` 才丢弃，丢弃的卡在结算时从抽卡之后的手卡里选），成金哥布林的「Draw 1 card, then your opponent gains 1000 LP.」记为 `.draws 1 0 1000`（抽到了卡对方才回复），强欲的赠物（通常陷阱）的「Your opponent draws 2 cards.」记为 `.draws 0 2 0`，手札抹杀的「Both players discard as many cards as possible from their hands, then each player draws the same number of cards they discarded.」记为 `.handReset none`（发动时双方手卡合计至少 1 张、自己的卡组至少有自己手卡的张数，这张卡不算），变形壶的反转效果「… then each player draws 5 cards.」记为 `.handReset (some 5)`，骸骨天使的「FLIP: Draw 1 card.」和冰结界的番人 冰凤的「If this card is destroyed by battle and sent to the GY: Draw 1 card.」是抽 1 张的诱发效果。无谋的贪心的「skip your next 2 Draw Phases」在建模的回合之外，记为 `.draw 2`。ygopro 里效果让玩家从张数不够的卡组抽卡的话那个玩家输掉决斗，模型只是抽完为止。暗黑界的取引、手札断杀这样双方各自选丢弃哪些卡的卡（模型里结算时只有发动的一方选卡），暗黑之宝箱怪 LV1 这样还有别的效果的卡不收录。
检索和特殊召唤的通常魔法、速攻魔法只收录整段是一句的（增援的「Add 1 Level 4 or lower Warrior monster from your Deck to your hand.」、
星球改造的「Add 1 Field Spell from your Deck to your hand.」、古之规则的「Special Summon 1 Level 5 or higher Normal Monster from your hand.」、
光子引导的「… from your hand in face-up Attack Position.」），条件是「Normal Monster」的记为 `normal := true`，
所以通常怪兽都标上了 `normal := true`。
特殊召唤的来源记为 `SummonFrom`：只从手卡的是 `.hand`，只从卡组的是 `.deck`，
「from your hand or Deck」（从手卡或卡组，结算时两边都可以选）是 `.handOrDeck`，收录整段符合模板的
紧急瞬间移动（「Special Summon 1 Level 3 or lower Psychic monster from your hand or Deck, but banish it during the End Phase of this turn.」，
结束阶段除外在建模的回合之外）、陷阱卡创星改归（「… but destroy it during the End Phase of the next turn.」也在回合之外）、
网络小龙（「When this card is Normal Summoned: You can Special Summon 1 Level 2 or lower Normal Monster from your hand or Deck in Defense Position.」）、
光子帝王（「When this card is Normal or Flip Summoned: You can Special Summon 1 "Photon Caesar" from your hand or Deck.」，
按卡名选的记为 `name := some "光子帝王"`）、三轮车人和二轮车人（被战斗破坏送去墓地时）；
「from your Deck or GY」（从卡组或墓地）是 `.deckOrGrave`，「from your hand or GY」（从手卡或墓地）是 `.handOrGrave`，
墓地的怪兽也可以选（连接怪兽除外），收录迅捷河狸（「When this card is Normal Summoned: You can Special Summon 1 Level 3 or lower "Nimble" monster from your Deck or GY.」）、
加把劲枪兵（「… 1 "Ganbara Lancer" from your hand or Graveyard in face-up Defense Position.」）、娱乐伙伴 助手驴，
以及黑魔术的帷幕（「Pay 1000 LP; Special Summon 1 DARK Spellcaster-Type monster from your hand or Graveyard.」，记为 `cost := .payLP 1000`）。
「from your Deck or GY」（从卡组或墓地）加入手卡记为 `.search 条件 false true`（第三个参数是「也可以从墓地」）：龙破坏之证（「Add 1 "Buster Blader" from your Deck or GY to your hand.」）、占术姬 弓箭风精（仪式魔法卡）；不给糖就捣蛋！（两种卡名任选一种）还没有收录。
二重怪兽（开头是「This card is treated as a Normal Monster while face-up on the field or in the GY. While this card is a Normal Monster on the field, you can Normal Summon it to have it become an Effect Monster with this effect.」）
记为 `gemini := true`：后面写着的效果按别的效果怪兽的模板识别，再度召唤（`Action.again`）之后才有。45 只里收录了 19 只，其余的缺后面那个效果的机制。
「变成再度召唤的状态」：力量解放记为 `.rouse`，炎妖蝶 维尔普斯、黑兽龙的「Special Summon that target, and if you do, it becomes an Effect Monster, and gains its effect(s).」是 `.reborn` 的 `wake := true`。
等级变化记为 `.setStat { who := 哪只怪兽, val := .same, atk := false, lv := some 怎么变 }`（写法在 `LEVEL_DOES` 里）：
「increase its Level by 1」是 `.op (.up 1)`，「reduce」是 `.op (.down 1)`，「its Level becomes 6」是 `.op (.to 6)`，
「this card's Level becomes the Level of that monster」（复制植物）是 `.same`，
「the Levels of both that monster and this card become the combined current Levels of those 2 monsters」（光子卫星）是 `.sum`，
「increase this card's Level by that monster's」（黑羽-沙尘之哈麦丹）是 `.add`；「… and its ATK by 600」（发条战士）的攻击力是 `plus := 600`。
「1 other …」「…, except this card」是条件里的 `others := true`；脚本里等级已经一样就不能选的（幻木龙、机关傀儡-齿轮变速者、啸叫战士等）有 `lvMoves := true`。
对象要有等级（`minLevel := 1`：超量怪兽、连接怪兽不能选）；写着「that has a Level」的也一样。「until the end of this turn」不写，因为只建模这一个回合。
「declare a Level between 1 and 3」（下降潮流）记成 3 个选择效果（`Card.alt`），宣言现在的等级不行。
「This effect can only be used once while this card is face-up on the field.」（发条怪兽）在一个回合里和「1 回合 1 次」一样，记为 `once := true`。
把自己特殊召唤的效果记为 `rise := some { … }`（`Rise`），其余的句子照别的怪兽的条件判断：
「from your hand」「If this card is in your hand」是 `hand := true`，「If this card is in your GY」是 `grave := true`；
「You can send 1 other LIGHT monster from your hand to the GY;」是代价 `cost := .discard 1 条件`（`send := true`：送去墓地，不是丢弃，「被丢弃时」的效果不诱发），
「place 1 card from your hand on the top of the Deck」是 `.bottom 1 {} true`，「banish 1 Tuner from your GY」是 `.banishGY 1 条件`；
「If you control no monsters」「If you control an "Aesir" or "Nordic" monster」「your opponent controls no cards in their Spell & Trap Zone」是条件 `cond`；
先写特殊召唤、再写另外的效果的（科技属 齿轮僵尸、斩机 加武）放在 `effect` 里；「return it to the hand, and if you do, Special Summon this card」（亚马逊灵术师、魔力猎犬）、
「reduce its Level by exactly 2, and if you do, …」（缓存猫娃L2）、「send the top card of your Deck to the GY, and if you do, …」（成长的鳞茎）还有 `first := true`；
「in Defense Position」是 `dfn := true`，「but banish it when it leaves the field」是 `ban := true`，「(but it cannot attack this turn)」是 `lim := .noAttack`，
「also you cannot Special Summon monsters for the rest of this turn, except …」是 `oath`，「once per turn」和「once per Duel」都是 `once := true`（只建模一个回合）。
从墓地特殊召唤「秘旋谍-天才」要自己场上有「秘旋谍-花公子」，它还没有收录，所以在模型里不能发动。
代价是丢弃自己、取除素材、公开手卡的，从手卡或者场上选代价的，以及别的卡特殊召唤的时候诱发的（「When …, you can Special Summon this card from your hand」）还没有收录。
墓地的卡不算在回合长度的预算里，所以怪兽的效果从墓地特殊召唤、加入手卡，让场上的卡回到手卡，特殊召唤衍生物，把怪兽变成里侧守备表示，每发动一次都要用掉 1 次 `Player.effectsLeft`（见 `TurnBound.lean`；开局时按双方的卡给足次数，实际对局用不完）；这些效果的写法在 `BIG_DOES` 里，诱发效果、起动效果（`IGN_COSTS` 的各种代价）、诱发即时效果共用；
「Target 1 … in your GY; add it to your hand.」（以自己墓地 1 张……为对象加入手卡）记为 `.recover 条件`，
收录死者转生（「Discard 1 card, then target 1 monster in your GY; add it to your hand.」）、战士生还、古代的整备场，
以及能选魔法卡的魔法石采掘（「Discard 2 cards, then target 1 Spell in your GY; add it to your hand.」，记为 `cost := .discard 2`）、
魔法再生（「Send 2 Spells from your hand to the GY, then target 1 Spell in your GY; …」，记为 `cost := .discard 2 { sort := .spell none }`）。
「……, then target」的代价先支付再选对象，作为代价丢弃的卡也可以选。能选魔法陷阱卡的要有丢弃手卡的代价（`CardKind.effect?`，
否则两张这样的卡可以互相加入手卡，一回合永远不结束），没有代价的不收录；反转效果的（圣魔术师）也不收录；
带「but negate its effects」「cannot attack directly」这些附加条件的还没有收录。
「Target 1 … monster in your GY; Special Summon it.」（以自己墓地 1 只……怪兽为对象特殊召唤）记为 `.reborn true 条件`
（第一个参数是「只限自己墓地」，死者苏生的「Target 1 monster in either GY; Special Summon it.」记为 `.reborn false`），
收录苏生纹章（「Target 1 "Heraldic Beast" monster in your GY; Special Summon it.」）、银龙的轰咆（「Target 1 Dragon Normal Monster
in your GY; Special Summon that target. You can only activate 1 "Silver's Cry" per turn.」，记为 `{ races := [.dragon], normal := true }`、
`once := true`）、通常陷阱真红眼之魂、星尘的残光；回忆的秋千、六武众推参！在结束阶段破坏特殊召唤的怪兽，那在模型覆盖的回合之后，
所以一样收录。写着「in Defense Position」「but its effects are negated」这些附加条件的还没有收录。
破坏场上的卡：「Destroy all Warrior monsters on the field.」（战士抹杀）记为 `.destroyMonsters true true { races := [.warrior] }`，
种族、属性只看得到表侧表示的怪兽，所以里侧表示的怪兽不破坏、也不算（神之息吹写着「face-up」，一样）；
「Target 1 [face-up |Set ]card / monster / Spell/Trap on the field / your opponent controls; destroy it.」（以场上的卡为对象破坏）
里任意表示形式的「monster」记为 `.destroyMonster 条件`（和以前的反转、起动效果的模板一样），别的记为 `.destroyCard 条件`
（`FieldFilter`：哪一方、怪兽还是魔法陷阱卡、表侧表示还是盖放的卡）：龙卷的「Pay 500 LP, then target 1 face-up Spell/Trap on the field;
destroy that target.」是 `.destroyCard { monsters := false, faceDown := false }`、`cost := .payLP 500`，
地帝 格兰玛格的「If this card is Tribute Summoned: Target 1 Set card on the field; destroy that target.」是 `.destroyCard { faceUp := false }`，
雷破的「Discard 1 card, then target 1 card on the field; destroy it.」是 `.destroyCard {}`、`cost := .discard 1`。
诱发效果的代价（「…: You can discard 1 card; …」）用起动效果的那些写法（`IGN_COSTS`），记在 `cost` 里：阿不思的落胤 `cost := .discard 1`，水精鳞-深渊雀鳝兵 `cost := .discard 1 { attrs := [.water] }`，
侵入魔鬼·飞蛾 `cost := .payLP 1000`，强袭翼龙（解放自己）`cost := .self`，鰤子姬（除外自己）、红莲恐龙 `cost := .detach 1`，暗黑骑士 珀耳修斯（除外墓地的暗属性怪兽），
次世代水精灵（从卡组把水属性怪兽送去墓地）和捕食植物 蜂兰蝎（从手卡）是 `.pick`；「被送去墓地时的效果」（`Burial`）的代价也一样（地狱龙、永火骑士、牛头鬼、秘学家）。
对象在付了代价以后再选（刚丢弃的怪兽也可以是对象），但是付之前就要有能选的对象，和脚本一样。最终念力食人魔（87622767）没有收录：脚本让它在同一次战斗里被破坏了也能发动。
「(except during the Damage Step)」是条件 `.noDamage`。「Tuner monster」「Pendulum Monster」「Flip monster」「non-Tuner」是 `only := some .tuner`、`.pendulum`、`.flip`、`.noTuner`；
进化虫·兔鳄有反转时的效果，但是不是反转怪兽（`notFlip := true`）。
怪兽的诱发时机有反转（雪人食人怪的「If this card is flipped face-up」也当作反转）、被战斗破坏（阴间领路人、墓场蠕动者）、
「If this card is Tribute Summoned」（只收录 5 星以上的怪兽：它们的通常召唤一定是上级召唤，按通常召唤成功时诱发处理）；
起动效果有解放自己（入魔鲸人）和取除超量素材（终焉守护者 阿德琉斯）。
除外：上面这些「destroy it / that target」换成「banish it / that target」的记为 `.destroyCard 条件 true`（离场的卡不进墓地，「送去墓地时」的效果不诱发），
黑核的「Discard 1 card, then target 1 face-up monster on the field; banish that target.」是 `.destroyCard { spellTraps := false, faceDown := false } true`、
`cost := .discard 1`；「target 1 card / monster / Spell/Trap in your opponent's GY; banish it / that target.」（以对方墓地的卡为对象除外）
记为 `.banishGrave 条件`：卡片除外士的「Once per turn: You can target 1 card in your opponent's Graveyard; banish that target.」是起动效果
`.trig (.banishGrave { sort := .any })`、`once := true`，D.D.乌鸦的「(Quick Effect): You can discard this card to the GY,
then target 1 card in your opponent's GY; banish that target.」是没有时点条件的手坑（`Trigger.free`，开放状态下回合玩家也能发动）。
「Target 1 card you control; destroy it.」（误爆）这样「you control」的对象记为 `FieldFilter` 的 `side := some .mine`：
误爆是 `.destroyCard { side := some .mine }`。
回到手卡：「destroy it / that target」换成「return it / that target to the hand」的魔法卡、通常陷阱记为 `.bounce 条件`：
强制脱出装置的「Target 1 monster on the field; return that target to the hand.」是 `.bounce { spellTraps := false }`
（回到持有者的手卡，额外卡组的怪兽回到额外卡组，「送去墓地时」的效果不诱发）。能以表侧表示的魔法陷阱卡为对象的
回到手卡会让「预算」增加，魔法卡、陷阱卡只收录有丢弃手卡的代价的（喧闹的邪恶灵、惊煌甩尾的这一句没有代价，没有收录）；
怪兽的效果没有这个限制（夜叉、深渊士兵、星圣·昴星团）。「target up to 2 monsters on the field; return those targets to the hand」
记为 `.bounceCards [条件, 条件] true`（企鹅士兵、喷霞虫）。
永续魔法、场地魔法、永续陷阱在场上发动的效果记为 `fieldFx := [{ … }]`（`FieldFx`，一张卡可以有几个），其余的句子照留在场上的卡的条件判断：
魔法卡的是自己主要阶段的起动效果，永续陷阱的是诱发即时效果（`trigger := .free`），盖放的卡发动的同时也能用；
「during the Main Phase」是 `time := .main`，「during your Main Phase or your opponent's Battle Phase」是 `time := .mainOrFoeBattle`；
「If you control no monsters」是 `noMonsters := true`，「You must control no monsters to activate and to resolve this effect.」还有 `still := true`（处理时再看一次），
「if your opponent controls a monster」是 `oppMonsters := true`；
「Tribute 1 monster」「discard 1 card」「pay 800 Life Points」「banish 3 Wyrm-Type monsters from your Graveyard」是代价 `cost`；
「Once per turn」是 `once := true`（按场上的那张卡算），「You can only use this effect of "…" once per turn」是 `nameOnce := true`（按卡名算），
「You can only activate this effect of "…" once per Chain」是 `chainOnce := true`（按卡名算）。
要把这张卡自己送去墓地的、放指示物的，以及特殊召唤的衍生物可以选表示形式的（空中补给）还没有收录。
烙印之兽要自己场上有「深渊之兽」怪兽，地狱门的契约书要卡组有「DD」怪兽，核心传送装置和超越核心界限要核成兽的钢核，召魔装着的第 2 个效果要「以太神兵龙」怪兽：
这些卡都还没有收录，所以在模型里不能发动。
永续魔法、场地魔法、永续陷阱在场上诱发的效果记为 `fieldTrig := [{ … }]`（`FieldTrig`），`when` 是什么时候诱发：
「When/If/Each time a monster(s) is (Normal or) Special Summoned」是 `.summon { … }`：`f` 是哪些怪兽，`hows` 是「Fusion, Synchro, …」，
「from your GY」是 `fromGrave := true`，「from the hand to your field」是 `fromHand := true`，「exactly 1 monster」是 `single := true`，
「using 2 or more Tributes」是 `tributes := 2`，「while a monster with the same card type is on the field」是 `twin := true`，
「If your opponent Normal or Special Summons」是 `foe := true`（对方进行的召唤，不看召唤到谁的场上）；
「inflicts battle damage to your opponent」是 `.damage`，「destroys an opponent's monster by battle and sends it to the GY」是 `.kill`，
「attacks or is attacked, after damage calculation」是 `.fought`，「When an attack is declared involving your … monster」是 `.attack`；
「You can」是 `optional := true`，其中「When … you can」的脚本没有 `EFFECT_FLAG_DELAY`，会错过时点，是 `canMiss := true`；
「if you have no cards in your hand」是 `noHand := true`；`once`、`nameOnce` 和上面一样。
「is destroyed」「is sent from the field to the GY」是 `.lost { … }`：`f` 是离场前是什么样的怪兽，`how` 是怎么离场的
（`.destroyed` 被破坏，`.battle` 被战斗破坏，`.byFoe` 被对方的效果破坏，`.struck` 被对方的效果或者对方怪兽的攻击破坏（鬼计亡灵），`.any` 不管怎么离场），「and sent to the GY」是 `grave := true`，
「to your GY」是 `home := true`；战斗破坏也算的，脚本里有 `EFFECT_FLAG_DAMAGE_STEP`，是 `damage := true`。
怪兽看别的卡的诱发效果记为 `watch := some { … }`（`Watch`），时点和上面一样，另外「when an opponent's monster declares an attack」是 `.foeAttack`；
「While you control this face-up Attack Position card」是 `attack := true`（处理时也要），「This card must be face-up on the field to
activate and to resolve this effect.」是 `stays := true`（斯巴达咒术师的脚本也这样检查）。
这些都不看这张卡自己的召唤（脚本里的 `not eg:IsContains(e:GetHandler())`）。
在手卡、墓地里诱发，把自己特殊召唤的效果记为 `rise := some { on := some { … }, … }`（`Rise.on`，也是 `Watch`），时点和上面一样，另外
「you Normal Summon …」是 `own := true`（看谁召唤的，不看在谁的场上），「your opponent Normal Summons/Sets a monster」是 `set := true, foe := true`，
「declares a direct attack」是 `.foeAttack true`，「an attack is declared involving your face-up monster and an opponent's monster」是
`.attack {} true`，「you take battle damage」是 `.hurt`，「destroyed by a card effect」是 `how := .effect`；看战斗破坏、战斗伤害的是
`damage := true`。「in Attack Position」是 `atk := true`，「in Defense Position」是 `dfn := true`，都没有写的发动时可以选。
「You can pay 500 LP;」是代价 `cost := .payLP 500`（`Rise.cost`）；特殊召唤之后的「then, …」「and if you do, …」是 `on` 里的 `effect`
（没有的话是 `.gainLP 0`），「also you cannot Special Summon …」是 `oath`。「Cannot be used as a Synchro Material」是 `noSynchro := true`（影蜥蜴）。
「This card must attack, if able」是 `mustAttack := true`。「When this card is targeted for an attack」是 `watch := some { when := .targeted, … }`，
写了「face-up Attack Position」的加上 `ready := true`（诱发时要是攻击表示）或者 `attack := true`（处理时也要是），发条骑士的「a "Wind-Up" monster
you control」是 `.targeted { series := some "Wind-Up" } none`（包括它自己；死体守卫者看的是别的怪兽：`.targeted {} (some false)`）；变成守备表示是 `.selfPos`，「if you do, negate the attack」是它的 `stop := true`。
陷阱卡「When a … monster you control is targeted for an attack」是时点 `Trigger.targeted`（以前神圣之铠 -反射镜甲- 记成攻击宣言时），
「while you control a face-up Defense Position … monster」是条件 `Control.dfn`。
「make your opponent's attack a direct attack instead」是 `.redirect .direct`（先给与伤害的是 `.direct true`），「change the target to this card」是
`.redirect .me`，「You select the attack target」是 `.redirect .free`。特殊召唤之后的「change the attack target to it and perform damage
calculation」是 `lure := some { now := true }`，「change the attack target to it, and if you do, that attacking monster's ATK is halved」是
`lure := some { half := true }`。「Target the opponent's attacking monster and that monster you control; destroy both」这样的是 `.smite`。
效果后面还有一句的（「…, and if you do, …」「…, then …」「…, also …」），前半句照原来的模板，后半句记成 `follow`（导入器的 `FOLLOWS`）：
「and if you do」和「then」要前半句做到了才处理（`did`：破坏、除外了是 `.gone`，特殊召唤了是 `.landed`，抽了卡、加入了手卡是 `.drew`），
「also」不管做到没有都处理；「then」是 `wait := true`，前半句的事件算错过时点。「also you cannot …」是 `.swear`。
「Draw 2 cards, then banish 1 DARK monster from your hand, or, if you do not have any in your hand, send your entire hand to the GY.」
（暗之诱惑、凡人的施舍）是 `.drawBanish`。
后半句要再选卡的（「then discard 1 card」「then you can send 1 Dragon monster from your Deck to the GY」）是 `.pick`，写着「you can」的 `may := true`；
「with the same name」「with a different Attribute」这样的关系是 `.pick` 的 `kin`。发动时手卡、卡组要有后半句的卡的话（看 ygopro 的 `chk==0`）是 `hand`、`twin`。
「Send 1 … from your Deck to the GY, and if you do, add 1 monster with the same name …」（苦涩的决断）是 `.more (.dupe …)`。

攻击次数：「can attack all monsters your opponent controls once each」是 `attackAll := true`，「If this card destroys an opponent's monster by battle,
it can attack once again in a row」（只再 1 次可以继续攻击）是诱发的效果 `.encore`（冥界浊龙 龙叹只能向怪兽攻击：`.encore true`），
「if this card attacks a Defense Position monster, it can make a second attack in a row」（双剑破坏者、熔岩双杀手）不是发动的效果，是 `rerun := some { … }`，
里面是墓地的条件（`GraveCond`）；「After this card attacks, if your opponent controls a monster, this card can make a second attack in a row」是 `twiceFoe := true`。
「target 1 "Ninja" monster you control; it can make a second attack during each Battle Phase this turn」是 `.pump { …, twice := true }`。
究极恐兽的「monsters other than "Ultimate Tyranno" cannot attack」是 `attackFirst := true`。
「If this card attacks or is attacked, your opponent takes no battle damage」（神机王 乌尔）是 `noDeals := true`，
「Your opponent cannot activate monster effects during the Battle Phase」是 `hold` 的 `inBattle := true`。
世界末日的「"Ruin, Queen of Oblivion" or "Demise, King of Armageddon"」是 `name` 和 `orName`。

只起限制作用的句子：「You can only control 1 "Amazoness Tiger".」是 `sole := .own`，「There can only be 1 "Solar Wind Jammer" on the field.」是 `sole := .field`。
「Cannot be used as Synchro Material, except for the Synchro Summon of an "X-Saber" monster.」是 `matBans` 里的一条：`synchro := true, but := some 条件`；「and all other materials must be "Scrap" monsters」是 `mates`，
「If this card was Special Summoned, it cannot be used as a Synchro Material.」（黑羽-东云之东风）是 `sp := true`。效果特殊召唤的怪兽不能作为同调素材（由魔界到现世的死亡导游、混沌之女神）是 `lim := .noSynchro`。
「Cannot be Normal Summoned while you control a monster.」（巨龙）是 `sumBars`，脚本里只限制召唤，所以可以盖放。
「monsters with an ATK equal to 1900 or more cannot declare an attack」（筮龟）、「Level 4 or higher monsters cannot declare an attack」（冰结界的术者）是 `lockAttack`；「This card cannot declare an attack unless you control another Dragon-Type monster.」（巨龙）是 `atkNeed`。
卡名：「This card's name is always treated as "Harpie Lady"」是 `callName`（哪里都算），「This card's name becomes … while on the field or in the GY」是 `fieldName` 和 `graveName`。
「"Red-Eyes Black Dragon" cannot attack the turn you activate this card.」（黑炎弹）是 `oath` 的 `atkOnly := some { except := [卡名] }`，「Monsters you control cannot attack this turn.」（无力的证明）是 `noDeclare`；攻击过的怪兽离场以后也算，和脚本里数攻击宣言的计数器一样。

一只怪兽有两个诱发效果的话，「When this card is Normal Summoned: …」和「When this card is Special Summoned: …」（红莲共鸣者）里的一个写成 `trigger`，另一个写成只看自己的 `watch`（`me := true`）。

特殊召唤的怪兽：「Special Summoned monster」是 `MonsterFilter`、`Control` 的 `came := .special`，「monster that was Special Summoned from the Extra Deck」是 `came := .extra`。
「Can attack all Special Summoned monsters your opponent controls, once each」是 `attackAll := true, sweeps := .special`。
「While this Special Summoned card is on the field」「If this card was Special Summoned」是 `Shield` 的 `special := true`、`Flux` 的 `whens := [.special]`。
「If this card is Special Summoned from the GY」「from the hand」是诱发的时机 `.born .grave`、`.born .hand`；脚本里看的是 `IsSummonLocation`、`IsPreviousLocation`。
「inflict damage to your opponent equal to its original ATK」（急袭猛禽-恶魔雕）是 `.halfHurt … true`，「both players take damage equal to half the original ATK of the destroyed monster」是 `.burnAtk true`；只给与对方伤害的是 `.burnAtk`（金刃锤击，原本攻击力）、`.burnAtk false .half`（古代的机械爆弹，原本攻击力的一半）、`.burnAtk false .field`（混沌No.39 希望皇 霍普雷V，在场上的攻击力，里侧表示的是 0）。
「add 1 "Machine Angel" Spell or 1 "Ritual Sanctuary" from your Deck to your hand」（电子化蛋天使）是卡片条件的 `also := some 卡名`：满足前面的条件，或者就是这张卡。
「send it to the GY, and if you do, Special Summon 1 Level 4 or lower Normal Monster from your hand」（给恶魔的贡物）是 `follow` 的 `did := .buried`；
脚本里发动时要手卡有这样的怪兽、自己的怪兽区域有空格的是 `hand := some …`、`room := true`。

战斗破坏的怪兽的效果无效化：「Negate the effects of monsters destroyed by battle with this card」是 `hush := some {}`；
「monsters destroyed by battle with Fiend monsters you control」（冥界的魔王 哈·迪斯）是 `«by»`，「Flip monsters」是 `flip := true`，
脚本里要求自己没有被战斗破坏的是 `alive := true`，「while there is an EARTH monster on the field」这些条件是 `cond`。
装备魔法（破邪之大剑-黄昏）是 `.hush`。扩散的波动是 `.pump { …, wave := true }`。
「If this card battles a LIGHT monster, after damage calculation: Negate the effects of that monster」是诱发的效果 `.foeDo .mute`；
没有写条件的两张（入魔鬼火、电气红松鼠）脚本里要求那只怪兽是效果怪兽（`TrigCond.foeFx`）。
「Cannot be Special Summoned from the GY」是 `noRevive := true`；绝对服从魔人的「This card can only attack if …」是 `loneAttack := true`。

「这张卡被送去墓地的场合」：「If this card is sent to the GY: …」是 `burial := some { effect := … }`，和怪兽的 `trigger` 分开放，所以一张卡可以两样都有。
`«from»` 是从哪里送去的（「from the field to the GY」是 `[.field]`，不写就是场上、手卡、卡组、超量素材都算），
`how` 是怎么送去的：「by a card effect」是 `.effect`，「by your opponent's card」是 `.foe`，「destroyed by battle or card effect」是 `.broke true true`，
「Tributed」是 `.released`，「as a Fusion Material」是 `.fused`，「detached from an Xyz Monster」是 `.detached`。
「this card you control」「this card in your possession」是 `home := true`：控制权在对方那里的不算。
效果是把自己特殊召唤的（出于黑暗的绝望）写在 `rise`；「When …, you can」另外记 `canMiss := true`（会错过时点）；
「You can only use 1 "…" effect per turn, and only once that turn」（影依兽）是 `shared := true`。

诱发即时效果（`quick := some { … }`）的代价写法和起动效果相同：「Tribute this card」是 `cost := .self`，
「banish this card」（星际仙踪-稻草人）是 `.self false true`，「Tribute 1 "Naturia" monster and this card」（自然叶脉）是 `.pair`，
「Tribute 1 other Insect monster」（蜂军-毒针之针刺蜂）是 `.tribute`，「discard 1 Spell」（魔女术工匠·服装女巫）是 `.discard`，
「pay 1000 LP」（精神界恶魔）是 `.payLP`，「banish 1 "Laval" monster from your Graveyard」（炎热刀 日珥）是 `.banish`。
发动条件：「During the Main Phase」是 `mainOnly := true`，「during your opponent's turn」是 `oppTurn := true`，鲜花骑士的「during your turn」是 `myTurn := true`，
「while you have no cards in your hand」（炼狱龙 食人魔龙鬼）是 `noHand := true`，「that targets this face-up card」（内向尼特魔术师）是 `aimed := true`。
「When a card or effect is activated that targets …」的条件写在时点里：`aims := some (.mon 条件)` 是场上的怪兽（「targets exactly 1 … (and no other cards)」是 `.mon 条件 true`），
`.field` 是场上的卡，`.own` 是自己场上·墓地·除外的卡（圣刻天龙-九神龙）。
「When your opponent would Summon a monster(s)」（核成过量体）的时点和升天之角笛一样是 `.summoning w`。

从手卡发动的效果是 `handTrap := some (时点, 效果)`：「During your opponent's Main Phase」（效果遮蒙者）是 `.foeTurn false`，「opponent's Battle Phase」（命运英雄 匕首人）是 `.foeTurn true`；
「send this card and 1 other Fairy monster from your hand to the GY」（紫光之宣告者）除了自己以外的代价是 `handCost := .discard 1 { races := [.fairy] }`。
「1 Effect Monster」是 `fx := true`：有效果、效果没有无效的怪兽。

在墓地发动的效果记为 `graveFx := some { … }`（`GraveFx`），怪兽、魔法、陷阱都可以有，放在卡的最后一句：
「You can banish this card from your GY; …」是默认的代价，「banish this card and 1 other "Laval" monster from your Graveyard」（熔岩炎湖畔的淑女）再加 `cost := .banishGY 1 条件`，
「banish this card and discard 1 card」（劫火之长眠姬 幽鬼睡美人）再加 `.discard 1`。代价不是除外自己的是 `stay := true`：
「banish 2 Warrior monsters from your GY; add this card to your hand」（神剑-凤凰剑）、「discard 1 "Fabled" monster to the GY, except …; add this card to your hand」（魔轰神 库沙诺）、
「place 1 card from your hand on top of the Deck; add this card to your hand」（魔救之合缘）；「add this card to your hand」是 `me := true`，效果是 `.recover`。
「If you control no monsters」「If you control a "Bujin" monster」「If you have 500 LP or less」是条件 `cond`（写法和特殊召唤的条件 `ProcCond` 一样）；
「except the turn this card was sent to the GY」是 `notFresh := true`。
「You can only use 1 "…" effect per turn, and only once that turn」（妖怪筑巢的祠堂）是 `share := true`，「You can only use each effect of "…" once per turn」的魔法·陷阱卡（英豪使者）是 `apart := true`。
「and if you do」「then」后面的处理和别的效果一样写在 `follow`：武神器-生的「and if you do, its DEF becomes 0」是变成了守备表示才处理（`did := .turned`，对象是同一只怪兽 `on := .same`）。
代价是把场上的卡解放的还没有收录；在伤害计算时发动的（护盾战士）见下一段。
「if this card is in the Graveyard because it was sent there this turn」（急袭猛禽-模拟伯劳）是 `fresh := true`。
「You can send 1 monster from your hand or field to the GY; add this card to your hand」（星杯的妖精 莉丝；扑天之叛逆是恶魔族·天使族怪兽）的代价是 `cost := .pick { hand := true, field := true, … }`。

看着场上的事、在墓地诱发的效果（`GRAVE_WATCH_WHEN`、`GRAVE_WATCH_DOES`）是 `graveFx := some { on := some { when := 时点, effect := 效果, … }, … }`，写法和场上的怪兽看别的卡的 `watch` 一样：
「When a Fusion Monster you control is destroyed by battle: You can banish this card from your GY; add 1 "Power Bond" …」（电子灯塔）的代价写成 `cost := .banish 1 { name := some "电子灯塔", sort := .any }`（除外的就是这张卡自己），
「When … you can」是 `canMiss := true`；「If an Xyz Monster(s) is sent to the GY, while this card is in your GY」（祭司 莉娃莉）是 `.sent { f := { how := some .xyz } }`；
「When a Synchro Monster you control declares an attack」（废品插座龙）是 `.declares { type := some .synchro }`。
怪兽自己送去墓地的时候「you can banish this card from your GY; …」（「星际仙踪」的机械族怪兽、暗道化师 彼得、成长的花朵）是 `burial` 的 `cost`，写法一样。
「You can only activate 1 "…" per turn.」限制的只是卡的发动，墓地的效果另外算（`apart := true`：暗黑界的傀儡、永火妄想、恐啡肽狂龙领域）。
「target 1 "Karakuri" monster you control; change its battle position」（机巧蛤蟆 四六二四）是 `PosMap` 的 `series`。

以墓地几只怪兽为对象、把它们一起特殊召唤的（`graves_effect`、`GRAVES`）是 `.graves { fs := [(条件, 只数)], call := some { … } }`：
「Special Summon them in Defense Position」是 `dfn := true`，「but their effects are negated」是 `neg := true`，「but they cannot attack this turn」是 `lim := .noAttack`，
「with different Levels」（刚鬼再战）是 `levels := true`；「target up to 2」（真红莲地毯）是 `up := true`。结算时少了一只怎么办卡文没有写，照 ygopro 的脚本（`SET_SCRIPT`）：
「2 只都」的（加特姆士的紧急指令）是 `all := true`，放不下剩下的全部就不处理的（永火将军、永火幻象、尖嘴鸟）是 `tight := true`。

诱发效果后面的「You cannot Special Summon monsters, except …, the turn you activate this effect.」（科多莫小龙）写在 `trigger`、`burial` 的 `oath`；
「also, you cannot Special Summon monsters for the rest of this turn, except …」是 `follow := some { next := .fx (.swear { … }) }`，前面还有「destroy it, and if you do, Special Summon …」这样的后半句的（弹丸曳光龙、「水晶机巧」怪兽）写在 `follow` 的 `vow`。
「If all monsters in your GY are Reptile」（毒蛇苏生）是 `GraveCond` 的 `only := true`，怪兽的起动效果的写在 `ignition` 的 `piles`。
「with 2100 ATK or DEF」（电子龙·次代星）是 `only := some (.stat 2100)`，「monsters that cannot be Normal Summoned/Set」（极超之龙辉巧）是 `only := some .special`，
「with a different name from the cards you control」（命运女郎呼召）是 `SummonFrom.fresh`。
只能用某个系列的卡的效果特殊召唤的怪兽（「龙辉巧」怪兽）：`MonsterSpec.only` 写系列名，那些卡的效果写 `calls := some "Drytron"`。

由代价决定大小的效果（`paid`、`PAID_DOES`）：代价和后面的句子分开读，效果里要填的数先写 0，`meter := some { of := …, times := …, per := …, plus := … }` 写怎么算：
「this card gains 1000 ATK for each」（爆炎集合体 地球之魂）是张数（`of` 不写），`times := 1000`；「gains ATK equal to the ATK that Tributed monster had on the field」（宝石骑士·红玉）是 `.atk`，
「original ATK」有的是 `.base`（刚鬼 固定眼镜蛇），有的是卡上写的 `.text`（城堡之门、弹射战士），照 ygopro 的脚本；「equal to the Tributed monster's Level on the field x 200」（暗黑俯冲轰炸机）是 `.level` 和 `times := 200`；
「1 card on the field for every 1000 original ATK」（电磁轨道炮）是 `per := 1000`；「equal to that number +1」（魔救之救碎）是 `plus := 1`；「equal to its Link Rating」（零日冲击波）是 `.link`。
「then target the same number of cards your opponent controls」（冰结界之龙 天枪龙、冰结界之龙 光枪龙、猞猁连接杀手、隐蔽射击）是 `.destroyCards`、`.bounceCards`，对象正好是那个数量。
「destroy all face-up monsters with DEF equal to or less than the ATK of the Tributed card」（摩门、爆裂龙息）是 `More.raze`。
「with the same Level that the Tributed monster had」「but with a different original name」这样和付出的怪兽比较的（异虫女王、电子人博士、苦涩的默札、燕贝、怒气土器）是 `meter` 的 `tie`；
「whose combined original ATK/DEF equals …」（魂之造型家）是 `total := true`。
代价是「up to 2」「up to 3」的写 `PickCost.most`，「any number of」的只写 `more := true`，从墓地除外的写 `grave := true`，丢弃手卡的写 `how := .discard`。

「……发动时」的更多条件（`Chaining`）：
「by paying their Life Points」（现金返还）是 `cue := some .lp`，「by detaching its own Xyz Material(s)」（纹章的记录）是 `.mats`，「that activates when a monster is Special Summoned」（燕返）是 `.landed`，
「during the Damage Step」（真剑胜负）是 `.inStep`，「in response to your monster's attack declaration targeting an opponent's monster」（纠错小松狮）是 `.clash`。
「that includes an effect that Special Summons a monster(s)」（珠泪哀歌族·鲁莎卡人鱼）是 `does := some .calls`，「that makes them discard a card(s)」（守墓的监视者）是 `.rakes`，「that negates the Summon OR the activation of a Spell/Trap Card」（失速倒转）是 `.denies`。
「that targets a "Runick" card(s) you control or a Set card(s) you control」（神碑之翼 穆宁）是 `aims := some (.ownOr …)`。
「while you control 2 or more face-up monsters with the same Level」（共同战线）是 `Control.paired`；「If this is the only Set card in your Spell & Trap Zone」（神之忠告）是 `Control.sets`，盖放着的这张卡自己也数，所以写不到 2 张。
无效之后的句子（`More.wreck`）：「destroy 1 other FIRE monster in your hand or face-up field」（炎王兽 甘尼许、炎王兽 哈奴曼）是 `hand := true` 和 `others := true`，「send 1 "Tearlaments" card from your hand or face-up field to the GY」是 `how := .send`，
「inflict damage … equal to the ATK of 1 "Vanquish Soul" monster you control」（征服斗魂 龙帝之枪）是 `how := .scorch`；「equal to the destroyed monster's ATK or DEF in the Graveyard (whichever is higher)」（我我我突击）是 `Next.burnTop`。
「When an opponent's Special Summoned monster declares an attack」（幻变骚灵·拖拽山妪）是 `.foeAttack false false .special`；「this card is targeted for an attack: you can … to negate the attack」（X-剑士 加拉哈德、魔轰神兽 鲁比拉达）是 `.targeted` 和 `.negateAttack`。
「Tribute this card from your hand or face-up field」（六花精 铁筷子）写两个效果，`QuickAbility.hand := true` 让它们合起来 1 回合 1 次。

两个对象处理方法不同的效果（`More.duo`，导入器里的 `duo(…)`）：
「Target 1 … and 1 …; destroy the first target, and if you do, … the second target」拆成两半。前一半写在 `Duo` 里：两边的对象 `fst`、`snd`（场上的卡 `on_field`，墓地的卡 `in_grave`），
怎么处理 `how`（「destroy」`.kill`，「banish」`.banish`，「shuffle … into the Deck」`.deck`，墓地的卡 `.graves`，「loses exactly 1000 ATK」`.lose 1000`）。后一半是后半句 `Follow`，对象写 `.second`。
两半之间的话决定 `did` 和 `wait`：「and if you do」是 `did := .gone`（除外墓地的卡是 `.banished`，回到卡组是 `.returned`，攻击力下降是 `.drained 1000`），「then」（死之魔术箱）再加 `wait := true`，「also」（生者之书-禁断的咒术-）没有条件。
`keep` 是脚本在结算时对前一半的对象再检查的条件，`seat` 是发动时对后一半的对象检查的（特殊召唤要有空位 `.call`，转移控制权 `.give`）；这两项卡的文本里没有写，要看脚本。
「destroy all three targets」、脚本要求全部还在的（毒蛇供物）是 `FieldFilter.whole := true`，不是 `Duo`。
后半句里选墓地的卡（「then you can add 1 Ritual Spell from your GY to your hand」）是 `More.salvage`；「then if you have 5 or more Reptile monsters with different names in your GY, you can Special Summon …」（溟界的蛇睡莲）的条件是 `Follow.piles`，`names := true` 是数不同的卡名。
连接重启（无效以后从墓地把 1 只连接怪兽特殊召唤）要在结算时选把它放在哪一格，模型还没有，写在 `NOT_YET` 里。

作为素材、作为代价送去墓地的场合（`USED_AS`、`bury_used`、`MADE_FX`）：
「If this card is sent to the GY as Synchro Material: …」「… as material for the Link Summon of a Cyberse monster」「… as Fusion Material for a Fusion Summon」写成 `Burial`，`how` 是 `.used [方法] 召唤的怪兽的条件`（「a Link-3 or higher FIRE Link Monster」是 `only := some (.links 3)`）。脚本用 `EVENT_BE_MATERIAL`：召唤成功的时候诱发，「When」也不会错过时点。
只有这一种效果的怪兽、只看场上的素材的，照旧写成 `TrigWhen.material`。
那只怪兽（脚本的 `GetReasonCard`）的攻击力变化写在 `MADE_FX` 里：`Grow.mat := true`；「target 1 monster on the field with less ATK than the Synchro Monster that used this card as material」（念力控轮人）是 `Send.than`，`once := true` 表示只在选对象的时候比较。
「sent to the GY to activate a WATER monster's effect」是 `.fee`，脚本看 `REASON_COST`、`re:IsActiveType(TYPE_MONSTER)` 和那张怪兽卡的属性。
「If this card is Special Summoned while you control a "Melodious" monster」（幻奏的音女 唐唐）的脚本要另外 1 只（`e:GetHandler()` 除外），条件写成 `TrigCond.mates`：自己场上有 2 只以上。
「for the rest of this turn, "Melodious" monsters you control cannot be destroyed by battle or card effects」（幻奏的音女 欧佩拉）对之后出场的怪兽也有效，是 `WardFor.field`。
「add 1 Level 5 Fiend monster or 1 "Chimera Fusion"」这样两种卡选一种的，后一种写在 `CardFilter.also`。

用效果把魔法·陷阱卡盖放（`LAY`、`LAY_GRAVE`、`LAY_ME`）：
「Set 1 "Fire Formation" Spell directly from your Deck」「Set 1 Spell/Trap from your hand」写成 `More.lay`，处理的时候才选；脚本都是发动时 `IsExistingMatchingCard`、处理时 `SelectMatchingCard` 再 `Duel.SSet`。
模型不限制魔法与陷阱区的格子数，所以脚本里的 `Duel.GetLocationCount(tp,LOCATION_SZONE)` 不写。
盖放的回合能不能发动写在 `SetHow`：「it can be activated this turn」是 `ready`（`EFFECT_TRAP_ACT_IN_SET_TURN`、`EFFECT_QP_ACT_IN_SET_TURN`），「it cannot be activated this turn」是 `lock`（`EFFECT_CANNOT_TRIGGER`），「but banish it when it leaves the field」是 `ban`。
「target 1 "Salamangreat" Spell/Trap in your GY; Set that target to your field」是 `Graves.lay`；墓地里「Set this card」是这张卡自己（`GraveFx.me`，在墓地诱发的是 `Graves.own`）。
「also, after that, Set this card face-down instead of sending it to the GY」写成 `resets := true`（脚本 `c:CancelToGrave()` 再 `Duel.ChangePosition(c,POS_FACEDOWN)`；废铁稻草人）。

第二批装备魔法（`equip_card`：一句一句地认）：
「Equip only to …」是装备对象的条件（`EQUIP_TO`、`EQUIP_WHO`）；「Equip only to a Normal Summoned/Set monster.」是 `Came.normal`。
「If it inflicts battle damage to your opponent: …」「When the equipped monster destroys a monster by battle and sends it to the Graveyard: …」是 `FieldWhen.worn`（`EQUIP_WHEN`），效果写在 `EQUIP_TRIG_DOES`。
「When this card is sent from the field to the GY: …」是 `leaveFx`（`EQUIP_LEAVE`）：「is destroyed by a card effect」是 `byFx`，「while equipped」是 `worn`，「You can pay 500 LP」「You can Tribute 1 monster」是 `cost`。
「target 1 monster in your opponent's GY; Special Summon it to your field in Attack Position, and equip it with this card.」是 `Effect.reborn`（`foe`）；「When this card leaves the field, destroy the equipped monster.」是 `Bond`，没有这一句的是 `Bond.loose`。
只有 1 个回合，到不了的句子不写：自己准备阶段支付基本分的维持、「3rd End Phase」、结束阶段回到卡组。

原本的攻击力：
「whose current ATK is different from its original ATK」是对象的条件 `gap := some .changed`（`AtkGap`；脚本 `not c:IsAttack(c:GetBaseAttack())`），「Destroy each monster whose ATK is higher than its original ATK.」是 `.up`，「with an original ATK or DEF of 0」是 `.zero`。
「inflict damage to your opponent equal to the difference between its original ATK and current ATK, and if you do, this card gains ATK equal to the damage inflicted.」是接着处理的 `Next.gapBurn`（No.33 先史遗产-超兵器 气能）。
召唤的时候决定的数值写在 `matMade`、召唤规则的 `made`（`ProcMade`）：「This card's ATK/DEF become …」是 `.both`，「The original ATK/DEF of this card become …」是 `.base`；
「the combined original ATK of the 2 materials」「the total original ATK of the materials」是 `.atk`，「twice the original ATK of 1 monster that you Tributed」是 `.twice`，「the number of monsters banished for its Special Summon x 500」是 `.each 500`；「banishing all LIGHT Machine monsters from your field and GY」的「all」是代价的 `whole := true`。
「You can Normal Summon this card without Tributing.」「its original ATK becomes 1900」是 `freeSummon` 和 `madeStat`；「You can Normal Summon this card with 1 Tribute. If you do, it becomes Level 5 and its original ATK and DEF are halved.」是 `oneTribute` 的 `level`、`made`。
「switch the original ATK of those targets」是两个对象的处理方法 `Kick.barter`，「the ATK of the first target becomes equal to the original ATK of the second target」是 `.mimic`。
「If this face-down Defense Position card is destroyed and sent to the GY」是 `burial` 的 `down := true`，「switch its original ATK/DEF」是 `RiseMade.swap`，「its original ATK/DEF become halved」是 `.half`。
要用这张卡的效果才能特殊召唤的怪兽（`ONLY_WITH_RE`，幻影之骑士），把它特殊召唤的效果也要写 `calls`（`own_calls`，黑炎之骑士）。

放回卡组最上面：
「place that target on the top of the Deck」「return that target to the bottom of the Deck」「shuffle that target into the Deck」是 `bounce`、`bounceCards`、`graves` 的去处（`Home`、`GraveTo`）；洗切和放在最下面在模型里一样（以后抽不到）。
「place 1 "X" monster from your Deck on top of your Deck」是 `.more (.load …)`（`LOAD`）；脚本里要求卡组有 2 张以上的（穿孔虫、机巧蛙-磐盾多迩具久）写 `two := true`。「Look at the top 3 cards of your Deck, then return them to the top of the Deck in any order.」是 `.more (.sort 3)`（`SORT_TOP`），有几张看几张的眼球大王是 `.sort 5`。
「if "Necrovalley" is on the field, you can add that Trap to your hand instead」是两种处理选一种的 `.more (.either …)`，后一种带有条件 `ifs`。
「Return that monster to the hand.」（和它战斗的怪兽，`FOE_ANY`、`FOE_THERE`）是 `foeDo (.back …)`，连自己一起回去的写 `true`；「return the card to the top of your opponent's Deck」「Special Summon that target to your field in Defense Position」（战斗破坏的那只怪兽）是对方墓地的 `foe := true`。
「destroys an opponent's Defense Position monster by battle」是条件 `.beat [.defense, .faceDown]`，「If this Defense Position card battled a monster」（传说的柔术家）是 `.braced`。
「If this card in your possession is destroyed by an opponent's card and sent to your GY: Shuffle this card into the Deck.」是 `burial` 的 `own`，写自己的卡名：处理的就是这张卡。
有别的效果的仪式怪兽（天界王 志那都、铠龙之圣骑士、邪遗式的 2 只）和效果怪兽一样逐句判断，「You can Ritual Summon this card with …」这一句是 `RITUAL_REMINDER`。

仪式召唤（`rite`、`RITUAL_TEMPLATES`）：
「This card is used to Ritual Summon …」这一句决定选哪些仪式怪兽，后面的句子决定素材（`rite_mats`）：「banish … from your GY」「shuffle … from your Graveyard into the Deck」「send … from your Deck to the GY」是 `Rite.melt` 里别的地方的素材，「from your hand or GY」「from your Deck」是仪式怪兽在哪里（`Rite.srcs`）；「total Levels equal the Level」「exactly equal」是正好相同（`exact`），「equal or exceed」是以上。
素材每一只的条件（超战士的萌芽：光属性、暗属性各 1 只）是 `Rite.each`；「pay Life Points equal to the Level of the Ritual Summoned monster x 500」（遗式的写魂镜）是 `Rite.toll`。
「Must be Ritual Summoned, without using "Nekroz of Brionac"」「without using any Level 7 monsters」写进仪式怪兽的 `riteNot`（`must_rite`）：别的仪式怪兽不写这一句。
「shuffle this card from the GY into the Deck, then …」（遗式的仪水镜）「shuffle this card into the Deck; …」（世界不灭）是墓地的效果，这张卡不除外、回到卡组（`GraveFx.home`）。
「1 "X" Ritual Monster or "X" Ritual Spell」是 `sort := .rite`；卡名后面的种类（魔法、陷阱）由 `name_filter` 补上，不写的话只认怪兽。
「You can only activate 1 "X" per turn」的卡在墓地还有别的效果时，发动被无效也不算（`Card.refunds`）。

别的怪兽给的贯穿（`drill_of`、`DRILL_RE`、`DRILL_ME`）：
「If your "X" monster attacks a Defense Position monster, inflict piercing battle damage」（X 可以是系列、种族、属性、仪式怪兽、同调怪兽）是 `Shield`，保护的内容是 `Ward.drill`；「inflict double piercing battle damage」再加上 `Ward.double`。
「While you control another Insect monster」「While you have no cards in your hand」写进 `Shield.whens`；「If this card that was Special Summoned from the GY attacks …」是 `FluxWhen.born .grave`。
堕天使 埃地·阿拉耶的「If this card is Special Summoned from the Graveyard, it gains this effect. ● If this card attacks …」、白森林的魔狼 森厄狼一句话里写了攻击力和贯穿，由 `DRILL_SAME` 换成上面的写法。
「if it attacks a Defense Position monster this turn, inflict piercing battle damage」（`DRILL_IT`，前面是「target 1 face-up monster you control」）是这回合的 `Effect.ward`；武神器-尾羽张、娱乐伙伴 尖刺鹰的脚本不让选已经有贯穿的怪兽，记为 `WardFor.one` 的 `blunt`。
攻击宣言时的诱发效果（枪兵恶魔、机皇兵 神智一型）是 `FieldWhen.declares`：枪兵恶魔的贯穿按脚本到回合结束，机皇兵 神智一型的只有那次战斗。
「You can make your opponent send 1 monster they control to the GY (their choice)」（电子化天使-荼吉尼-）是 `.foeSend`：结算时由对方选，不取对象。

不从手卡的召唤规则的特殊召唤（`far_of`、`with_far`，记为 `MonsterSpec.far`：从哪里 `src`、怎么特殊召唤 `proc`）：
「You can Special Summon this card (from your hand or Deck) by sending 1 face-up … and 1 face-up … monster you control to the GY」（凭依装着、凭依觉醒）：手卡的写进 `proc`，卡组的写进 `far`，两个只有拿卡的地方不同。
「(from your hand or GY) by banishing 3 "Infernoid" monsters from your hand or GY」（狱火机）也一样；「while the total Levels and Ranks of all Effect Monsters you control are 8 or lower」是 `StatSum.stars`。光脉冲星龙从手卡和从墓地的代价不一样，两个分开写。
「Must first be Special Summoned (from your Extra Deck) by banishing the above cards you control」「by shuffling the above cards you control into the Deck」「by sending the above cards you control to the GY」是接触融合（`CONTACT_RE`、`contact_of`）：`far.src` 是 `.extra`，代价按素材的写法一张一张地选，回到卡组的是 `PickHow.deck`。
「(You do not use "Polymerization".)」不用另外写。
「If this card Special Summoned by its effect attacks a Defense Position monster」（凭依装着的贯穿伤害）是 `FluxWhen.proc`；「When this card is Special Summoned by its effect」（凭依觉醒）是只在召唤规则的特殊召唤成功时诱发的 `SpHow.proc`。
「(Flip effects are not activated.)」（VW-强击虎）是 `PosMap.quiet`；「change that attack target's battle position」（VWXYZ-神龙强击炮）是 `PosMap.struck`；「except "Void" cards」（狱火机·莉莉丝）是 `Sweep.spare`。
「return 1 card your opponent controls to the hand」「inflict damage to your opponent equal to the original ATK of 1 monster they control (your choice)」（凭依觉醒）不取对象，结算时选，是 `More.wreck` 的 `Touch.back`、`Touch.singe`。

攻击宣言时诱发的怪兽效果（`with_watch`，时点是 `FieldWhen.attacks`）：
「When this card declares an attack: …」没有「You can」的是必发（勇气机关车 勇敢噗噗、毛绒动物·狮子、漆黑之朱姆沃尔特）。
「while "Necrovalley" is on the field」（守墓的暗杀者）是 `TrigCond.place`，「if the ATK of the attack target is higher than this card」（漆黑之朱姆沃尔特）是 `TrigCond.outgunned`，写在 `Watch.cond`。
「until the end of the Damage Step」「until the end of the Battle Phase」是 `Until.damage`、`Until.battle`，写在 `Grow`、`Pump`、`SetStat` 的 `till`；别的卡的「until the end of this turn」照旧不写。
「Its ATK becomes half its original ATK」是 `SetVal.origHalf`，「becomes equal to this face-up card's current ATK」是 `SetVal.rival`，「switch the current ATK and DEF」是交换。
「becomes the combined original ATK of the materials used for its Fusion Summon」（邪心英雄 暗黑地魔）是 `ProcMade.baseAtk`，只改原本攻击力。
「You can only use 1 "Edge Imp Chain" effect per turn, and only once that turn.」是 `Watch.share`，和「sent from the hand or field to the GY」的效果记在一起。
「Once per Battle Phase, if this card was Normal Summoned this turn (except during the Damage Step)」（高速战士）是诱发即时效果的 `step`、`normal`；「During your Battle Step, if this card battles (Quick Effect)」（灵魂龙）是 `myTurn`、`fight`。
「Cannot attack unless you control another "Performapal" card.」（娱乐伙伴 槌子巨象）是 `AtkNeed.hold`。

对方怪兽攻击宣言时的效果（时点是 `FieldWhen.foeAttack`，陷阱是 `Trigger.attack`）：
「When a monster declares an attack」（No.39 希望皇 霍普）双方的都算，「When an opponent's monster declares an attack」只算对方的，「that was Tribute Summoned」（牲祭怀抱的爆弹）是 `Trigger.attack` 的 `f`，里面写 `MonsterFilter.raised`；「on your Normal Monster」（正义雷破）是被攻击的怪兽的条件，用 `Trigger.targeted`。
「If this card is targeted for an attack, while it has no material: Destroy this card.」是第二个看别的卡的效果 `MonsterSpec.also`，条件 `TrigCond.bare`。
「You can discard this card」「You can send this card from your hand to the GY」加上场上的时点（栗子圆、武神器-五百箇、武神器-真经津）是在手卡诱发的效果 `MonsterSpec.palm`（`with_palm`），代价写成这张卡的卡名；红莲镜要取对象，照旧是手坑 `handTrap`。
「You can Tribute 1 Level 1 monster; Special Summon this card」（连接栗子球，在墓地）是 `GraveFx.me`。
「for that battle, monsters cannot be destroyed by battle, also you take no battle damage」（海晶少女 石狗公）是 `Fight.truce`。
「Destroy all monsters on the field, except Attack Position Normal Monsters」（正义雷破）是 `Sweep.keep`；「inflict damage to your opponent equal to the attacking monster's DEF」（波动障壁）是 `Smite.dfn`，「and if you do」「Then」是 `Follow`。

战斗伤害的变化（都是 `Toll`，数值的种类是 `TollHow`；怪兽自己的、给别的怪兽的写在保护 `Ward.toll` 里，魔法·陷阱卡的是 `Aura.toll`，这回合的是 `Relief.turn`，只在这次战斗的是 `Relief.now`）：
「Your opponent takes any battle damage you would have taken from battles involving this card instead.」（亚马逊剑士）、「your opponent takes the Battle Damage you would have taken from this battle」（次元壁）是 `mirror`，`mine` 为真；「You take any battle damage your opponent would have taken」（拒绝棉羊）也是 `mirror`，`foe` 为真。
「Double any battle damage your opponent takes when they attack this monster.」（阿兹特克石像）、「double any Battle Damage to the controller of the attacking monster」（断层地带）、「inflicts by attacking your opponent's Life Points directly is doubled」（军队食人鱼）是 `twice`，哪些战斗算写在 `TollOn` 里；「this card inflicts」「your "Azamina" monsters … inflicts」是 `deals`。
「is halved」（半伤不破、威风妖怪音波、No.72、No.73）是 `half`；「when it does so using this effect」（No.28、假面英雄 暗鬼）是 `leap`：对方场上有怪兽、只靠这一个效果直接攻击时才有。
「the battle damage inflicted to your opponent is the original ATK of this card」（潜艇机人、音速射手）是 `orig`；「becomes 1000」（心眼之矛、心眼之祭殿）是 `fixed`；「becomes 0」（天空的圣域、绿洲的使者）是 `zero`。
「If you control no other monsters, this card can attack directly」是 `DirectCond.alone`，「If there are no cards in your opponent's Spell & Trap Zone」是 `DirectCond.foeBare`（不算场地区域）。
「during the Battle Step, if your "Battlin' Boxer" monster battles an opponent's monster」（No.105）是 `QuickAbility.boxing`，处理是 `FoeDo.duel`。

伤害步骤里发动的效果（`BRAWL_WHEN`、`BRAWL_DOES`）：时点是 `.brawl { … }`（`Brawl`），效果是 `.setStat { who := .fight { … }, … }`（`Fight`）。
「During the Damage Step, when your "Blackwing" monster battles (Quick Effect): You can send this card from your hand to the GY; that monster gains 1400 ATK until the end of this turn.」
（黑羽-月影之卡鲁特）是 `.brawl { late := false, f := some { series := some "Blackwing" }, foe := false }` 和 `gain := some (.flat 1400)`；
「battles an opponent's monster」不写 `foe := false`（直接攻击不行），「during damage calculation」不写 `late := false`，「during that damage calculation only」是 `brief := true`；
「gains ATK equal to the ATK of the opponent's monster it is battling」是 `gain := some .foe`（欧尼斯特），自己的原本攻击力是 `.orig`（淘气仙星·卡罗贝恩），双方基本分的差是 `.lpGap`（九十九斩）；
「monsters you control cannot be destroyed by this battle」是 `safe := true`（护盾战士、守卫竹篱、黑羽-苍天之捷特）；自己不受战斗伤害的命运英雄 炸药人、救援隔行人要「自己要受到战斗伤害」（`hurt := true`）。
场上的怪兽的「Once per battle」是 `perBattle := true`，「if this card battles」是 `fight := some true`（注射天使 莉莉、熔岩谷炎人、魔轰神 亚申维尔）。
欧尼斯特的「You can return this face-up card from the field to the hand.」是 `.bounce { me := true, … }`；
「You can only use 1 "Trickstar Corobane" effect per turn, and only once that turn」是 `share := true`。
九十九斩是 `timing := some (.brawl { …, atk := some true, weaker := true })`，双方基本分相同的话不能发动（`ifLP := some (.gap 1)`）。

变成里侧守备表示的效果记为 `.toFaceDown { … }`（`Hide`，模板的共同部分是 `HIDE_WHO`、`HIDE_TO`）：
「Target 1 Warrior or Spellcaster monster on the field; change that target to face-down Defense Position.」（迎击准备）只写条件 `f`；
「Change all face-up "Wind-Up" monsters you control to face-down Defense Position.」（传说的发条）是 `who := .all true false`，「except this card」（法尔科异虫）是条件里的 `others := true`；
召唤成功时的「Change that monster(s) to …」（无底的落穴）是 `who := .fresh`，和这张卡战斗过的怪兽（滚滚球）是 `who := .foe`；
「change that Special Summoned monster(s) to face-down Defense Position」（入魔梦魇骑士）也是 `who := .fresh`；「You can change the monster that destroyed it to face-down Defense Position」（鬼计雪女）是 `who := .foe`；「You can change that opponent's monster to face-down Defense Position」（鬼计霜精）是 `who := .attacker`；
「target 2 face-up monsters on the field; change them to face-down Defense Position」（月全食之书）、「You can target 1 face-up monster on each field; change them to …」（活回忆之羽衣精）是 `.duo { how := .hide, … }`；
「Change as many monsters on the field as possible to face-down Defense Position, then, if either player controls a face-up monster(s), they must send all face-up monsters they control to the GY.」（魔炮战机 达磨羯磨）的后半句是 `Did.veiled` 和 `Sweep.rule`；
「flip it face-up, then destroy it if its DEF is 2000 or less, or return it face-down if its DEF is more than 2000」（蓄积硫酸的落穴）是 `PosMap.acid := some 2000`；停战协定的「Flip monsters' effects are not activated at this time」是 `PosMap.quiet`；翻脸不认人的「whose current Level is different from its original Level」是 `Control.shifted`。
「Monsters changed to face-down Defense Position by this effect cannot change their battle positions.」是 `stuck := true`。
里侧守备表示的特殊召唤（`SUM_POS`）：「in face-down Defense Position」（死亡仓鼠、迅捷大仓鼠）是 `down := true` 加上守备表示 `some .defense`；
「in Attack Position or face-down Defense Position」（怒怒怒魔女）只写 `down := true`；「in face-up or face-down Defense Position」（影灵之翼 文蒂）是表示形式 `some .faceDown`。
从墓地、除外的卡特殊召唤的是 `.reborn … (down := true)`（影依猎鹰、过早的归还），把自己这样特殊召唤的是 `down := true`（魔神童、魔轰神兽 珀伽拉索斯、鬼计亡灵）。
「When a face-up monster you control is flipped face-down, if you control no face-up monsters: You can Special Summon this card from your hand in Defense Position.」
（地中族邪界兽）是 `.hid true`。
反转怪兽和「反转过」的更多写法：
「FLIP: If this card is flipped face-up by an opponent's monster's attack, inflict damage to your opponent equal to half the attacking monster's ATK.」（异虫贵族）是 `FoeDo.sting` 加上条件 `TrigCond.hidden`；
「After this card has been flipped face-up, when it is destroyed by battle and sent to the Graveyard」（电池人-纽扣型）、「When this card is sent from the field to the Graveyard after being flipped face-up」（子型企鹅）是 `Burial.sprung`；
「is sent to the Graveyard, except by battle」（薰风隼）是 `how := .offBattle`；
「then, if it is your opponent's Battle Phase, end the Battle Phase」（廷达魔三角之天使）是 `Follow` 的 `Did.raided`；
「or when a "Ghostrick" monster you control is targeted for an attack」（鬼计南瓜灯）是 `FieldWhen.foeAttack` 的 `aim`；
「Inflict 100 damage to your opponent for each Set card on the field」（鬼计狼人）是 `Tally.sets`；
「If the equipped monster attacks a face-down Defense Position monster, it gains 1500 ATK during damage calculation only.」（破坏城壁的大枪）是 `Clash.down`；
「with ATK less than or equal to that destroyed monster」（布局上钩拳）是 `SummonFrom.under`。
「Target 1 Trap Card on the field; destroy that target. (If the target is Set, reveal it, and destroy it if it is a Trap Card. Otherwise, return it to its original position.)」
（红衣忍者；青衣忍者、陷阱大师、猎卡死神、魔法除去也是这一类，`PEEK`）是对象的条件 `card` 加上 `peek := true`；旧的写法「Destroy 2 monsters on the field.」「Return 2 Spell or Trap Cards on the field to their owners' hands.」的脚本要两个对象都还在场上才处理（食使徒虫、龙卷鸟），是 `whole := true`。
青衣忍者的脚本也能选灵摆区域的卡（它们当作魔法卡），模型也一样；红衣忍者的脚本不能选盖放在场地区域的卡（`noField := true`）。
结束阶段给与对方伤害的暗次元的战士，灵摆效果还没有收录的魔装战士 龙夜，没有收录。

从手卡、场上、卡组里选卡的代价记为 `.pick { … }`（`PickCost`），魔法、陷阱、把自己特殊召唤的效果都可以用：
「Send 1 "Orcust" or "World Legacy" monster from your hand or face-up field to the GY」（自奏圣乐的主音）是 `hand := true, field := true`；
「from your hand or Deck」（真红眼看破）是 `hand := true, deck := true`；只写「from your Deck」的（投石攻击、侵略的手段）是 `deck := true`；
「send a total of 2 "Fire Fist" / "Fire Formation" cards」（杀炎星-牛逵）是 `n := 2`；没有写「face-up」的（暗之增产工厂）再加 `down := true`，里侧表示的也可以。
怎么处理是 `how`：默认送去墓地，「Banish 1 Level 7 monster」（七星宝刀）是 `.banish`，「reveal 1 Ritual Monster in your hand」（书灵师·炽火）是 `.reveal`。
起动效果的代价也用这个写法（`IgnCost.pick`）：「You can send 1 face-up Continuous Spell Card you control to the Graveyard」（重力击龙）是 `field := true`、`f` 的种类是永续魔法，
「You can send 1 face-up "Umi" you control to the GY」（海龙-泰达路斯）的 `f` 是卡名，「You can send 1 card from your hand or field to the GY」（节式阳极雷火沸动机）是 `hand := true, field := true, down := true`，
「You can reveal 1 "Spellbook" Spell Card in your hand」（魔导弓士 拉穆尔）是 `how := .reveal`。
「You can banish this card and 1 face-up Machine monster you control」（劫持翼龙）是 `.pair 条件 true`；「You can Tribute this card and 1 face-up Insect monster, except "Bee List Soldier"」（小蜜蜂）是 `.pair 条件`。
起动效果的条件是 `ifs`：「If you control another "Six Samurai" monster」（六武众的先导）、「If your opponent controls a monster with 2800 or more ATK」（灰灭都的先驱）、「If you control no other monsters」（落单佣兵部队）；
「If you control at least 2 other Cyberse monsters and have no cards in your hand」（滑动触控王冠人）里的手卡条件是 `noHand := true`，「if this card was Normal or Special Summoned this turn」（急袭猛禽-驱逐伯劳）是 `risen := true`。
和这张卡的攻击力比较的对象是 `.vs { f, kill := true, than := some … }`：「target 1 face-up monster on the field with higher ATK than this face-up card」（流浪勇者 弗里德）是 `more := true`，
「with DEF less than or equal to this card's ATK」（魔轰神 加尔巴斯）是 `stat := .dfn, eq := true`，「target 1 monster on the field with original ATK less than the ATK of this card」（元素英雄 雷霆巨人）是 `stat := .base`。

以墓地的几张卡为对象的效果是 `.graves { fs := [(条件, 张数), …], side, to, up, all, differ }`：「Target 5 monsters in your GY; shuffle all 5 into the Deck」（贪欲之壶）是 `fs := [({}, 5)], to := .deck, all := true`，
`all` 的意思是 5 张都还在墓地才处理（脚本里是对象数量不对就 `return`）；之后的「then draw 2 cards」是 `follow` 的 `did := .returned`，`deck := 2` 是发动时卡组里要有的张数（必发的炎帝近卫兵不看这个）。
「Target 2 cards in the GY(s)」（转生的预言）是 `side := none`，「in your opponent's GY」（愚蠢的转生）是 `side := some .opp`；「Target up to 2 … with different names」（石油采掘）是 `up := true, differ := true`；
「1 "HERO" monster and 1 "Change" Quick-Play Spell Card」（假面充能）是两种卡各 1 张。加入手卡是默认的 `to := .hand`，除外是 `to := .banish`。
旧写法「Add 2 LIGHT monsters from your Graveyard to your Deck and shuffle it.」（希望之光）、「Return up to 3 "Volcanic" Monster Cards from your Graveyard to your Deck.」（火山充能）也是取对象的（看脚本的 `EFFECT_FLAG_CARD_TARGET`）。
薰风的旋风的 `seek` 是发动时卡组里就要有的卡，`room := true` 是发动时要有空的怪兽区。

从手卡发动的效果把墓地的卡拿回来、特殊召唤的（先史遗产 水晶头骨、新宇宙引导者、新帝王翔风龙），每发动一次用掉 1 次 `Player.effectsLeft`（`Card.fee`），没有次数限制的（新宇宙引导者）也可以。
脚本比卡文多一个条件的两张没有收录（`NOT_YET`）：入魔巨偶虫处理时再看一次对象的等级和属性，炎之魔精 伊格尼斯在解放之前墓地就要有炎属性怪兽。

把自己特殊召唤的效果多认了几种条件：「If all monsters you control are Rock-Type monsters (min. 1)」（岩石番兵）、「If you control no monsters, or if all monsters you control are Dinosaur monsters」（涂鸦兽-剑龙）、
「If you control a Fiend Tuner」（咒炎王 爆咒）；代价多认了「Tribute 1 Level 2 or lower monster」（喷气战士）、「banish 3 "Spellbook" Spell Cards from your Graveyard」（魔导鬼士 迪亚勒）。
场上的怪兽的「Level N or lower」要写成 `minLevel := 1, maxLevel := N`：超量怪兽、连接怪兽没有等级，不满足。
每次都直接处理、不进连锁的（魔法吸收、暗黑之咒缚），看抽卡、除外、效果伤害的，除了把自己特殊召唤的以外要付代价的，以召唤出来的那些怪兽为对象的还没有收录。
束缚的永续陷阱写着「When that monster is destroyed, destroy this card.」（六芒星之咒缚）的记为 `staysOnLeave := true`：
它的怪兽被除外、回到手卡、被解放、作为素材离场的话，它不连着怪兽留在场上；「When it leaves the field, destroy this card.」
（暗之咒缚）照样送去墓地。
文本和通常魔法的模板一样的通常陷阱（援军的「Target 1 face-up monster on the field; it gains 500 ATK until the end of this
turn.」、强欲之瓶的「Draw 1 card.」、神之桎梏 格莱普尼尔）记为时点 `.free` 的陷阱卡，开头的「If you control …: 」也一样去掉、
记为 `ifControl`（魔弹-亡命之徒）。
「Target 1 face-up monster on the field; it gains 700 ATK until the end of this turn.」（突进）这样以场上 1 只表侧表示怪兽为对象
加减攻击力的魔法陷阱卡记为 `.pump { n := 700 }`（`Pump`；模型只有一个回合，「直到回合结束时」和一直一样，怪兽变成里侧表示的话
加减的攻击力就没有了）：「you control」是 `side := some .mine`（鼓舞），喷水引擎的「Fish, Sea Serpent, or Aqua-Type monster」
只能选这些种族，「gains 400 ATK/DEF」守备力也上升（`dfn := true`，盾矛），「Target 1 attacking monster; that target loses 700 ATK」
是 `attacking := true, up := false`（弱体化之假面：只能以攻击的怪兽为对象），「Discard 1 card, then target」是代价 `.discard 1`（能量提升）。
「Discard 1 Level 8 monster; 」「Send 1 card from your hand to the GY; 」这样从手卡支付的代价，后面剩下的部分是没有代价的
魔法卡的模板的话收录，代价记为 `.discard 张数 条件`（从手卡送去墓地和丢弃一样处理）：抵价购物是
`.discard 1 { minLevel := 8, maxLevel := 8 }`（「Level 8」就是正好 8 星），命运抽卡是「命运英雄」卡，闪电旋涡、电脑网挖矿是
任意 1 张手卡。条件表示不了的不收录（调和的宝札的「Dragon Tuner with 1000 or less ATK」）。
「Tribute 1 Reptile monster; 」这样解放自己场上的怪兽作为代价的（超进化药、突然进化，高等抽卡的「Tribute 1 face-up
Level 8 or higher monster you control; 」），后面剩下的部分是没有对象的抽卡、特殊召唤、检索、回复基本分的话收录，
代价记为 `.tribute 只数 条件`：没写「face-up」的话里侧表示的怪兽也可以解放（`faceDown := true`；和 ygopro 一样，
里侧表示的怪兽也看种族、属性）。火灵术-「红」的「inflict damage to your opponent equal to that monster's original ATK」
记为 `.tribute 1 { attrs := [.fire], faceDown := true } true`：伤害是解放的怪兽原本的攻击力。后面的效果有对象的不收录。
「Target 1 monster your opponent controls; take control of it until the End Phase.」（心变）这样以对方场上的怪兽为对象
得到控制权的魔法卡记为 `.control 条件`：没写「face-up」的话里侧表示的怪兽也可以作为对象（`faceDown := true`）。洗脑的
「Pay 800 LP, then target 1 face-up monster your opponent controls that can be Normal Summoned/Set; …」记为
`.control {} true`（只能以不是额外卡组的怪兽为对象），代价是 `.payLP 800`。反转效果的「FLIP: Target 1 Fiend monster your
opponent controls; take control of that target until the End Phase.」（恶魔驯服者）和旧的写法「FLIP: Take control of 1 face-up
Dragon-Type monster on your opponent's side of the field until the end of the End Phase.」（龙骑手、幻惑之大花草）记为
`TrigEffect.control 条件`，只能以表侧表示的怪兽为对象（ygopro 的脚本也是）。「until the End Phase」在建模的回合之外，
这一回合里控制权不会回去。结算时自己的主要怪兽区放不下的话那只怪兽被破坏（ygopro 的 `get_control`）。
「Special Summon 4 "Sheep Tokens" (Beast/EARTH/Level 1/ATK 0/DEF 0) in Defense Position.」（替罪羊）这样把衍生物守备表示特殊召唤的记为 `.tokens { name, level, atk, dfn, race, attr } 只数`，「to your opponent's (side of the) field」（竹头木屑）后面再加 `true`。衍生物的能力值要和 `tokens` 里同名的衍生物一样，名字用卡的中文文本里的「羊衍生物」（也是 ygopro 数据库里的名字）；「They cannot be Tributed for a Tribute Summon.」记为 `noTribute := true`。攻击表示或者不指定表示形式的不收录（这回合能攻击）。竹头木屑旧的写法「Tribute 1 Plant-Type monster.」（句号）和分号的一样是代价（ygopro 的脚本里是 `SetCost`）。「You cannot Summon other monsters the turn you activate this card (but you can Normal Set).」（替罪羊、迷途的羔羊）记为 `oath := { noSpecial := true, spSelf := true, noSummon := true }`：这回合不能通常召唤（表侧）、反转召唤，这张卡的效果以外不能特殊召唤，已经做过的话不能发动；盖放不受限制。
开头的「If you control "Dark Magician": 」（自己场上有「黑魔术师」存在的场合才能发动）去掉之后剩下的部分符合模板的话收录，
记为 `ifControl := some 条件`：引号后面没有「monster」的是卡名（千把刀、黑·魔·导、深红狱防术），有「monster」的是系列
（我我我电击的「If you control a "Gagaga" monster: 」、地缚旋风、黑·魔·导·爆·裂·破），也可以是种族（难以接受的结果的
「If you control a Spellcaster monster: 」）；要有表侧表示的、满足条件的怪兽才能发动。按系列（字段）选怪兽的（E-紧急呼唤的「Add 1 "Elemental HERO" monster from your Deck to your hand.」、
宝石犰狳的「When this card is Normal Summoned: You can add 1 "Gem-Knight" monster from your Deck to your hand.」、
守墓的侦察者的「FLIP: Special Summon 1 "Gravekeeper's" monster with 1500 or less ATK from your Deck.」）记为 `series := some "Gem-Knight"`，
引号里的名字必须是数据里的系列名（`archetypes`），卡属于哪些系列记在卡上：`series := ["Gem-", "Gem-Knight"]`，
魔法陷阱卡也一样（卡通目录是 `series := ["Toon"]`）。选的不只是怪兽的，按名词记卡的种类 `sort`：
「card」是 `.any`（卡通目录的「Add 1 "Toon" card from your Deck to your hand.」，魔法陷阱卡也能选）、
「Spell/Trap」是 `.spellTrap`（虹之桥梁的「Add 1 "Crystal" Spell/Trap …」）、
「Trap」「Normal Trap」「Continuous Trap」「Counter Trap」是 `.trap none`、`.trap (some .normal)`……、
「Spell」「Equip Spell」「Field Spell」……是 `.spell none`、`.spell (some .equip)`、`.spell (some .field)`
（名工 虎铁的「FLIP: Add 1 Equip Spell from your Deck to your hand.」、惑星探查车的「You can Tribute this card; add 1 Field Spell …」）。
种族、属性、等级这些怪兽的条件只和「monster」一起出现时才收录。
末尾的「, except "Celtic Guardian", …, or "The Reliable Guardian"」记为 `except := ["精灵剑士", …]`（卡名换成中文），
引号里的名字必须是数据里的卡名（子狸 当当的「FLIP: Special Summon 1 Level 2 Beast-Type monster from your Deck, except "Baby Raccoon Tantan".」）。
数据里按「1 张陷阱卡」检索的卡都还有别的效果，所以按陷阱卡的种类选卡的卡还没有收录进来。
魔法陷阱卡末尾的「You can only activate 1 "<这张卡的英文名>" per turn.」（这个卡名的卡 1 回合只能发动 1 张）
去掉之后，剩下的部分符合模板的话收录，记为 `once := true`（篝火的「Add 1 Level 4 or lower Pyro monster from your Deck to your hand.
You can only activate 1 "Bonfire" per turn.」）；发动时记下卡名，这回合不能再发动同名卡。
效果怪兽末尾的「You can only use this effect of "<这张卡的英文名>" once per turn.」也一样先去掉再匹配模板，
诱发效果记为 `once := true`，起动效果、诱发即时效果记为 `nameOnce := true`（光子蜥蜴的「You can Tribute this card;
add 1 Level 4 or lower "Photon" monster from your Deck to your hand. You can only use this effect of "Photon Lizard" once per turn.」）；
手坑和只有贯穿、直接攻击这些能力的怪兽带着这一句的不收录。
额外卡组的怪兽（融合、同调、超量、连接怪兽，不含灵摆怪兽）的效果文本第一行是素材，符合下面的写法才收录，记为 `extra := some …`：
融合怪兽是用「 + 」连起来的卡名或者「n 只……怪兽」，每个素材一个条件（青眼究极龙的「"Blue-Eyes White Dragon" + "Blue-Eyes White Dragon" + "Blue-Eyes White Dragon"」、
宝石骑士·仿钻的「1 "Gem-Knight" monster + 1 Rock monster」、炼装勇士·精金超人的「1 "Metalfoes" monster + 1 monster with 2500 or less ATK」、
无之毕竟的「2 Normal Monsters」），记为 `.fusion [条件, …]`；同调怪兽是「1 Tuner + 1 or more non-Tuner monsters」这样的写法
（旋风之沃泰克斯的「1 Tuner + 1 or more non-Tuner Winged Beast-Type monsters」），记为 `.synchro 调整的条件 调整以外的怪兽的条件 是否可以多只`；
超量怪兽是「2 Level 4 monsters」，记为 `.xyz 阶级 等级 只数 是否可以更多 条件`；连接怪兽是「2+ monsters」，
记为 `.link 连接标记的方向 只数 是否可以更多 条件`（连接标记的方向是数据里的连接箭头 `linkArrows`，比如 LAN喙嘴龙是 `[.bottomLeft, .bottomRight]`，连接标记的数量就是方向的个数；统计里写成「LINK-2（↙↘）」）。素材的条件只能是属性、种族、系列、卡名、
攻击力 / 守备力的上限和「通常怪兽」。第二行以后是效果，和主卡组的效果怪兽一样要符合模板；没有效果的怪兽（类型里没有「Effect」）
第二行以后必须是空的。超量怪兽和连接怪兽没有等级，记为 `level := 0`，连接怪兽的守备力记为 0。
超量怪兽的效果的代价是「detach 1 material from this card」（把这张卡 1 个超量素材取除）的，起动效果记为 `cost := .detach 1`
（手甲射手的「You can detach 1 Xyz Material from this card, then target 1 monster your opponent controls; destroy it.」，
没有「1 回合 1 次」也收录），诱发即时效果也一样（龙卷龙的「Once per turn (Quick Effect): You can detach 1 material
from this card, then target 1 Spell/Trap on the field; destroy it.」）；取除之后的效果还是要符合模板（给与伤害、抽卡、检索、
从卡组特殊召唤、破坏对象，无效魔法陷阱卡的发动）。统计里这些卡也列在起动效果、诱发即时效果的表里。
类型里有「Tuner」的怪兽（调整）都标上 `tuner := true`。

素材后面的「You can also Xyz Summon this card by using a Rank 5 or 6 Xyz Monster you control as material. (Transfer its materials to this card.)」（迅雷之骑士 盖亚龙骑士）
由 `OVER_RE` 读，记为 `over := some { f := … }`（`Over`）；「Once per turn, …」（十二兽 牛犄、十二兽 龙枪、旋坏之贯破黄蜂巢、阿尔戈☆群星-勇骏之阿里翁）是 `once := true`；
「Cannot be used as material for an Xyz Summon the turn it is Xyz Summoned.」（旋坏之贯破黄蜂巢）是素材的限制 `fresh := true`。
升阶的效果（`RANK_UP`、`RANK_UP_ME`）记为 `.fromExtra f { rank := some { … } }`：`f` 是额外卡组的怪兽的条件，`RankUp` 里 `aim` 是对象的条件（袭击队骑士没有对象，是它自己），`step` 是高几阶
（创造之圣刻印不看阶级，是 `none`），`either` 是「higher or lower」（光虫信号），`race`、`attr` 是种族、属性相同，`top` 是「the highest Rank」（升阶魔法-星光之力），`rename` 是「with a different name」（创造之圣刻印、圣剑 断钢湖中剑）。
按超量素材算的攻击力（`ATK_MATS`）：「gains 300 ATK for each Xyz Material attached to it」（发条机甲 发条大师）是 `.mats`，十二兽是 `.matAtk`、`.matDfn`（攻击力是「?」的素材不算）。
「If this card has "Number 105: Battlin' Boxer Star Cestus" as Xyz Material, it gains this effect.」（混沌No.105 燃烧拳击手 彗星之指套拳王；混沌No.39 希望皇 霍普雷V、混沌超量 机装魔人 引擎天将也是这一类，`MAT_FX`）
是那个效果的条件 `mat`，发动的时候才看。
袭击队骑士在对方的结束阶段破坏特殊召唤的怪兽，这一句没有写进模型（模型只到这个回合结束）。

把卡变成超量素材的效果记为 `.more (.stack { f := …, what := … })`：`f` 是接受素材的怪兽的条件，`on` 是哪一只（`.aim` 对象、`.me` 这张卡自己、`.free` 结算时选），`what` 是什么卡（`Under`）：
「attach this card to it as material」是 `.me`（叠光再生），在墓地发动的是 `.grave`（超量谍报士、银河眼云笼）；「attach 1 "Time Thief" card from your Deck to it as material」是 `.pick …`（时间潜行者·恒动上链员，
两只的是编号系叠光推进）；「attach 1 card from your opponent's GY to it as material」是 `.foeGrave`（时间潜行者飞返）；场上的怪兽是 `.field g`（电子龙·无限、超量输入）；对方的怪兽的超量素材是 `.steal`（叠光吞噬者、超量复仇）。
「Special Summon it, and if you do, attach this card to it as material.」（超量苏生；升阶魔法-幻影骑士团的出击也是这一类）里的「attach this card」不是效果的一部分，是卡的 `hangs := true`：处理完以后这张卡不去墓地，变成那只怪兽的素材。
「Detach 1 Xyz Material from a monster.」（太空旋风；叠光猫头鹰也是这一类）是 `.more (.strip { … })`；「Detach 1 material from a monster you control; …」这样写在分号前面的时候（皇之波动）是代价 `cost := .detach 1`；超量能量的「Detach 1 Xyz Material you control to target …」也一样。
叠光吞噬者的脚本不检查接受素材的怪兽是不是不受影响，模型里检查；时间潜行者·恒动上链员在准备阶段的效果没有写进模型。

「return all … to the hand」「shuffle all … into the Deck」记为 `.sweep { back := some false, … }`、`back := some true`（`Sweep`）：哪些怪兽是 `mon`，不算场地魔法是 `noField`。
「end the Battle Phase」是 `.noAttacks true`，诱发效果里是 `.endBattle`；「negate the attack, then …」的后半句是 `did := .halted`。
「When a monster declares an attack」（没写 opponent's）是 `Trigger.attack` 的 `whose := none`，双方的攻击都算；「When a "X" monster you control declares an attack」是 `.declares`。
场上的怪兽、永续魔法、场地魔法看攻击宣言的效果可以有代价（`Watch.cost`、`FieldTrig.cost`）和后半句（`Watch.follow`）。
「target 2 Special Summoned monsters」「1 monster Special Summoned from the Extra Deck」是对象的条件 `came`。
永续陷阱在攻击宣言时发动的诱发即时效果由 `FIELD_QUICK` 读：光道防护罩的脚本是 `EFFECT_COUNT_CODE_CHAIN`，记为 `chainSelf := true`（这张卡同一连锁上 1 次）；
火焰壁的条件有 `STATUS_CHAINING`，另外记 `apart := true`（盖放的卡发动的同时不能用）。

「You must … to activate and to resolve this effect」「This card must be … to activate and to resolve this effect」由 `need_of` 读成 `Need`（怪兽写在 `MonsterSpec.need`，魔法陷阱卡写在 `Card.need`）：
在场上表侧表示 `here`、在墓地 `grave`、自己场上有什么 `ifs`（`other := true` 是「这张卡以外」）、墓地有什么 `piles`（`names := true` 是卡名不同的）、没有手卡 `noHand`。
整张卡所有发动的效果都适用同一个条件才收录：两个效果里只有一个有条件的卡（现在）不收录；整句已经用别的模板读到的卡不用 `Need`。
脚本在 `Duel.IsExistingMatchingCard`、`IsRelateToEffect` 这些地方检查两次：发动时（condition）和结算时（operation 的开头），模型也是两次。
没写卡名的「Once per turn」墓地效果（火山弹，脚本是 `SetCountLimit(1)`）记为 `each := true`：每一张各 1 回合 1 次。
「your opponent cannot select … as an attack target」是 `Screen`：看条件的 `.cond`、保护一批怪兽的 `.group`、这张卡以外的 `.others`，魔法陷阱卡的是 `Aura.screen`
（棉花糖的眼镜的 `sole := true`：只能攻击「棉花糖」，也不能直接攻击；零零封锁的 `zero := true`：攻击力是 0 的攻击表示怪兽）。
「Monsters your opponent controls cannot change their battle positions」是 `Aura.fixed`。

「Special Summon 1 monster with the same Type and Attribute, but 1 Level higher」这样和某只怪兽比较的条件是 `Tie`：等级 `lv`（`.up k` 高 k 星，`.down k` 低 k 星，`.most k`、`.least k` 是以下、以上），种族 `race`、属性 `attr`、
卡名 `name`（`some true` 相同，`some false` 不同），攻击力 `atk`，`orig := true` 是「original」。基准是作为代价离场的怪兽的话写在 `Card.tie`，是对象的话写在后半句的 `Kin.tie`。
脚本把「有没有可以选的怪兽」放在代价的 `cfilter` 或者对象的 `filter` 里，所以没有的话不能发动：模型是 `State.tieOk`、`Follow.mate`。
突然回归的脚本看的是现在的等级，英文文本写的是「original Level」，模型按文本。
升级转变送去墓地的怪兽在处理之前离开了墓地的话脚本什么都不做，模型没有这一条（`scripts/difftest/README.md` 的「模型的简化」）。
「Must be Special Summoned with "X"」是 `only := some "X"`（「Must first be …」的话之后可以从墓地特殊召唤，不写 `noSpecial`），做这个特殊召唤的卡写 `calls := some "X"`。

「Add 1 … from your Deck to your hand, or Special Summon it」「either add it to your hand or send it to the GY」是 `More.either [way, …]`：每个 `Way` 是一种处理（`.add` 加入手卡、`.send` 送去墓地、`.call` 特殊召唤）、
能选的卡 `f` 和这种处理自己的条件（`ifs` 场上，`piles` 墓地）。「or, if "X" is on the field, you can … instead」是多一个带条件的 `Way`。
脚本在结算时先选卡、再问怎么处理（1190 加入手卡、1191 送去墓地、1152 特殊召唤），只有一种处理可行的话不问；神召新星、唤忌之咒眼、再世记这样各种处理选的卡不同的，脚本让玩家从全部可以选的卡里选 1 张。
「then, if you have 3 or more Spells in your GY, you can …」是后半句的条件 `Follow.piles`；「You can only Special Summon "X(s)" once per turn」是 `spOnce := true`（脚本的 `SetSPSummonOnce`）。
有从手卡发动的效果的怪兽，「1 回合 1 次」、代价、条件、后半句写在 `Card` 里，`MonsterSpec.handUse` 里再写一份，从场上回到手卡的时候照这一份恢复。
卡名里带系列名的衍生物的系列写在导入脚本的 `TOKEN_SERIES` 里，没有写的话那张卡不导入。

「If this card is banished: …」是 `exile := some { ban := true, … }`，「If this face-up card leaves the field: …」是 `exile := some { away := true, up := true, … }`：和 `burial` 用同一个结构（`Burial`），分开一栏。离场以后回到主卡组、里侧表示回到额外卡组的不诱发。
「banished, or sent from the field to the GY」两栏都写，效果一样、「1 回合 1 次」合起来算（`shared`）。怎么离场（「by card effect」「because of an opponent's card effect」）写在 `how` 里。
脚本用 `EVENT_REMOVE`、`EVENT_LEAVE_FIELD`；文字没有写「face-up」、脚本却检查 `IsPreviousPosition(POS_FACEUP)` 的卡（元素英雄 绝对零度侠）列在 `EXILE_UP` 里。
同一只怪兽有两个「从场上离开」「被除外」的效果、离场的怪兽要是「特殊召唤的」、代价从手卡或者墓地里选的（四征龙）还不导入。魔法陷阱卡的写在 `exileFx`（迪亚贝尔的友爱）。
「Special Summon 2 … monsters with different names from your Deck」是 `.swarm { most := 2, least := 2, apart := true, … }`；「banish it when it leaves the field」是 `SummonFrom.out`。

`rise` 的更多条件和代价：「banish 1 LIGHT and 1 DARK monster from your GY」是 `cost := .banishGY 2 条件 2 (.each [光, 暗])`，「banish 3 monsters with the same name from your GY」是 `.banishGY 3 条件 3 .same`；
「return 1 face-up card you control to the hand」是 `.pick { how := .hand, … }`，起动效果的「return 1 other monster you control to the hand」另外写 `others := true`；
「(except during the turn it was sent there)」是 `old := true`；「If you control 2 or more … monsters with different names」是 `cond := .names 条件 2`，「If you have at least 5 fewer cards in your Extra Deck than your opponent」是 `.extraLess 5`。
「return 1 … you control to the hand, and if you do, Special Summon this card」先处理的效果写在 `effect`（`first := true`），回到额外卡组的不算（`did := .handed`）；
特殊召唤以后的「then destroy 1 card you control」「and if you do, increase its Level by 1」「but banish it when it leaves the field」写在 `follow`、`ban`；
「increase its Level by the Level of the banished monster」是 `fee := .level`，「if you returned a WIND monster」是 `fee := .only 条件`。
「treat it as a Tuner this turn」是 `.setStat { tune := true, … }`：脚本里不能选已经是调整的怪兽（`notType := some .tuner`）。
「while this card is face-up on the field, … cannot Special Summon monsters, except Zombie monsters」（疯狂杀人小丑、溟界之滓-努尔）是 `.setStat { bar := some …, … }`。
「You can only use this effect of "…" once per Duel」（孢子、黑羽-精锐之泽费洛斯）记为 `once := true`：模型只有一个回合。

「If a Normal Monster(s) is sent to your GY」「Each time a monster(s) is sent to your opponent's GY」这样看别的卡的时点是 `.sent { f := 条件, whose := 谁的墓地, … }`（`SentWatch`；`rise.on`、`fieldTrig` 的 `when`）：
「from your hand or field」是 `from := [.hand, .field], held := some .mine`，「by a card effect」是 `how := .effect`，「If a card(s) is banished」是 `ban := true`（要看是什么卡的话另外写 `shown := true`：里侧表示除外的不算），
「Gain 500 LP for each」是 `each := true`。从场上送去墓地的魔法陷阱卡不算在里面，要看它们的卡不收录。
「If this card is added from your Deck to your hand by a card effect」是 `exile := some { grave := false, hand := true, … }`，「by the effect of a "Genex" monster」另外写 `src := some 条件`；「If this card is sent to the GY by a "Memento" monster's effect」是 `burial` 的 `src`。
「You cannot … the turn you activate this effect」写在 `rise.vow`；「You can only use 1 "…" effect per turn, and only once that turn」是 `shared := true`；「If 2 or more Machine monsters are Special Summoned at the same time」是 `least := 2`。
融合召唤的效果由 `fuse` 读，记为 `.fusion f m`：`f` 是融合怪兽的条件（重炼装融合的「Fusion Summon 1 "Metalfoes" Fusion Monster …」是 `{ series := some "Metalfoes" }`），
`m`（`Melt`）是素材。「using monsters from your hand or field」是默认的（不写），「using monsters you control」（瞬间融合）只有 `srcs := [.field]`。
别的来源和去向写成几批（`stocks`）：「by banishing Fusion Materials mentioned on it from your field or GY」（奇迹融合）是 `{ srcs := [.field, .grave], to := .banish }`，
「by shuffling the Fusion Materials listed on it into the Deck, from among …」（雷龙融合）是 `to := .deck`，「using monsters from either field」（超融合）加上 `.foe`；
「If your opponent controls a monster that was Special Summoned from the Extra Deck, you can also use monsters in your Deck as material」（影依融合）是另外一批 `{ srcs := [.deck], ifs := [...] }`，
「you can also use 1 "Lunalight" monster in your Deck or Extra Deck as material」（月光融合）再加上 `most := 1`，「If your LP are lower than your opponent's」（幽合-幽鬼融合）是 `behind := true`，
「if you use "Fallen of Albaz" as Fusion Material from your hand, field, or …」（白之烙印）是 `key`，那张卡可以在哪里是 `keyAt`。
「including a Dragon monster」（白之烙印）、「including 2 or more DARK monsters you control」（捕食霸种融合）是 `need`、`needs`、`mine`，「using this card you control and other monsters …」（恐龙底座）是 `me := true`，「but it cannot attack directly this turn」（宝石骑士·幽晶原核）是 `lim`。
把手卡·墓地的这张卡当素材的、可以代替素材的怪兽还不收录。
瞬间融合末尾的「Destroy it during the End Phase.」在建模的回合之外。
有效果的仪式怪兽（终焉之王 迪米斯、光子龙之圣骑士）去掉下面说的提示之后，剩下的部分和效果怪兽一样判断。
没有效果的仪式怪兽（`ritual := true`）收录效果文本只是「You can Ritual Summon this card with "…".」
「This card can only be Ritual Summoned with the Ritual Spell Card, "…".」这样的提示的（ygopro 的脚本里这些卡只有
`EnableReviveLimit`，不限制用哪张仪式魔法，所以能用任何能仪式召唤它的仪式魔法）。仪式魔法收录两种写法：
「This card is used to Ritual Summon "X". You must also Tribute monsters from your hand or field whose total Levels equal N or more.」
（还有「offer monsters whose total Level Stars equal N or more as a Tribute from the field or your hand」这样的旧写法；X 要是收录了的仪式怪兽，N 等于它的等级；记为 `.ritual { name := some "X" } false`，等级合计直到 N 以上）和
「This card can be used to Ritual Summon any DARK Ritual Monster. You must also Tribute monsters from your hand or field
whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon.」（与奈落的契约，记为
`.ritual { attrs := [.dark] } true`，等级合计正好相等）。
同一张卡有几个密码的（比如黑魔术师），只生成一个定义。

## 数据来源

Konami 没有公开的卡牌数据接口，[官方卡片数据库](https://www.db.yugioh-card.com/yugiohdb/)只能在网页上一张张查。
下面这些都是社区项目，和 Konami 无关：

| 来源 | 内容 | 格式 | 这里用了什么 |
|---|---|---|---|
| [YAML Yugi](https://github.com/DawnbrandBots/yaml-yugi) | OCG/TCG 全部卡牌，10 种语言的卡名和效果（英、日、韩、简中、繁中、德、法、意、西、葡），字段、禁限状态、收录卡包。文本来自 Yugipedia，并和 Konami 官方数据库的历史记录（[ygoresources](https://db.ygoresources.com/)）核对 | 一个 JSON（[cards.json](https://dawnbrandbots.github.io/yaml-yugi/cards.json)，约 110 MB） | **主数据**：英文、日文卡名，英文效果，以及除中文以外的所有字段 |
| [Project Ignis BabelCDB](https://github.com/ProjectIgnis/BabelCDB) | 模拟器 EDOPro 的卡牌数据库：数值（种类、种族、属性都是位掩码）、英文文本、32 个效果分类、衍生物 | SQLite（`cards.cdb`） | 效果分类（`categories`）和衍生物（`tokens`） |
| [Project Ignis CardScripts](https://github.com/ProjectIgnis/CardScripts) | **每张卡的效果都用 Lua 实现了一遍**，在模拟器的规则引擎 [ygopro-core](https://github.com/edo9300/ygopro-core) 上运行 | Lua，一张卡一个文件 `official/c<密码>.lua`，AGPL-3.0 | 只记录哪些卡有脚本（`script`），脚本本身没有存（约 120 MB） |
| [YGOPRODeck API](https://ygoprodeck.com/api-guide/) | 英文数据，另有卡图链接、价格、收录卡包；也有 Speed Duel 技能卡和衍生物 | JSON 接口：`https://db.ygoprodeck.com/api/v7/cardinfo.php` 一次返回全部卡牌（约 25 MB） | 没用（YAML Yugi 已经覆盖） |
| [百鸽 ygocdb](https://ygocdb.com) | 中文社区数据库：玩家常用的中文译名和译文（YGOPro / 萌卡用的那一套）、官方简中译名、Master Duel 译名、日文名 | 全部数据的压缩包：`https://ygocdb.com/api/v0/cards.zip`（约 2.5 MB） | **简体中文卡名和效果**（社区译名和译文）。按 Konami 卡片 id 对应，没有 id 的按日文名对应 |
| [YGOJSON](https://github.com/iconmaster5326/YGOJSON) | 汇总 YGOPRODeck、YAML Yugi、Yugipedia：卡牌、卡包、开包概率、字段 | 每个对象一个 JSON 文件，或打包的 zip | 没用 |

## 存了什么

`cards.json` 的开头记录了数据日期、下载地址、原始文件的 SHA-256 和 Project Ignis 两个仓库的 commit。
每张卡一行，字段（没有的字段省略）：

| 字段 | 含义 | 例子 |
|---|---|---|
| `password` | 卡片密码（卡图左下角的 8 位数字），也是 Lua 脚本的文件名；少数卡没有密码 | `55144522` |
| `konamiId` | Konami 官方数据库的卡片 id | `4844` |
| `cardType` | `Monster` / `Spell` / `Trap` | |
| `property` | 魔法陷阱的类型：`Normal`、`Quick-Play`、`Continuous`、`Equip`、`Field`、`Ritual`、`Counter` | |
| `typeLine` | 怪兽的种族和类型。YAML Yugi 有 19 张通常怪兽漏写了 `Normal`（比如紫翠玉龙），按 Project Ignis 的类型位补上了 | `["Cyberse","Link","Effect"]` |
| `attribute`、`level`、`rank`、`linkArrows`、`scale`、`atk`、`def` | 属性、等级、阶级、连接箭头、灵摆刻度、攻击力、守备力（`"?"` 表示问号） | |
| `materials` | 融合、同调、超量、连接怪兽的素材 | `"2+ Effect Monsters"` |
| `archetypes` | 字段（系列） | `["Code Talker"]` |
| `name` | 卡名：`en`、`ja`、`zh-CN`（中文是百鸽的社区译名） | `{"en":"Pot of Greed","ja":"強欲な壺","zh-CN":"强欲之壶"}` |
| `text`、`pendulumEffect` | 效果（怪兽效果或魔法陷阱效果）、灵摆效果：`en`、`zh-CN`（中文是百鸽的社区译文） | |
| `banlist` | TCG / OCG 的禁限状态：`Forbidden`、`Limited`、`Semi-Limited`、`Unlimited`、`Not yet released` | |
| `categories` | Project Ignis 给每张卡标的效果分类（共 32 个，比如 `Draw`、`Search`、`Special Summon`、`Negate Activation`），相当于炉石数据里的机制标签 | `["Draw"]` |
| `script` | Project Ignis 有这张卡的 Lua 效果脚本，地址是开头的 `script_url` 里填上密码 | `true` |

`tokens` 里是衍生物：密码、英文名、种族、属性、等级、攻击力、守备力，以及哪张卡会召唤它。

**没存的**：卡图、日文和其他语言的效果文本、收录卡包、价格、Rush Duel 和 Speed Duel 技能卡。
这些都在原始数据里（`fetch --raw-dir` 会把原始文件留下来），需要时改一下脚本就能加上。

**关于中文**：卡名和效果用的是百鸽的社区译名和译文，也就是 YGOPro / 萌卡里中文玩家熟悉的那一套
（「这张卡」「才能发动」「的场合」这类措辞贴近日文原文）。
有 61 张还没发售、也还没有 Konami 卡片 id 的卡在百鸽里找不到，暂时没有中文。
YAML Yugi 里另有 Master Duel 简中版的官方译文，原始数据里有，这里没有用。

## 对形式化有用的东西

- **效果文本本身就很结构化。** 英文卡用的是 Konami 的 Problem-Solving Card Text：
  冒号前面是发动条件或时机，分号前面是代价或取对象，分号后面才是效果结算；
  日文和中文用 ①②③ 给每个效果编号，「1回合1次」之类的限制也有固定写法。
  这比炉石的描述长得多（中位数 328 个字符，炉石是 60），但比自由文本好解析。
- **Lua 脚本相当于每张卡的一份可执行语义。** 比如「强欲之壶」（`c55144522.lua`）注册一个
  `EFFECT_TYPE_ACTIVATE` 效果，分类 `CATEGORY_DRAW`，结算时 `Duel.Draw(p,2,REASON_EFFECT)`。
  13560 张卡有官方脚本，几乎覆盖全部非通常怪兽的卡。以后在 Lean 里定义效果的 DSL 时，可以拿这些脚本来对照，
  甚至像炉石那边一样，从脚本里自动翻译一部分卡牌。
- **规则引擎**：[ygopro-core](https://github.com/edo9300/ygopro-core) 是 EDOPro 的规则引擎（C++，约 3.4 万行），
  连锁、时点、召唤手续、伤害步骤这些规则都在里面，可以作为写 Lean 规则时的参照。
  官方规则以 Konami 发布的规则书和官方数据库里每张卡的 Q&A 为准。

## 版权

卡牌名称和效果文本的版权属于 Studio Dice/SHUEISHA, TV TOKYO, KONAMI。本项目与 Konami 无关。
Project Ignis 的卡牌脚本按 AGPL-3.0 发布，这里没有复制脚本；从它的数据库里只取了效果分类和衍生物数据。

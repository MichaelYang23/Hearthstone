/-!
# 游戏王：基本数据结构

和炉石那边一样，一个回合被建模成一个**状态机**：

* `State`：某一时刻的完整局面；
* `Action`：现在行动的一方能做的一个动作（通常召唤、盖放、同调·超量·连接召唤、灵摆召唤、召唤规则的特殊召唤、发动卡（包括把灵摆怪兽卡发动到灵摆区）、
  二重怪兽的再度召唤、发动怪兽的起动效果和诱发即时效果、改变表示形式、进入下一阶段、攻击、不再连锁、发动诱发的效果、结算时选卡）；
* `State.step`（见 `Rules.lean`）：执行一个动作，得到新局面，非法动作返回 `none`。

`State` 从**回合玩家**的视角来写：`me` 是回合玩家，`opp` 是对手。

## 这一阶段建模了什么

只建模回合玩家的**一个回合**，从主要阶段 1 开始，经过战斗阶段，到主要阶段 2。
对手可以**响应**：在响应窗口里发动盖放的陷阱卡、速攻魔法和手卡里的手坑，双方轮流连锁，
连锁从最后加入的开始结算。双方的怪兽还可以有**诱发效果**（食人虫、杀人番茄、三眼怪），
回合玩家的怪兽可以有**起动效果**（加农炮兵、弹射龟、流氓佣兵部队），双方的怪兽可以有**诱发即时效果**
（零点守卫士、陷阱处理班 A组、魔力吸收球体、雷魔神-桑迦）。所以「这回合能不能斩杀」是一个**双人博弈**的问题：
回合玩家要找一个打法，使得**无论对手怎么应对**，对手的基本分都会变成 0（见 `Solver.lean` 的 `Wins`）。

规则（见 `Rules.lean`）：

* 通常召唤和盖放（每回合一次；5～6 星要解放 1 只，7 星以上要解放 2 只）。「上级召唤……怪兽的场合，这张卡可以作为
  2 只的数量解放」（`MonsterSpec.doubleTribute`，帝王海马、双价体、圣构体）：要召唤、盖放的怪兽满足条件的话，这只怪兽算作
  2 只（`Monster.tributeWeight`），一只就能上级召唤 7 星以上的怪兽，也可以和别的怪兽一起解放（和 ygopro 的
  `field::select_tribute` 一样：解放的只数不超过要解放的数量，算作的数量合计不少于它）；效果无效的话只算 1 只。
  「……的场合，这张卡可以不用解放作召唤」（`MonsterSpec.freeSummon`，电子鲨、星间龙 秒差龙、疾风之暗黑骑士 盖亚）：
  条件（`ProcCond`）成立的话，5 星以上的这张卡也可以不解放通常召唤（不能盖放；ygopro 的 `EFFECT_SUMMON_PROC`）；
  「可以把 1 只……怪兽解放作上级召唤」（`MonsterSpec.oneTribute`，光神机-轰龙、核成魔神 华拉法、堕天使 迪赛尔）：7 星以上的
  这张卡也可以只解放 1 只满足条件的怪兽召唤（同样是 `EFFECT_SUMMON_PROC`），写着能盖放的（迪赛尔）才能这样盖放；永续魔法
  上级召唤力（`Aura.oneTribute`）让自己所有 7 星以上的怪兽都能只解放 1 只 5 星以上的怪兽召唤、盖放。解放的怪兽必须是某个属性的
  （`MonsterSpec.tributeAttrs`，鲛颚人）；「把……怪兽解放作上级召唤的场合」的效果（`TrigWhen.raised`，战甲机人 铠电合、虎龙、
  次世代军队）看解放的怪兽在场上时的卡；
* 召唤规则的特殊召唤（`MonsterSpec.proc`，电子龙、诡术师）：自己的主要阶段、开放状态下，满足条件（`ProcCond`）、
  支付代价（`ProcCost`，丢弃手卡、解放怪兽或者从墓地除外卡）就能把手卡的这张卡特殊召唤，不入连锁，不占通常召唤的次数；
  之后有一次响应窗口。「不能特殊召唤」的誓约也管它（`SpHow.proc`）。「这张卡不能通常召唤」的怪兽（`MonsterSpec.nomi`，
  因菲尔诺、混沌巫师）只能这样特殊召唤：不能通常召唤、盖放，正规召唤过（`Card.proper`）才能用别的效果特殊召唤；
  有的也能从别的地方这样特殊召唤（`MonsterSpec.far`、`Far`、`Player.fetch`）：从卡组（凭依装着-奥丝）、从墓地（狱火机·亚得米勒、
  光脉冲星龙）、从额外卡组（接触融合：把自己场上的融合素材怪兽回到卡组、除外的融合怪兽，大地新宇侠、XYZ-神龙炮；
  记作 `SpHow.contact`，不是融合召唤）；
* 改变表示形式和反转召唤（每只怪兽每回合一次；这回合召唤、盖放的怪兽和攻击过的怪兽不行）；
* 发动魔法卡（通常魔法只能在自己的主要阶段、没有连锁的时候发动；速攻魔法从手卡发动只能在自己的回合）；
  发动盖放的陷阱卡和速攻魔法；从手卡发动手坑（丢弃这张卡作为代价；没有时点条件的手坑（D.D.乌鸦）和速攻魔法一样，开放状态下回合玩家也能发动）。发动卡的代价（`Cost`）在发动时支付：
  支付基本分（盗贼的七道具），或者丢弃手卡（天罚、魔法干扰阵 1 张，魔法石采掘 2 张，魔法再生 2 张魔法卡：
  丢弃哪几张由发动的一方选，在发动的卡离开手卡之后剩下的手卡里选，见 `Action.activate`；手卡不够就不能发动）。
  「这个卡名的卡 1 回合只能发动 1 张」的卡（`Card.once`，篝火）发动时记下卡名，这回合不能再发动同名卡，
  不过发动被无效的话这次不算（`State.skipLink`），还能再发动同名卡。
  「发动的回合，自己不能特殊召唤（不能进行战斗阶段、不能通常召唤·盖放）」的卡（`Card.oath`，黑羽之宝札、休战增援）：
  这回合已经做过这件事就不能发动；发动之后这回合不能做（`Player.oaths`）；发动被无效的话这个限制也不算。
  限制可以带例外：「除了『幻奏』怪兽以外不能特殊召唤」（`Oath.spExcept`，独奏的第1乐章）只挡不满足条件的怪兽，
  这回合特殊召唤过的怪兽（`Player.specials`）全都满足条件的话照样能发动。怪兽的起动效果也可以带这种限制
  （`IgnAbility.oath`，幻奏的音姬 天才之莫扎特）。例外也可以按召唤方法算：「不能作超量召唤以外的特殊召唤」
  （`Oath.spHows`，我我我学园的紧急联络网），这回合的特殊召唤都记着方法（`Special`）；「这张卡的效果以外」
  （`Oath.spSelf`）：这次发动的效果自己的特殊召唤不受限制；「不能从额外卡组特殊召唤」（`Oath.spExtra`）。
  「灵摆召唤以外」（金满之壶）也是按方法算的例外（`SpHow.pendulum`）。
  「自己场上没有怪兽的场合才能发动」（`Card.ifNoMonsters`）、「对方场上有怪兽的场合」（`Card.ifOppMonsters`）
  只在发动的时候看；
* **响应窗口**：通常召唤、反转召唤成功时，同调、超量、连接召唤成功时，宣言攻击时，进入战斗阶段时，伤害计算时，以及发动卡的时候。
  回合玩家先得到优先权；双方连续放弃之后，连锁从最后加入的开始结算；
* **咒文速度**：通常魔法（以及永续、装备、场地魔法）是 1，速攻魔法、通常陷阱、永续陷阱、手坑是 2，
  反击陷阱是 3；只能用速度不低于连锁上最后一张卡的卡来连锁；伤害步骤里能发动的只有写着伤害步骤、伤害计算时的效果
  （`Brawl`）和反击陷阱；
* **留在场上的卡**：永续魔法、装备魔法、场地魔法、永续陷阱结算之后表侧表示留在魔法与陷阱区，
  它们的持续效果（`Aura`）一直生效：攻击力、守备力的修正（装备卡、场地魔法），给与贯穿，
  「不能宣言攻击」（超重力网、和平使者），束缚（六芒星之咒缚：不能攻击、不能改变表示形式）。
  装备卡这样「连着」一只怪兽的卡（`SetCard.attached`）：怪兽离场时，连着它的卡也送去墓地
  （活死人的呼声、六芒星之咒缚只在它的怪兽被破坏时才破坏：怪兽被除外、回到手卡、被解放、作为素材离场的话，
  它不连着怪兽留在场上，`State.release`；正统的血统写着「那只怪兽离场时」，照样破坏：`Bond.strict`）；
  活死人的呼声、过早的埋葬离场时，它们特殊召唤的怪兽被破坏（过早的埋葬只在被破坏时，`Bond.destroyed`；
  再融合除外那只怪兽，`Bond.banish`）。活死人的呼声没能特殊召唤（对象已经不在墓地了）
  也留在场上，不连着怪兽；过早的埋葬送去墓地。发动新的场地魔法时，自己原来的场地魔法送去墓地；
* 战斗：攻击表示的怪兽攻击对方怪兽或直接攻击，攻击里侧守备表示的怪兽时先把它翻开，
  按伤害计算时的攻击力和攻击力（或守备力）计算战斗伤害、破坏怪兽（`State.atkOf`：原本的数值加上持续效果的修正，破坏之剑士再加上对方场上表侧表示的和对方墓地里的龙族怪兽每只 500）；
  「只在伤害步骤内」的攻击力变化（`MonsterSpec.inBattle`，`BattleMod`：冲刺战士「这张卡攻击的场合」、
  蒸汽机人「被对方怪兽攻击的场合」、正义盟军 风哮怪「和光属性怪兽战斗的场合」）只在伤害步骤里算进去（`State.battleMod`）；
  攻击可以被无效；
* **攻击次数**：1 只怪兽每次战斗阶段只能攻击 1 次；「可以作 2 次攻击」的怪兽 2 次（`State.maxAttacks`）；
  「可以向对方场上的全部怪兽各作 1 次攻击」（`MonsterSpec.attackAll`）的怪兽第 1 次以外只能攻击这个战斗阶段还没有攻击过的怪兽，
  直接攻击过的话不能再这样攻击（`State.allows`）；「战斗破坏对方怪兽时，只再 1 次可以继续攻击」（`TrigEffect.encore`）、
  「向守备表示怪兽攻击的场合，只再 1 次可以继续攻击」（`MonsterSpec.rerun`）让那只怪兽接下来再攻击 1 次（`State.encore`），
  别的怪兽先宣言攻击的话这个机会就没有了。同 1 只怪兽第 3 次以后的攻击宣言每次用掉 1 次 `Player.effectsLeft`；
* **重新选择攻击对象**（`State.replay`）：攻击宣言之后、伤害步骤之前，对方场上的怪兽变了（多了、少了、换了），或者不能直接攻击了，
  连锁结算完之后回合玩家重新选择攻击对象（`Event.replay`）：再用 `Action.attack` 选（不算新的攻击宣言，攻击次数不变，
  不能换别的怪兽攻击），或者放弃（`Action.pass`，攻击结束；攻击次数已经用掉了）。没有可以选的攻击对象、也不能直接攻击的话
  攻击结束。选好之后再打开一个响应窗口（`Event.replayed`）：「被选择为攻击对象时」的卡和效果又到了时点，
  「攻击宣言时」的卡和效果不行（神圣防护罩）。
* **改变攻击对象**（`Effect.redirect`、`Lure`）：攻击宣言之后，效果把攻击对象变成别的怪兽（死体守卫者、地缚灵的引诱、
  巧克力魔术少女特殊召唤的怪兽），或者变成直接攻击（星光体障壁、二重巴塞舞姿）。攻击的怪兽要能攻击新的攻击对象
  （`State.canTurn`：「不能选择为攻击对象」的怪兽不行，「不能直接攻击」的怪兽不能变成直接攻击），已经停止的攻击不变。
  变成别的怪兽的话，连锁结算完之后再打开一个响应窗口（`Event.replayed`、`State.realign`），新的攻击对象「被选择为攻击对象」；
  效果变成的直接攻击，对方场上有怪兽也照样进行（`Attack.forced`）；
* **马上进行伤害计算**（`Lure.now`，诱饵龙、通向进化的吊桥、工作列车 红色信号）：效果处理的途中就和特殊召唤的怪兽进行伤害计算
  （`State.calcNow`：翻开、战斗伤害），没有伤害步骤开始时、伤害计算前的时点；要被战斗破坏的怪兽等连锁全部结算完、
  诱发的效果处理完才离场（和 `State.strike` 一样）。连锁上剩下的「攻击无效，……」
  什么都不做，附加的伤害、回复也没有（ygopro 的 `Duel.NegateAttack` 返回 `false`）；攻击先被无效了的话不进行伤害计算。
* **必须攻击**（`MonsterSpec.mustAttack`，机巧兵 二三六）：战斗阶段里它还能攻击的话不能结束战斗阶段（`State.mustAttack`），
  重新选择攻击对象时不能放弃；别的怪兽可以先攻击，也可以不进入战斗阶段。
* **诱发效果**（`TrigAbility`）：怪兽反转时（反转召唤、攻击里侧表示的怪兽时翻开、被效果变成表侧表示）、
  通常召唤（或者反转召唤）成功时、反转召唤成功时（`TrigWhen.flipSummoned`）、特殊召唤成功时（规则上的特殊召唤召唤成功时，效果的特殊召唤结算时；
  「通常召唤或者特殊召唤成功时」「召唤成功时」也收录：`TrigWhen.spSummoned`）、被战斗破坏送去墓地时、
  从场上送去墓地时、（场上的）这张卡被破坏（被卡的效果破坏）送去墓地时（`TrigWhen.destroyed`；不限场上的话召唤被无效、被破坏也诱发）、
  战斗破坏对方怪兽时（这张卡还在场上的话：
  `State.destroying`）、给与对方战斗伤害时（基本分真的减少了的话：`State.hurtBy`）、
  从手卡被丢弃去墓地时（`TrigWhen.discarded`：作为代价丢弃、被效果丢弃、被对方的效果丢弃）诱发。诱发了的效果先排队
  （`State.pending`，同时诱发的按「回合玩家的必发 → 对方的必发 → 回合玩家的选发 → 对方的选发」分成四类，
  同一类里的几个效果由它们的控制者决定组成连锁的顺序），一个个发动或者不发动（必发效果能发动就一定要发动），
  组成速度 1 的连锁，然后双方才能用速度 2 以上的卡连锁。
  连锁结算途中、伤害计算时诱发的效果等结算完、伤害计算之后再处理（被攻击翻开的反转效果也在伤害计算之后发动）。
  离场时诱发的效果在墓地里发动，由卡的持有者发动。「这回合不能发动同名卡」（三眼怪检索的卡）和
  「1 回合只能使用 1 次」都有记录。
  魔法陷阱卡也可以有从场上送去墓地时诱发的效果（`LeaveFx`，`Card.leaveFx`）：黑项链、风魔手里剑、魔术咒文书、
  古代的机械战车（被破坏时）、大日素材（表侧表示时），和怪兽的诱发效果一样排队、发动；
  连锁上的卡也算在场上（结算完送去墓地、发动被无效破坏时也诱发）；
* **战斗破坏的怪兽的效果无效**（`Hush`；冥界的魔王 哈·迪斯、古代的机械兽、异虫战神）：要被战斗破坏的怪兽在伤害计算时记下
  （`State.hush`、`Monster.dulled`），它诱发的效果（反转效果、「伤害计算后」、「被战斗破坏送去墓地时」、「战斗破坏怪兽的怪兽」）照样发动，
  不处理（`State.negatedMon`）；墓地里的卡也带着记号（`Card.dull`），从墓地把自己特殊召唤的效果也不处理。加入手卡、回到卡组、
  特殊召唤的话恢复。入魔鬼火这样的是诱发的效果（`FoeDo.mute`）：和它战斗的怪兽没有被破坏的话留在场上，效果无效；
* **看别的卡的诱发效果**：表侧表示在场上的魔法陷阱卡（`FieldTrig`）、怪兽（`Watch`，科技属 超图书馆员）等着场上发生的事
  （`FieldWhen`）：有怪兽召唤、反转召唤、特殊召唤成功（`SumWatch`），给与战斗伤害，战斗破坏对方怪兽，攻击宣言，
  怪兽被破坏或者从场上送去墓地（`LossWatch`）。事情发生的时候就看条件（`State.notice`），那时已经在场上表侧表示的卡才诱发，
  和别的诱发效果一起排队；同时离场的怪兽算一件事（`State.losses`），一张卡只诱发一次；
  手卡、墓地里的怪兽也可以有这样的效果：到了时点把自己特殊召唤（`Rise.on`、`State.riseNotices`；电子恐龙、
  异界的棘紫龙、X-剑士 巴勒姆罗）。都是选发效果；墓地的卡要在事情发生之前就在墓地里（`Happening.earlier`）。能从手卡发动的
  排在别的诱发效果后面（`Pend.rank`），同一条连锁上每个玩家只能用一个（`State.riseGone`；ygopro 的
  `check_spself_from_hand_trigger`）。和主要阶段从手卡、墓地发动的（`Action.rise`）一样，发动之后留在原来的地方，
  结算时还在那里才特殊召唤，然后处理另外的效果（`State.riseBody`）；
* **起动效果**（`IgnAbility`）：回合玩家在自己的主要阶段、开放状态（没有连锁、没有要处理的诱发效果）下，
  发动自己场上表侧表示的怪兽的起动效果，咒文速度 1，是连锁 1。代价（解放怪兽、解放这张卡、取除超量素材、丢弃手卡）在发动时支付，
  对象在支付代价之后选（流氓佣兵部队不能以解放的自己为对象）。「1 回合 1 次」记在这只怪兽上：
  它离场或者变成里侧表示之后再回来，是一张新的卡，又可以发动（`Monster.onceUsed`）；
  「1 回合 1 次：可以把这张卡变成里侧守备表示」（`TrigEffect.turnSet`，死亡骆驼、圣甲虫群）例外：变成里侧表示之后
  这回合也不能再发动（`MonsterSpec.keepsOnce`）。
  「这个卡名的效果 1 回合只能使用 1 次」（`IgnAbility.nameOnce`，光子蜥蜴）按卡名记（`State.used`）：
  同名的另一只怪兽、离场之后再回来的这只怪兽，这回合都不能再发动这个效果。
  「发动的回合不能攻击」：攻击过就不能发动，发动之后这回合不能攻击（可以改变表示形式）；
* **诱发即时效果**（`QuickAbility`）：有优先权的一方发动自己场上表侧表示的怪兽的诱发即时效果，咒文速度 2，
  满足时点（`Trigger`：自由时点、对方发动陷阱卡时、对方发动魔法卡时、伤害计算时……）就能发动，
  不能连锁到反击陷阱上。开放状态下只有回合玩家能发动；对手在响应窗口里发动（哪一方的回合都可以，
  「对方回合也能发动」的效果在回合玩家的回合由对手发动）。「对方回合才能发动」的回合玩家不能发动，
  「这张卡被攻击的伤害计算时」只有这只怪兽是攻击对象时才能发动。代价（解放这张卡）在发动时支付，
  作为代价送去墓地时诱发的效果在连锁结算之后再处理；「1 回合 1 次」和起动效果各记各的（`Monster.quickUsed`），
  「这个卡名的效果 1 回合只能使用 1 次」（`QuickAbility.nameOnce`）和起动效果一样按卡名记；
  **必发**的诱发即时效果（`QuickAbility.forced`，死灵骑士）：有优先权的一方能发动它的时候只能发动它，
  不能放弃，也不能发动别的卡（`State.mustQuick`）；
* **发动无效**（`Effect.negateActivation`）：连锁上前一环的发动无效，那一环结算时不处理效果。
  无效的是魔法陷阱卡的话破坏那张卡；是怪兽的效果的话「那只怪兽破坏」（死灵骑士、无偿交换、天罚、叠返）：
  在场上发动的怪兽效果（起动效果、诱发即时效果、反转效果、召唤成功时的效果）记住发动它的怪兽（`Link.mon`），
  那只怪兽还表侧表示在场上的话被破坏（变成里侧表示的怪兽是另一张卡了）；手坑、在墓地里发动的效果没有要破坏的怪兽。
  「怪兽的效果发动时」（`Trigger.monsterEffect`）就是连锁上最后一环是怪兽的效果；
  「魔法卡发动时」（`Trigger.spellActivated`，魔法干扰阵）是魔法卡的发动，哪一方的都可以；
  「通常召唤时发动的怪兽效果发动时」（`Trigger.summonEffect`，叠返）是通常召唤成功时诱发的怪兽效果
  （`Link.onSummon`：反转召唤成功时诱发的效果不算）。别的「……发动时」（`Trigger.chaining`）写着只限对方的发动、
  只响应哪种卡的发动（装备魔法、永续魔法、永续陷阱、反击陷阱……）、也响应怪兽的效果、只在战斗阶段（陷阱干扰阵伤害计算时
  不行）；「自己场上有……的场合」（羽翼之风、剑斗兽的战车、魔弹-死者连发、猛力反击）是 `Card.ifControl`
  （「场上有……的场合」的神罚、王家长眠之谷的王墓双方场上的都算，永火防护罩只算表侧攻击表示的，还要自己没有手卡）。
  让对方抽 1 张的（魔宫的贿赂、无偿交换）对方卡组没有卡的话不能发动；
* 「不能特殊召唤」的怪兽（`MonsterSpec.noSpecial`，死灵骑士）不能被效果从墓地、卡组、手卡特殊召唤；
* **以墓地的卡为对象加入手卡**（`Effect.recover`：魔法石采掘、魔法再生、死者转生、战士生还）：发动时以自己墓地里
  满足条件的 1 张卡为对象，结算时它还在墓地里的话加入手卡。「丢弃……，然后以……为对象」**先支付代价再选对象**，
  可以选作为代价丢弃的卡（`State.targetState`），不过支付代价之前自己墓地里就要有可以选的卡
  （`State.costFirstOk`，官方的补充说明）。额外卡组的怪兽不加入手卡，回到额外卡组（`Player.takeBack`）；
* **以墓地的几张卡为对象加入手卡、回到卡组**（`Effect.graves`：暗之量产工厂、假面充能、贪欲之壶、转生的预言）：
  也是先支付代价再选对象，结算时还在墓地里的对象一起处理（「5 只……回到卡组」这些要都还在，`Graves.all`）；回到卡组的
  卡放在卡组最下面（卡组洗切不建模），额外卡组的怪兽回到额外卡组。「然后抽 2 张」是后半句（`Card.follow`、
  `Did.returned`），发动时卡组就要有那么多张（`Follow.deck`）；
* **错过时点**（`State.missTiming`）：「……时，可以……」的选发效果诱发之后，又发生了别的事，就不能发动了：
  通常召唤、盖放时解放的怪兽（解放之后才召唤），作为起动效果的代价送去墓地的怪兽（之后才发动），
  连锁上的一环结算时诱发、但之后还要结算下一环的效果（包括被无效的环），「破坏，然后给与伤害」的破坏。
  必发效果和「……的场合，可以……」的效果不会错过时点；作为代价送去墓地时诱发的这些效果，连锁结算之后再发动；
* **结算时选卡**：检索、从卡组（手卡）特殊召唤的效果，发动时只确认有可以选的卡，结算到这一环时
  连锁的结算暂停（`State.resolving`），由这个效果的控制者从**那时**的卡组（手卡）里选一张
  （有可以选的卡就必须选；「从手卡或卡组」特殊召唤的效果（`SummonFrom.handOrDeck`，网络小龙、紧急瞬间移动）
  手卡、卡组的都可以选；「从卡组或墓地」（`SummonFrom.deckOrGrave`，迅捷河狸）、「从手卡或墓地」
  （`SummonFrom.handOrGrave`，黑魔术的帷幕、加把劲枪兵）还可以选自己墓地的怪兽（连接怪兽要选格子，这里不能选）；
  「从卡组或墓地」检索的效果（龙破坏之证、占术姬 弓箭风精）还可以把自己墓地的卡加入手卡。
  所以同一个连锁上先结算的效果拿走的卡、魔宫的贿赂让自己抽到的卡都不能再选，先结算的效果送去墓地的怪兽可以选。
  结算时会让局面「变大」的怪兽效果（从墓地特殊召唤、加入手卡，让场上的卡回到手卡，特殊召唤衍生物，变成里侧守备表示：
  `TrigEffect.safe` 不成立），和只支付基本分、次数没有限制的起动效果，发动时要用掉 `Player.effectsLeft`
  （`Effect.units`、`IgnAbility.units`）：这个次数按双方的卡给，真的对局里用不完，只是让一回合内的动作数有上界（`TurnBound.lean`）；
  魔法陷阱卡、手坑的效果也一样，离开手卡的卡、代价丢弃的手卡抵不过「变大」的部分时才要用掉（`Card.fee`）。
  选的卡要满足效果写的条件（`CardFilter`）：种族、属性、等级、攻击力、守备力、卡名、「通常怪兽」（古之规则、
  召唤师的技艺）、系列（E-紧急呼唤：「元素英雄」怪兽；卡通目录：「卡通」卡，包括魔法陷阱卡；
  系列按卡牌数据记在 `Card.series` 里，怪兽到了场上也带着），卡的种类（`CardSort`：怪兽卡、某种魔法卡、
  某种陷阱卡、魔法陷阱卡、哪种都行；星球改造：场地魔法；虹之桥梁：「宝玉」魔法陷阱卡），
  「除了……以外」的卡名（子狸 当当：除了「子狸 当当」以外的 2 星兽族怪兽）。
  天使的施舍丢弃的卡也在结算时选（`Target.discard`）：先抽卡，再从**抽卡之后**的手卡里选（抽到的卡排在原来的手卡后面）；
* **按张数给与伤害、回复基本分**（`Effect.tally`、`TrigEffect.tally`）：结算时数对方的手卡、场上的怪兽、
  魔法与陷阱区的卡、墓地、除外的卡，或者场上满足条件的怪兽（`Tally`），给与对方（或者自己回复）每张多少。
  魔法陷阱卡和起动效果发动时数的地方要有卡（`Tally.need`），反转效果没有这个条件；
* **额外卡组**（`Player.extra`）的怪兽（`MonsterSpec.extra`，召唤条件是 `ExtraKind`）不能通常召唤：
  * **融合召唤**：融合魔法（`Effect.fusion`：融合、瞬间融合）结算时从额外卡组选一只融合怪兽，
    把它写着的素材（一张对一个地满足各个条件，见 `matchMats`）从手卡和自己场上（里侧表示的也可以；
    瞬间融合只能用场上的）送去墓地，融合召唤。素材从别的地方来的（墓地、除外的卡、卡组、对方场上……）、
    除外或者回到卡组的融合召唤见 `Melt`；
  * **同调、超量、连接召唤**（`Action.extraSummon`）：自己的主要阶段、开放状态下，用自己场上表侧表示的怪兽作为素材。
    同调是正好 1 只调整（`MonsterSpec.tuner`）和调整以外的怪兽，等级合计等于同调怪兽的等级；
    超量是等级都等于那个数的怪兽，数量是写着的只数；连接是写着的只数的怪兽，连接怪兽可以算作和它的连接标记一样多的素材，
    素材数合计正好等于连接标记。召唤成功之后打开响应窗口；
  * 融合、同调、连接的素材送去墓地（「从场上送去墓地时」的效果诱发；之后才召唤，所以「……时，可以……」的效果错过时点）；
    超量素材放在超量怪兽下面（`Monster.xyzMats`），不送去墓地，超量怪兽离场时（除外也一样）送去持有者的墓地；
  * **取除超量素材**作为代价（`IgnCost.detach`）：超量素材不够就不能发动，取除哪几个由发动的一方选；
    取除的素材送去持有者的墓地，这不是「从场上送去墓地」，什么都不诱发；超量怪兽变成里侧表示的话素材还在下面；
  * 超量怪兽和连接怪兽没有等级（`MonsterSpec.hasLevel`），按等级选的效果、同调和超量召唤都选不到；
    连接怪兽总是攻击表示：不能守备表示特殊召唤，不能改变表示形式，不能变成里侧表示；
* **仪式召唤**：仪式怪兽（`MonsterSpec.ritual`）不能通常召唤、盖放。仪式魔法（`SpellType.ritual`，效果 `Effect.ritual`）
  结算时选手卡的一只仪式怪兽和素材：从自己的手卡（这只仪式怪兽以外的怪兽卡）和自己场上（里侧表示的也可以）
  解放有等级的怪兽，「等级合计直到 N 以上」的（大部分仪式魔法）合计不少于仪式怪兽的等级、去掉哪一只都不够
  （多余的素材不能解放，`ritualSum`），「等级合计直到变成和仪式召唤的怪兽相同」的（与奈落的契约）合计正好相等；
  素材离场之后主要怪兽区要放得下。仪式怪兽在场上记作正规召唤过（`Card.proper`），之后送去墓地或者除外也一样；
  没有正规召唤过的（从手卡丢弃、从卡组送去墓地的）不能用别的方法特殊召唤（`Card.canSpecial`，死者苏生选不到），
  回到手卡、卡组的话重新算作没有正规召唤过（`Card.reset`）；
* **额外怪兽区和连接标记**（`Zone`、`placeOk`）：每一方有 5 个主要怪兽区，两个额外怪兽区在双方之间，
  一方同时最多用一个，对手在用的那一个不能用。从额外卡组特殊召唤的融合、同调、超量怪兽放在主要怪兽区或者额外怪兽区；
  连接怪兽放在额外怪兽区，或者连接标记指着的主要怪兽区（`linkedCols`：自己主要怪兽区的连接怪兽向左右指，
  额外怪兽区的连接怪兽向左下、下、右下指自己这一边，向左上、上、右上指对手那一边；`Arrow`）。
  素材先离场再放，所以素材的连接标记不算。从墓地、卡组、手卡特殊召唤和通常召唤的怪兽只能放在主要怪兽区
  （从墓地特殊召唤的连接怪兽也可以放在没有被连接标记指着的格子）。一方的主要怪兽区最多 5 只；
* **把灵摆怪兽卡发动到灵摆区**（`Action.scale`）：自己的主要阶段、开放状态下，灵摆区（`Player.pzone`）不到两张的话，
  可以把手卡的灵摆怪兽卡当作魔法卡发动（咒文速度 1，「魔法卡发动时」的卡可以连锁；这回合不能发动的卡名不行）。
  结算之后表侧表示留在魔法与陷阱区，就是在灵摆区了；发动被无效的话这张卡被破坏，送去墓地（还在连锁上，不算场上的卡，
  所以不加入额外卡组）；
* **灵摆召唤**（`Action.pendulum`）：魔法与陷阱区里表侧表示的灵摆怪兽卡在灵摆区（`Player.pzone`），正好两张的话，
  自己的主要阶段、开放状态下，每回合一次，从手卡和额外卡组（表侧表示的，`Player.extraUp`）同时特殊召唤
  等级在两张卡的刻度之间（不含两端，`MonsterSpec.scale`）的怪兽，合计至少 1 只。手卡的放在主要怪兽区，
  额外卡组的放在额外怪兽区或者连接标记指着的格子。召唤成功之后打开响应窗口。
  灵摆怪兽卡从场上离开时不送去墓地，表侧表示加入额外卡组（`Player.put`；超量素材还是送去墓地），
  「送去墓地时」的效果不诱发。金满之壶（`Effect.refill`）：自己墓地和额外卡组里表侧表示的灵摆怪兽合计 3 张
  回到卡组，然后抽 2 张；
* **衍生物**（`Effect.tokens`，`Monster.token`）：效果特殊召唤的、没有卡的怪兽（替罪羊、迷途的羔羊、动态密码，
  竹头木屑在对方场上），表侧守备表示，是通常怪兽。离场时（送去墓地、除外、回到手卡）消失，不进墓地；
  不能成为超量素材（同调、连接、融合的素材，代价的解放都可以），不能变成里侧表示（月之书选不到）。
  「这衍生物不能为上级召唤而解放」（`Monster.noTribute`）只限通常召唤的解放。怪兽区放得下、这回合能特殊召唤
  （`State.maySpecial`）才能发动，结算时也一样，不满足的话一只都不特殊召唤。
  「不能把怪兽召唤·反转召唤·特殊召唤（可以盖放）」（`Oath.noSummon`，替罪羊、迷途的羔羊）：这回合已经通常召唤
  （表侧表示）或反转召唤过的话不能发动（`Player.summonedUp`），发动之后不能通常召唤、反转召唤，盖放可以；
* **效果无效**（`Monster.negate`）：「特殊召唤，但效果无效」（废品同调士、黑色炸弹球：`Effect.reborn` 的 `neg`；
  缔结契约的龙之战士、黑羽-苍炎之修罗：`SummonFrom.negate`），禁忌的圣杯（`Pump.negate`：攻击力上升 400，效果无效）。
  效果无效的怪兽没有持续效果（贯穿、直接攻击、不会被战斗破坏……，`MonsterSpec.strip`），等级、攻击力这些不是效果的不变；
  起动效果、诱发即时效果、诱发效果照样能发动（「特殊召唤成功时」的必发效果也照样发动），代价照付，
  但是不处理效果（ygopro 的 `effect::is_activateable` 不看 `STATUS_DISABLED`）：发动时已经效果无效的话，
  解放自己作为代价、结算时不在场上了也不处理（`Link.negated`，ygopro 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`）；
  发动之后才效果无效的话，结算时那只怪兽还在场上就不处理（`Link.mon`，`solve_chain` 里 `STATUS_DISABLED`
  而且和这一环还有关系）：对着怪兽效果的发动连锁禁忌的圣杯，那个效果也不处理；在连锁上无效了、那只怪兽再离场的话
  也不处理（`State.silent`，ygopro 的 `Duel.NegateRelatedChain`）；离场之后变回原本的卡，
  所以「被战斗破坏送去墓地时」「从场上送去墓地时」的效果照样处理；
* **二重怪兽**（`MonsterSpec.gemini`）：表侧表示在场上、在墓地里的时候当作通常怪兽，没有效果（`Monster.doze`、`Card.lying`）；
  在手卡、卡组、除外的时候是效果怪兽。自己的主要阶段、开放状态下，可以用这回合的通常召唤把场上表侧表示的二重怪兽
  **再度召唤**（`Action.again`）：不用解放，表示形式不变，成功的话当作效果怪兽，得到写着的效果（`Monster.wake`）。
  再度召唤当作通常召唤：神之宣告这样的卡可以无效它（怪兽从场上破坏），落穴可以响应它的成功，
  这回合这只怪兽不能手动改变表示形式；攻击过的怪兽也可以再度召唤（主要阶段 2）。变成里侧表示、离场的话变回没有再度召唤的
  样子。力量解放（`Effect.rouse`）、炎妖蝶 维尔普斯和黑兽龙（`Effect.reborn` 的 `wake`）不用召唤就让二重怪兽变成
  再度召唤的状态。没有再度召唤的二重怪兽效果被无效的话是没有效果的效果怪兽，不能再度召唤；再度召唤过的效果被无效的话，
  和别的怪兽不同，发动的效果也不能发动（`MonsterSpec.strip`；ygopro 的 `aux.IsDualState`）。
  简化：效果被无效之后不再记得它有没有再度召唤过。ygopro 里没有再度召唤、效果又被无效的还能用力量解放变成再度召唤的状态
  （效果照样是无效的），能量勇士也不保护它；模型里力量解放不管它，能量勇士保护它；
* 先攻玩家的第一个回合不能进行战斗阶段；
* 一方的基本分（LP）变成 0 就输了，即使是在连锁结算的途中。

卡牌：通常怪兽、只有贯穿 / 直接攻击 / 两次攻击这几种能力的效果怪兽、三种手坑、
效果是一个诱发效果（`TrigAbility`）、一个起动效果（`IgnAbility`）或者一个诱发即时效果（`QuickAbility`）的效果怪兽，
素材能用 `ExtraKind` 表示的融合、同调、超量、连接怪兽（没有效果，或者效果也能这样表示），
没有效果的仪式怪兽，没有灵摆效果的灵摆怪兽（怪兽的部分也要能这样表示），
以及效果能用 `Effect` 和 `Aura` 精确表示的魔法卡和陷阱卡
（见 `RealCards.lean`）。

## 简化（和真实游戏的差别）

* 魔法与陷阱区只记录卡的顺序，不记录在第几格；怪兽区只记录连接怪兽在第几格（`Zone.col`）和哪只怪兽在额外怪兽区，
  其他怪兽在主要怪兽区不记在第几格（`Zone.main`），相当于它们的格子可以事后再选，总能让出连接怪兽要放的格子。
  玩家自己不把手卡的魔法陷阱卡盖放（规则上的盖放，没有这个动作），开始时场上盖放的卡都是上一回合以前盖放的，所以都可以发动。
  用效果盖放的（`SetHow`：勇炎星-猿胜、废铁稻草人）这回合能不能发动看 `SetCard.jammed`。
* 发动的魔法陷阱卡离开手卡或魔法与陷阱区，放在连锁上，结算之后送去墓地（留在场上的卡结算之后再表侧表示
  放回场上，编号不变）；所以还在连锁上的卡不能被当作对象，比如不能对着发动中的永续陷阱连锁旋风。
  ygopro 里送去墓地的卡要等整个连锁结算完才离场，数场上的卡时还要数它们（`State.leaving`）；
  数墓地的卡时它们已经在墓地了。它们「从场上送去墓地时」诱发的效果（`Card.leaveFx`）也在结算完送去墓地时就诱发了，
  和连锁结算中诱发的别的效果一起在连锁结算完之后发动（ygopro 里是连锁结算完送去墓地时诱发的）。
* 连着怪兽的卡：怪兽离场、变成里侧表示（装备卡），连着它的卡都送去墓地；活死人的呼声、六芒星之咒缚只在怪兽被破坏时
  才一起破坏，怪兽被除外、回到手卡、被解放、作为素材离场的话不连着怪兽留在场上（`State.release`）。
* 场地魔法也放在魔法与陷阱区里；魔法与陷阱区不限制张数。
* 接触融合（`Far`，从额外卡组的召唤规则）的怪兽总是放在主要怪兽区（`Zone.main`），素材离场之后那里要有空格；真实游戏里也可以放到
  额外怪兽区。
* 已经宣言的攻击，不会因为之后生效的「不能宣言攻击」而停止。
* 和平使者「准备阶段支付 100 基本分」、核成守护者「结束阶段不送去墓地 1 张卡就破坏」的部分在建模的回合之外，不处理。
* 光神机-樱火「结束阶段送去墓地」、迷雾恶魔「结束阶段破坏，控制者受到 1000 伤害」（不用解放召唤的场合）的部分
  也在建模的回合之外，不处理。
* 重新选择攻击对象（`State.replay`）只看连锁的每一环处理之后对方场上的怪兽（`State.stopAttack`）：一环处理的途中离开、
  又回来的怪兽是新的编号，也算变了；控制权在同一环里换过去又换回来的不算。重新选择用掉 1 次 `Player.effectsLeft`，用完了的话攻击结束
  （`State.setup` 给的次数多出 16 次）。
* 效果改变攻击对象之后再打开的窗口（`State.realign`）也用掉 1 次 `Player.effectsLeft`，用完了的话不打开。
* 马上进行伤害计算（`Lure.now`）只算 1 次攻击：能攻击 2 次的怪兽还可以再攻击 1 次。ygopro 的 `Duel.CalculateDamage` 之后，
  原来的攻击当作被无效，又算了 1 次攻击（`process_damage_step` 和 `process_battle_command` 各加 1 次 `announce_count`），
  能攻击 2 次的怪兽也不能再攻击了；卡上没有这样写，模型不照这个。同一条连锁里之后处理的炸裂装甲、次元幽闭、二重巴塞舞姿
  照样处理攻击的怪兽；ygopro 里特殊召唤的怪兽没有记下控制者（`attack_controler`，默认是玩家 0），它的控制者是玩家 1 的话
  攻击当作被取消了，这些卡什么都不做，是玩家 0 的话照样处理。之后处理的地缚灵的引诱，ygopro 还问攻击对象，选了也没有用，模型不问。
* 伤害计算之后（真实游戏里还在伤害步骤里），没有「伤害计算后」「伤害步骤结束时」的效果（`TrigWhen.clash`）诱发的话，
  这次战斗就结束了（`State.battle` 是 `none`），「只在伤害步骤内」的攻击力变化（`MonsterSpec.inBattle`）不再算进去：
  这时处理的别的效果都不看怪兽现在的攻击力。被攻击的里侧守备表示的怪兽
  在伤害计算时才翻开（ygopro 在伤害计算前的时点之前就翻开），所以「和表侧表示的光属性怪兽战斗的场合」在伤害计算前的
  时点还不算；这个时点能发动的效果也都不看攻击的怪兽的攻击力（栗子球的发动条件按翻开之后的伤害计算算）。
  看战斗的是哪一只怪兽的效果（`Brawl`、`State.unveiled`；黑羽-月影之卡鲁特、注射天使 莉莉）按翻开之后的样子看它。
* 伤害步骤里能发动的只有写着伤害步骤、伤害计算时的效果（`Brawl`、`Trigger.damageCalc`、`Trigger.hurt`）和反击陷阱。
  真实游戏里突进、收缩这样改变攻击力、守备力的卡在伤害计算之前也能发动，模型里不能。
* 伤害计算之前的窗口（`Event.damageStep`）只在有能发动的效果的时候才打开（`State.stepReady`、`State.enterCalc`），
  每打开一次用掉 1 次 `Player.effectsLeft`；窗口里只有一条连锁。ygopro 在伤害步骤开始时（翻开攻击对象之前）、那里的连锁
  处理完以后也问能不能发动，模型不问，伤害步骤开始时的诱发效果的连锁里也不能连锁这样的效果。
* 「攻击力变成……」（`Effect.setStat`）：右手持盾左手持剑换的是结算时场上表侧表示的怪兽；ygopro 在发动时就定下是哪些怪兽
  （`Duel.SetTargetCard`，不算取对象），连锁上新出现的怪兽不换。魔弹-交叉统治者可以以攻击力、守备力都是 0 而且没有效果
  可以无效的怪兽为对象（ygopro 不行）；这样的怪兽什么也不会变，对结果没有影响。
* 连锁结算途中特殊召唤的怪兽不开启响应窗口（这一阶段没有响应特殊召唤的卡）。
* 「死者苏生」特殊召唤的怪兽总是攻击表示。
* 不能抽卡的时候就不抽，效果让玩家抽的卡比卡组的卡多的话抽完为止（不会因为卡组没有卡而输；ygopro 里这样的玩家
  输掉决斗）。手札抹杀这样要抽很多张的卡，发动时自己卡组要够（和 ygopro 一样），对手卡组不够的话对手只是抽完为止。
  暗黑界的取引结算时有一方的卡组空了的话，那一方不抽卡，也不丢弃。
* 局面是公开信息：里侧表示的卡、对手的手牌和双方卡组的顺序都写在局面里。
* 错过时点只看上面列出的那几种「之后又发生了别的事」；一个效果结算时只有「破坏，然后给与伤害」算两件事，
  其他效果（比如雷击破坏所有怪兽）结算时发生的事都算同时发生。
* 起动效果只收录代价里有解放、取除超量素材或者丢弃手卡的，或者「1 回合 1 次」、「这个卡名的效果 1 回合只能使用 1 次」的
  （这样一回合里能发动的次数有限，见 `TurnBound.lean`），解放最多 2 只。
  代价是「把这张卡送去墓地」的不是解放（`IgnCost.self` 的 `send`）。结算时从墓地特殊召唤怪兽的起动效果（替换蛙、
  龙骑兵团-黑枪龙）不收录：两只能互相特殊召唤的话，只限「1 回合 1 次」的效果可以无限发动下去。
* 诱发即时效果只收录代价是解放这张卡、或者「1 回合 1 次」的，而且效果结算之后不会让局面「变大」
  （`Effect.safe`：不收录变成里侧表示、特殊召唤这类效果），这样一回合里能发动的次数有限（见 `TurnBound.lean`）。
  「表侧表示在场上只能使用 1 次」（雷魔神-桑迦）当作「1 回合 1 次」处理（只建模一个回合，它离场或者变成里侧表示
  之后再回来是一张新的卡，两者一样）；一只怪兽最多一个诱发即时效果，和起动效果共用「1 回合 1 次」的记录。
* 额外卡组：连接标记只用来决定连接怪兽能放在哪一格（没有「互相连接」「连接状态」的效果，也没有额外连接）。
  死者苏生特殊召唤连接怪兽时，放在第几格在发动时就选好。额外卡组的怪兽和仪式怪兽一样，正规召唤过（`Card.proper`）才能被
  死者苏生这样的效果特殊召唤：从场上送去墓地、除外的算正规召唤过，召唤被无效的不算（见下面的仪式召唤）。
  取除超量素材只作为发动的代价（不收录「取除对方的超量素材」「取除 1 个以上」、看超量素材数量的效果）；
  也不收录代替融合素材、用墓地的怪兽作为素材的融合魔法；瞬间融合「结束阶段破坏」的部分在建模的回合之外。
  连接怪兽的守备力当作 0（它们不会守备表示，用不到）。残局不把额外卡组的怪兽放进卡组和手卡
  （通常召唤和从卡组、手卡特殊召唤的效果不检查这一点）。
* 对调英雄（`State.swapAll`）换过来的连接怪兽放在主要怪兽区的第几格不让玩家选：第 `i` 只放在第 `i` 格（`crossed`）；ygopro 由发动的
  一方选。
* 双方各选 1 只怪兽交换控制权（`Effect.trade`、`Effect.cede`：强制转移、虏获装置、替身石人）：选到连接怪兽的话，它放在主要怪兽区
  第一个放得下的位置，不让玩家选；ygopro 由发动的一方选。替身石人的效果结算时它已经在对方场上的话，模型不问对方选哪只；ygopro 还是会问，
  选了也不交换。
* 仪式召唤：只收录从手卡仪式召唤 1 只的仪式魔法（不收录从墓地、卡组仪式召唤，用墓地的怪兽作为素材，
  仪式召唤多只的），仪式怪兽放在主要怪兽区（不能放在额外怪兽区）。残局开始时墓地、除外状态的仪式怪兽（额外卡组的怪兽也一样）默认没有正规召唤过
  （`Card.proper` 默认是 `false`），要写成 `{ c with proper := true }`；手卡、卡组里的卡不要这样写（模型里回到手卡、
  卡组的卡都会清掉这个标记）。
* 灵摆：不收录灵摆效果。魔法与陷阱区不分哪两格是灵摆区（相当于别的魔法陷阱卡总是放在中间的三格）；
  发动到灵摆区的卡和别的发动的卡一样，结算之前在连锁上，不在场上（见上面）。
  一次灵摆召唤从额外卡组最多召唤 1 只（真实游戏里还有连接标记指着的空格子的话可以召唤更多）。金满之壶回到卡组的卡放在卡组最下面（模型不洗切卡组，见上面「局面是公开信息」）。
* 发动无效的卡只收录没有附加条件（比如「自己场上有……时」）、效果只是「那次发动无效并破坏」的
  （死灵骑士、核成守护者、无偿交换、天罚、魔法干扰阵、叠返）。
* 破坏场上的卡：「上级召唤成功时」（雷帝 扎博尔格、地帝 格兰玛格）按「通常召唤成功时」处理，只收录 5 星以上的怪兽
  （它们的通常召唤一定要解放，就是上级召唤；导入器不收录同时有「可以不用解放作召唤」的卡）；「这张卡反转的场合」（雪人食人怪）和反转效果一样处理
  （这一阶段没有区分反转效果的效果）。以表侧表示（盖放）的卡为对象破坏的效果，结算时对象变成了里侧（表侧）表示的话
  一律不破坏；ygopro 的脚本里有的卡这样处理（地帝 格兰玛格、雪人食人怪），有的只看对象还在不在场上
  （终焉守护者 阿德琉斯），只有对象在连锁上被变成里侧表示时两者不一样。
* 得到控制权（`Effect.control`）：「直到结束阶段」「直到下次的结束阶段」在建模的回合之外，相当于这回合一直是自己的。
  组成连锁的时候（比如作为代价解放了灵使）回到原来控制者的怪兽放不下的话，等到连锁开始结算才破坏（`State.regrip`）。
  放的位置在发动时就和对象一起选（真实游戏里结算时才选）；选的那一格结算时已经放不下的话那只怪兽破坏
  （真实游戏里只在主要怪兽区满了时才破坏）。反转效果的对象也要自己的怪兽区放得下（ygopro 里怪兽效果不看这一点，
  放不下的话结算时破坏）。
* 伤害计算后有效果诱发（「伤害计算后」的效果、反转效果、「给与对方战斗伤害时」的效果）的话，要被战斗破坏的怪兽等它们
  处理完才破坏（`State.strike`、`State.battleBreak`），和真实游戏一样。要被战斗破坏的怪兽的持续效果，在它离场之前
  照样适用（ygopro 里从这时起不再适用）。
* 「伤害步骤结束时」的效果（`BattleTime.stop`）：这张卡被战斗破坏的话在墓地里照样诱发（ygopro 的 `aux.dsercon`；
  要这张卡还在场上的写在条件里：`TrigCond.standing`、`TrigCond.outlasts`）。自己得到控制权的对方的怪兽被战斗破坏的话
  不诱发（ygopro 里由持有者发动，对象却是持有者自己场上的怪兽）。
* 效果无效直到那只怪兽离场：变成里侧表示也不恢复（ygopro 里效果无效带 `RESET_TURN_SET`，变成里侧表示时就恢复了，
  再翻开的话反转效果照样处理；模型里还是效果无效，反转效果发动了也不处理）。禁忌的圣杯「直到回合结束」在建模的回合之内就是一直。
* 衍生物：守备表示特殊召唤的衍生物记作这回合已经攻击过（`Monster.attacks` 记作 2，被给了攻击 2 次也用完了；
  守备表示的怪兽本来就不能攻击，
  这回合特殊召唤的也不能自己改成攻击表示），只有对方场上的衍生物被『守备』封禁变成攻击表示、再被自己得到控制权时
  和真实游戏不同（真实游戏里它这回合还可以攻击）。不收录攻击表示特殊召唤、自己选表示形式的衍生物，
  也不收录离场时给与伤害、不能攻击这类带额外限制的衍生物。「1 次只能特殊召唤 1 只」（青眼精灵龙）不建模。
* 看别的卡的诱发效果（`FieldTrig`、`Watch`）：等着发动的时候那只怪兽换了控制者的话不能发动了（`State.watchGone`；
  ygopro 里由新的控制者发动）。得到控制权的怪兽回去时放不下、被规则破坏的话，场上的「怪兽被破坏时」的效果不诱发
  （`State.unseen`）。盖放的永续陷阱卡在怪兽被战斗破坏之后的窗口里发动的话，不能同时发动它的「怪兽被破坏时」的效果
  （ygopro 里可以；连锁诱爆本来就不能在伤害步骤发动）。选发效果在伤害步骤里到了时点、不能在伤害步骤发动的话不诱发。
* 手卡、墓地里把自己特殊召唤的诱发效果（`Rise.on`）：手卡的要在别的诱发效果都发动（或者放弃）之后、诱发即时效果和
  陷阱卡连锁上来之前发动，回合玩家先（ygopro 里手卡的和诱发即时效果一起轮流问，在它们之后也可以连锁）；
  手卡、墓地里一样的卡有几张的话只诱发一次。表示形式在发动时选（`Pend.lies`；ygopro 里结算时才选）。
* 必发的诱发效果现在什么都做不了（没有可以选的对象、什么都破坏不了、卡组不够抽、检索不到卡）的话不发动
  （`State.canTrigger`）；ygopro 里脚本的 `target` 在 `chk==0` 时直接返回真的效果（恶魔驯服者、电气眼镜王蛇、
  暗黑界的刺客 卡其、狂怒大地、地狱治安警察……）照样发动，结算时什么都不做，对手也有对它连锁的机会。
* 「战斗破坏对方怪兽时，给与（回复）那只怪兽的数值」（`TrigEffect.foe`）在诱发时就按被破坏的怪兽算好。
  元素英雄 火焰翼侠、闪光火焰翼侠、异色眼龙的脚本以墓地的那只怪兽为对象，结算时重新算，对象离开了墓地就什么也不做；
  对手连锁把那只怪兽从墓地移走（特殊召唤、除外）的话 ygopro 不给与伤害，模型照样给与。
* 「对方怪兽的攻击让这张卡被战斗破坏时」（`TrigCond.attacked`）只看这张卡的持有者是不是对方（模型里只有回合玩家攻击）。
  ygopro 看的是诱发时攻击的怪兽现在的控制者：自己得到控制权的对方的怪兽攻击、同时被战斗破坏的话，它已经回到对方的墓地，
  条件不成立（得到控制权的魔装战士 火鸟自己攻击、被破坏也是这样），模型里成立。
-/

namespace YuGiOh

/-- 主要怪兽区有 5 格（额外怪兽区另算，见 `Zone`） -/
def maxMonsters : Nat := 5

/-- 哪一方：回合玩家（`mine`）或对手（`opp`） -/
inductive Side where
  | mine
  | opp
  deriving Repr, DecidableEq

def Side.other : Side → Side
  | .mine => .opp
  | .opp => .mine

/-- 种族 -/
inductive Race where
  | aqua | beast | beastWarrior | creatorGod | cyberse | dinosaur | divineBeast | dragon | fairy | fiend
  | fish | illusion | insect | machine | plant | psychic | pyro | reptile | rock | seaSerpent
  | spellcaster | thunder | warrior | wingedBeast | wyrm | zombie
  deriving Repr, DecidableEq

/-- 全部种族（`Tie.fit` 的「种族不同」） -/
def Race.all : List Race :=
  [.aqua, .beast, .beastWarrior, .creatorGod, .cyberse, .dinosaur, .divineBeast, .dragon, .fairy, .fiend,
   .fish, .illusion, .insect, .machine, .plant, .psychic, .pyro, .reptile, .rock, .seaSerpent,
   .spellcaster, .thunder, .warrior, .wingedBeast, .wyrm, .zombie]

/-- 属性 -/
inductive Attribute where
  | dark | divine | earth | fire | light | water | wind
  deriving Repr, DecidableEq

/-- 怪兽卡的种类（`MonsterFilter.type`）：融合怪兽、仪式怪兽、同调怪兽、超量怪兽、连接怪兽、通常怪兽（包括衍生物）、调整
（ygopro 的 `TYPE_FUSION`、`TYPE_RITUAL`、`TYPE_SYNCHRO`、`TYPE_XYZ`、`TYPE_LINK`、`TYPE_NORMAL`、`TYPE_TUNER`），
二重怪兽（`TYPE_DUAL`，`MonsterSpec.gemini`；没有再度召唤的在场上表侧表示时也是通常怪兽），效果怪兽（`TYPE_EFFECT`：
不是通常怪兽，也不是没有效果的额外卡组怪兽、仪式怪兽；效果被无效的也还是，和 `MonsterFilter.fx` 不同） -/
inductive MonType where
  | fusion | ritual | synchro | xyz | link | normal | tuner | gemini | effect
  deriving Repr, DecidableEq

/-- 场上的怪兽是从哪里特殊召唤的（`Monster.sp`；ygopro 的 `IsSummonLocation`）：手卡、卡组、墓地、额外卡组（同调、超量、
连接、融合召唤，额外卡组的灵摆怪兽的灵摆召唤，电子革命）、除外的卡；别的（衍生物，特殊召唤之后变成过里侧表示的怪兽：
还是「特殊召唤的怪兽」，从哪里来的不记得了） -/
inductive Birth where
  | hand | deck | grave | extra | banished | other
  deriving Repr, DecidableEq

/-- 「特殊召唤的怪兽」这样的条件（`MonsterFilter.came`、`FieldFilter.came`、`Control.came`、
`MonsterSpec.sweeps`） -/
inductive Came where
  /-- 不限 -/
  | any
  /-- 特殊召唤的怪兽（ygopro 的 `IsSummonType(SUMMON_TYPE_SPECIAL)`；衍生物也是）。特殊飓风、核成冰人 -/
  | special
  /-- 从额外卡组特殊召唤的怪兽。战友的誓言、光波双颚机 -/
  | extra
  /-- 通常召唤（上级召唤）·盖放的怪兽（ygopro 的 `IsSummonType(SUMMON_TYPE_NORMAL)`）。盾牌猛击 -/
  | normal
  deriving Repr, DecidableEq

/-- 场上的怪兽（`o` 是它的 `Monster.sp`）满足「特殊召唤的怪兽」这样的条件吗 -/
def Came.ok : Came → Option Birth → Bool
  | .any, _ => true
  | .special, o => o.isSome
  | .extra, o => o == some .extra
  | .normal, o => o.isNone

@[simp] theorem Came.ok_any (o : Option Birth) : Came.ok .any o = true := rfl

/-- 现在的攻击力和原本的攻击力的关系（`MonsterFilter.gap`，`State.gapOk`） -/
inductive AtkGap where
  /-- 和原本的攻击力不同。No.103 神葬零娘 暮零、No.33 先史遗产-超兵器 气能、暗黑骑士 盖亚本源 -/
  | changed
  /-- 比原本的攻击力高。性能过剩 -/
  | up
  /-- 原本的攻击力或者原本的守备力是 0（连接怪兽没有守备力，只看攻击力）。死亡甜甜圈 -/
  | zero
  deriving Repr, DecidableEq

/-- 怪兽要满足的条件（「战士族」「地属性」「4 星以上」……）。列表是空的表示不限。
「自己」「对方」都是相对于这张卡的控制者。 -/
structure MonsterFilter where
  races : List Race := []
  /-- 攻击力和原本攻击力的关系（`AtkGap`）。和 `minAtk` 一样，`MonsterFilter.matches` 不看它，只用在破坏的对象
  （`Effect.destroyMonster`）、「全部破坏」（`More.raze`）、什么都不做的对象（`More.aim`）、「攻击力变成……」的对象
  （`State.setHits`）里 -/
  gap : Option AtkGap := none
  attrs : List Attribute := []
  /-- 只限这个系列的怪兽（`Monster.series`）。总剑司令 加特姆士（「剑士」怪兽） -/
  series : Option String := none
  /-- 有 `series` 的话，这个系列的也可以。极星宝 梅金吉奥德（「极神」或「极星」怪兽） -/
  orSeries : Option String := none
  /-- 等级至少是多少 -/
  minLevel : Nat := 0
  /-- 等级最多是多少（12 是没有上限：等级上升之后可以超过 12，`levelMax`）。死之四星瓢虫的「4 星怪兽」是
  `minLevel := 4, maxLevel := 4`（超量怪兽、连接怪兽的等级是 0，选不到）。场上的怪兽看现在的等级（`Monster.level`） -/
  maxLevel : Nat := 12
  /-- 表侧表示的这些属性的怪兽不算；里侧表示的怪兽不看属性。狂怒大地的「里侧表示的怪兽和地属性以外的怪兽」是
  `{ faceDown := true, notAttrs := [.earth] }`（ygopro：`c:IsFacedown() or c:GetAttribute()~=ATTRIBUTE_EARTH`） -/
  notAttrs : List Attribute := []
  /-- 现在的攻击力至少是多少（和平使者、幻奏的音女 唐唐）；只用在「不能宣言攻击」和选攻击力变化的对象里 -/
  minAtk : Nat := 0
  /-- 只限一方的怪兽：`some .mine` 是这张卡的控制者自己，`some .opp` 是对方 -/
  side : Option Side := none
  /-- 里侧表示的怪兽也可以（六芒星之咒缚）；否则只限表侧表示 -/
  faceDown : Bool := false
  /-- 只限这回合召唤、盖放、反转召唤、特殊召唤的怪兽（`Monster.fresh`）；用在「不能宣言攻击」和
  `Chaining.doer` 里。怨灵的湿地带、巨角猛犸、虫惑的落穴 -/
  fresh : Bool := false
  /-- 不是这些种族（麻痹药的「机械族以外的怪兽」） -/
  notRaces : List Race := []
  /-- 只限这些卡名的怪兽（电子护盾的「鹰身女郎」「鹰身女妖三姐妹」） -/
  names : List String := []
  /-- 只限这种表示形式：`some true` 是守备表示（表侧、里侧都算；盾碎、白衣忍者），`some false` 是表侧攻击表示
  （电子化体操员）。以它为对象破坏的效果结算时再看一次（`MonsterFilter.stillOk`） -/
  defense : Option Bool := none
  /-- 只限这种怪兽（融合体驱除装置的融合怪兽、仪式降临封印之书的仪式怪兽、银河风暴的超量怪兽）。以它为对象破坏的效果
  结算时再看一次是不是表侧表示（`MonsterFilter.stillOk`） -/
  type : Option MonType := none
  /-- 有 `type` 的话：或者是这种怪兽。突然回归（融合·同调怪兽） -/
  orType : Option MonType := none
  /-- 只限没有超量素材的怪兽（银河风暴：「没有超量素材的超量怪兽」） -/
  noMats : Bool := false
  /-- 阶级最多是多少（和 `type := some .xyz` 一起）。猫鲨（4 阶以下的超量怪兽） -/
  maxRank : Option Nat := none
  /-- 阶级至少是多少。迅雷之骑士 盖亚龙骑士（5 阶或 6 阶的超量怪兽） -/
  minRank : Nat := 0
  /-- 只限有超量素材的怪兽。超量遮护罩 -/
  mats : Bool := false
  /-- 「这张卡以外的」：发动效果的怪兽自己不算；只用在怪兽的效果的全部破坏（`TrigEffect.destroyMonsters`、
  `MonsterFilter.hits`）、起动效果解放怪兽的代价（`IgnCost.tribute`、`State.ignTributesOk`）和「攻击力（等级）变成……」的对象
  （`State.selfAim`）里。沙尘之恶灵、雷霆终结龙、贯通海鳝、三角蜻蜓龙 -/
  others : Bool := false
  /-- 不是这种怪兽。强制切断（「连接怪兽以外」的表侧表示怪兽） -/
  notType : Option MonType := none
  /-- 除了这些卡名的怪兽。念力跳跃者（「念力跳跃者」以外） -/
  notNames : List String := []
  /-- 只限没有效果的怪兽（`MonsterSpec.normal`、`MonsterSpec.plain`；ygopro 的 `not c:IsType(TYPE_EFFECT)`）。马骨的对价 -/
  noFx : Bool := false
  /-- 只限有效果的、效果没有被无效的怪兽（「效果怪兽」：不是通常怪兽、没有效果的怪兽；ygopro 的
  `aux.NegateEffectMonsterFilter`）。效果遮蒙者、突破技能 -/
  fx : Bool := false
  /-- 衍生物以外的（`Monster.token`）。投人的巨魔（「衍生物以外的通常怪兽」：衍生物也是通常怪兽） -/
  noToken : Bool := false
  /-- 只限特殊召唤的怪兽、从额外卡组特殊召唤的怪兽。特殊飓风、核成冰人、战友的誓言 -/
  came : Came := .any
  /-- 只限上级召唤的怪兽（`Monster.advanced`）。牲祭怀抱的爆弹 -/
  raised : Bool := false
  /-- 不是这个系列的怪兽。废铁搜索鸟（「废铁」怪兽以外） -/
  notSeries : Option String := none
  /-- 以它为对象破坏的效果结算时再看一次：还是表侧表示，等级还在范围里（`MonsterFilter.stillOk`；ygopro 的
  `tc:IsFaceup() and tc:IsLevelBelow(e:GetLabel())`）。碎纸机器人 -/
  held : Bool := false
  deriving Repr, DecidableEq

/-- 表示形式 -/
inductive Position where
  /-- 表侧攻击表示 -/
  | attack
  /-- 表侧守备表示 -/
  | defense
  /-- 里侧守备表示 -/
  | faceDown
  deriving Repr, DecidableEq

/-- 改变表示形式的效果把每种表示形式的怪兽变成什么（只会变成表侧表示，`PosMap.apply`）：`atk` 为真时表侧攻击表示
变成表侧守备表示，`dfn` 为真时表侧守备表示变成表侧攻击表示，`down` 是里侧守备表示的怪兽翻成表侧的哪种表示形式
（`some true` 攻击表示，`some false` 守备表示，`none` 不变；翻开时反转效果诱发）。连接怪兽不能改变表示形式。
伊塔库亚的暴风、重力解除 `{ atk := true, dfn := true }`；地震、进入禁止！No Entry！！、『攻击』封禁 `{ atk := true }`；
卡片反转者 `{ atk := true, dfn := true, down := some true }`；沙漠之光 `{ atk := true, down := some false }`；
太阳之书 `{ down := some true }`。
效果改变表示形式不算手动改变过（ocgcore 只在手动改变表示形式、召唤时加上 `STATUS_CANNOT_CHANGE_FORM`），
攻击的怪兽变成守备表示的话这次攻击中止（`State.attackValid`，ocgcore 的 `STATUS_ATTACK_CANCELED`） -/
structure PosMap where
  atk : Bool := false
  dfn : Bool := false
  down : Option Bool := none
  /-- 只对这个系列的怪兽（选对象时看）。机巧蛤蟆 四六二四（「机巧」怪兽） -/
  series : Option String := none
  /-- 「以另外 1 只……为对象」：不能选发动这个效果的怪兽自己（`State.selfAim`）。恶作剧风之幼龙妖精 -/
  others : Bool := false
  /-- 「这个时候，反转怪兽的效果不发动」：里侧表示的翻开时反转效果不诱发（`State.flipTo` 的 `quiet`；ygopro 的
  `Duel.ChangePosition` 的 `noflip`）。VW-强击虎 -/
  quiet : Bool := false
  /-- 「以攻击对象怪兽为对象」：只能选进行中的战斗的攻击对象（选对象时看）。VWXYZ-神龙强击炮。不取对象的（`Effect.positions`）
  只改变攻击对象（`State.posHits`；天翔之龙骑士 盖亚） -/
  struck : Bool := false
  /-- 里侧表示的对象翻开之后，守备力在这个数值以下的话破坏，不然变回里侧守备表示（`State.acid`；用在 `Effect.repos`）。
  蓄积硫酸的落穴（2000） -/
  acid : Option Nat := none
  /-- 没有会改变表示形式的怪兽，范围里有满足它的怪兽也能发动（`Effect.positions`）。停战协定（效果怪兽） -/
  also : Option MonsterFilter := none
  deriving Repr, DecidableEq

/-- 现在是 `pos` 的怪兽按 `p` 变成什么表示形式（`none`：不变）；不会是里侧表示 -/
def PosMap.apply (p : PosMap) : Position → Option Position
  | .attack => if p.atk then some .defense else none
  | .defense => if p.dfn then some .attack else none
  | .faceDown => p.down.map fun a => if a then .attack else .defense

/-- 效果是哪种卡的效果：魔法卡、陷阱卡、怪兽 -/
inductive FxKind where
  | spell | trap | monster
  deriving Repr, DecidableEq

/-- 一个效果的来源，「不能成为效果的对象」「不会被效果破坏」（`Ward.stops`）、「不受……的效果影响」（`Immune.stops`）
只看这些：发动的一方（持续效果的话是卡的控制者）`who`，是哪种卡的效果 `kind`，`aims`：是取对象的效果 -/
structure Source where
  who : Side
  kind : FxKind
  aims : Bool := false
  /-- 持续效果，不是发动的效果（`Immune.acts`） -/
  lasting : Bool := false
  /-- 有这个效果的卡在场上的编号（怪兽在场上发动的效果：`Link.mon`；持续效果：那张卡）。
  怪兽总是受自己的效果影响 -/
  id : Option Nat := none
  /-- 让怪兽离场，但不是破坏（除外）：「不会被效果破坏」挡不住，「不受……的效果影响」挡得住（`killer`） -/
  ban : Bool := false
  deriving Repr, DecidableEq

/-- 「不受……的效果影响」：`foe` 为真时只有对方的卡的效果，`kinds` 不是空的话只有这几种卡的效果，`acts` 为真时只有
发动的效果（持续效果照样适用）；怪兽自己的效果总是照样适用（`Immune.stops`）。
不受影响的怪兽还是可以成为对象，也可以作为代价、素材（融合、仪式这些效果的素材除外）、被战斗破坏；
不受影响的效果对它什么也不做：不破坏、不除外、不回到手卡、不改变表示形式和控制权、攻击力这些不变化、效果不无效，
场地魔法这些的持续效果也不适用（`State.immuneTo`）。之前已经受到的效果（突进这些）留着。
哪些怪兽不受影响见 `Exempt`（持续效果）、`Pump.immune` 这些（这回合） -/
structure Immune where
  foe : Bool := false
  /-- 天下人 紫炎（陷阱卡）、深海战士（魔法卡）、禁忌的圣枪（魔法·陷阱卡） -/
  kinds : List FxKind := []
  acts : Bool := false
  deriving Repr, DecidableEq

/-- 战斗伤害怎样变化（`Toll.how`） -/
inductive TollHow where
  /-- 「由对方代受」：受伤害的一方不受，另一方受到那个数值的战斗伤害（ygopro 的 `EFFECT_REFLECT_BATTLE_DAMAGE`；
  不是那只怪兽给与的，「给与对方战斗伤害时」的效果不诱发，`Happening.harmed`）。亚马逊剑士、次元壁 -/
  | mirror
  /-- 变成 2 倍（`DOUBLE_DAMAGE`）：有几个也只变一次；和「一半」都有的话不变。军队食人鱼、阿兹特克石像 -/
  | twice
  /-- 变成一半（`HALF_DAMAGE`）：有几个也只变一次。半伤不破 -/
  | half
  /-- 变成 0（`EFFECT_AVOID_BATTLE_DAMAGE`）。天空的圣域 -/
  | zero
  /-- 不是 0 的话变成 `n`（2 倍、一半之后；有几个的话是最小的）。心眼之祭殿、心眼之矛（1000） -/
  | fixed (n : Nat)
  /-- 变成有这个变化的怪兽的原本攻击力（和 `fixed` 一样）。潜艇机人、音速射手 -/
  | orig
  deriving Repr, DecidableEq

/-- 战斗伤害的变化只管哪些战斗（`Toll.on`；`m` 是有这个变化的怪兽） -/
inductive TollOn where
  | any
  /-- `m` 被攻击的时候。阿兹特克石像 -/
  | attacked
  /-- 直接攻击的时候。军队食人鱼 -/
  | direct
  /-- 用「可以直接攻击」的效果直接攻击的时候：对方场上有怪兽，`m` 只有 1 个这样的效果（`State.leaps`；ygopro 的
  `GetEffectCount(EFFECT_DIRECT_ATTACK)<2`）。假面英雄 暗鬼、潜艇机人 -/
  | leap
  deriving Repr, DecidableEq

/-- **战斗伤害的变化**（`State.tolls`、`State.bill`）：「自己」（`mine`）、「对方」（`foe`）受到的战斗伤害变成 2 倍、一半、
由另一方代受……（`how`）；「自己」是给这个变化的卡的控制者，`rel` 为真时是有这个变化的怪兽的控制者。
怪兽的写在保护里（`Ward.toll`：持续效果 `Shield`，魔法陷阱卡的持续效果 `Aura.ward`，这回合的效果），魔法陷阱卡对玩家的是
`Aura.toll`，这回合对玩家的是 `Player.tolls`，这次战斗的是 `Attack.tolls` -/
structure Toll where
  how : TollHow
  mine : Bool := false
  foe : Bool := false
  on : TollOn := .any
  /-- 只管这只怪兽给与的（ygopro 的 `EFFECT_CHANGE_BATTLE_DAMAGE` 只看给与伤害的怪兽；不写的话是这只怪兽进行的战斗的，
  `EFFECT_CHANGE_INVOLVING_BATTLE_DAMAGE`）。背信圣徒 森厄狼母、心眼之矛 -/
  deals : Bool := false
  rel : Bool := false
  /-- 是谁的效果：这回合的效果结算时记下（`Ward.signed`），对象可以是对方的怪兽。半伤不破。卡的效果里不写 -/
  «by» : Option Side := none
  deriving Repr, DecidableEq

/-- 一种保护：「不会被战斗破坏」（`battle`），「不能成为效果的对象」（`target`），「不会被效果破坏」（`destroy`）；
贯穿（`drill`、`double`）、战斗伤害的变化（`toll`）也写在这里：和保护一样，由怪兽、魔法陷阱卡的持续效果或者这回合的效果
给满足条件的怪兽。
后两种只对一部分效果（`Ward.stops`）：`foe` 为真时只对对方的效果（ygopro 的 `aux.tgoval`、`aux.indoval`）；
`kinds` 不是空的话只对这几种卡的效果；`loose` 为真时只对不取对象的效果。
哪些怪兽有这种保护见 `Shield`（怪兽的持续效果）、`Aura.ward`（魔法陷阱卡的持续效果）、`Effect.ward`（这回合）。
只管破坏和取对象：除外、回到手卡、改变控制权、解放、不取对象的别的效果照样适用 -/
structure Ward where
  battle : Bool := false
  target : Bool := false
  destroy : Bool := false
  foe : Bool := false
  /-- 冰结界的御庭番（怪兽的效果）、暗之侯爵 彼列（魔法·陷阱卡的效果）、翡翠骑士（陷阱卡的效果） -/
  kinds : List FxKind := []
  /-- 异次元龙（「不会被不以这张卡为对象的魔法·陷阱卡的效果破坏」） -/
  loose : Bool := false
  /-- 这只怪兽进行战斗的话，它的控制者不受战斗伤害（`Monster.takes`；只用在这回合的保护里，ygopro 给那只怪兽的
  `EFFECT_AVOID_BATTLE_DAMAGE`）。护罩共鸣者、死灵防御者、耳边风风鸟 -/
  calm : Bool := false
  /-- 贯穿：这只怪兽攻击守备表示怪兽的话，给与攻击力超过那个守备力的数值的战斗伤害（`State.piercingOf`；ygopro 的
  `EFFECT_PIERCE`）。激昂的牛头人（自己场上的兽族·兽战士族·鸟兽族怪兽）、H-火热之心（这回合） -/
  drill : Bool := false
  /-- 贯穿，给与的是那个数值的 2 倍（`State.drillTwice`；ygopro 的 `DOUBLE_DAMAGE`；写的时候 `drill` 也是真）。青眼混沌极龙 -/
  double : Bool := false
  /-- 这只怪兽进行的战斗的战斗伤害的变化（`State.tollsOf`） -/
  toll : Option Toll := none
  /-- 这回合自己的效果给自己的，效果被无效的话消失（`Monster.negate`；ygopro 的 `RESET_DISABLE`）。No.73 激泷神 渊涛 -/
  own : Bool := false
  deriving Repr, DecidableEq

/-- 这回合的效果给怪兽的保护记下是谁的效果（`Toll.by`） -/
def Ward.signed (who : Side) (w : Ward) : Ward :=
  match w.toll with
  | some t => { w with toll := some { t with «by» := some who } }
  | none => w

/-- 「受到的伤害变成 0」（ygopro 的 `EFFECT_CHANGE_DAMAGE`，`State.unhurt`）：效果给与的伤害变成 0；`battle` 为真时战斗伤害
也变成 0；`foe` 为真时只管对方的卡给与的（ygopro 看 `rp`；战斗伤害总是对方的怪兽给与的）。
和「不受战斗伤害」（`Player.noBattleDamage`，ygopro 的 `EFFECT_AVOID_BATTLE_DAMAGE`）不一样：伤害计算照样算出战斗伤害，
给与的时候才变成 0，所以「自己受到战斗伤害的伤害计算时」的卡（栗子球）照样能发动（`State.takesBattleDamage`） -/
structure NoHurt where
  battle : Bool := true
  foe : Bool := false
  deriving Repr, DecidableEq

/-- 管这种伤害吗：`battle` 是战斗伤害，`own` 是自己的卡给与的 -/
def NoHurt.covers (h : NoHurt) (battle own : Bool) : Bool := (h.battle || !battle) && !(h.foe && own)

/-- 这回合自己不受伤害的效果（`Effect.relief`）：受到的伤害变成 0（`hurt`，`Player.noHurts`），不受战斗伤害（`avoid`，
`Player.noBattleDamage`），自己的怪兽不会被战斗破坏（`calm`，`Player.battleProtected`；不受效果影响的怪兽也一样，
ygopro 的 `EFFECT_FLAG_IGNORE_IMMUNE`），自己场上满足条件的怪兽的保护（`field`，`Player.shelters`），发动效果的怪兽自己的
保护（`me`，`Monster.wards`；还在场上才有）、守备力上升 `dfn`（不是 0 的话：那只怪兽还表侧表示在场上，才处理整个效果）。
战斗伤害的变化也写在这里：这回合的（`turn`，`Player.tolls`）、这次战斗的（`now`，`Attack.tolls`）。
绒儿的魔法阵、羽翼棉花（效果伤害）、同调障壁（全部伤害）、神圣生命防护罩（对方的卡的伤害，`calm`）、
羽翼栗子球（`avoid`）、英豪挑战者 剑盾兵（`avoid`、`field`）、甲化铠骨骼（全部伤害，`me`）、钢铁巨兵（`dfn` 是 1000） -/
structure Relief where
  hurt : Option NoHurt := none
  avoid : Bool := false
  calm : Bool := false
  field : Option (MonsterFilter × Ward) := none
  me : Option Ward := none
  dfn : Nat := 0
  /-- No.72 行列怪兽 战车之飞车（对方受到的变成一半） -/
  turn : Option Toll := none
  /-- 次元壁、No.54 反骨斗士 狮心（由对方代受） -/
  now : Option Toll := none
  deriving Repr, DecidableEq

/-- 这回合的保护（`Effect.ward`）给哪些怪兽 -/
inductive WardFor where
  /-- 自己场上满足 `f` 的怪兽（`Player.shelters`）：结算之后才上场的、才满足条件的也有。
  海龙神的加护、我我我防御、No.12 机甲忍者 红影、红莲守卫者 -/
  | field (f : MonsterFilter)
  /-- 自己场上现在满足 `f` 的怪兽（`Monster.wards`；发动时至少要有 1 只）。亚马逊童军 -/
  | now (f : MonsterFilter)
  /-- 以场上 1 只满足 `f` 的怪兽为对象（`Monster.wards`；哪一边的看 `f.side`，半伤不破、鬼计雪人双方的都行）；`turn` 为真时要是攻击表示、能变成守备表示的，
  先变成表侧守备表示。幻兽 雷霆飞马；机装天使 引擎天兵（`turn`）。`blunt` 为真时要还能进入战斗阶段
  （`State.canEnterBP`）、以还没有贯穿的怪兽为对象（`State.piercingOf`）：娱乐伙伴 尖刺鹰；`up` 为真时结算时还要表侧表示：
  武神器-尾羽张（`blunt` 也有） -/
  | one (f : MonsterFilter) (turn : Bool) (blunt up : Bool := false)
  deriving Repr, DecidableEq

/-- 魔法卡的种类：通常、速攻、永续、装备、场地、仪式魔法（`ritual`：和通常魔法一样发动、结算后送去墓地） -/
inductive SpellType where
  | normal | quick | continuous | equip | field | ritual
  deriving Repr, DecidableEq

/-- 陷阱卡的种类 -/
inductive TrapType where
  | normal | counter | continuous
  deriving Repr, DecidableEq

/-- 选卡的条件里，卡的种类 -/
inductive CardSort where
  /-- 怪兽卡，要满足 `CardFilter` 里怪兽的条件（默认） -/
  | monster
  /-- 魔法卡；`some t` 只限这种魔法卡（星球改造：场地魔法；名工 虎铁：装备魔法） -/
  | spell (t : Option SpellType)
  /-- 陷阱卡；`some t` 只限这种陷阱卡（通常陷阱、永续陷阱、反击陷阱） -/
  | trap (t : Option TrapType)
  /-- 魔法卡或者陷阱卡（虹之桥梁：「宝玉」魔法陷阱卡） -/
  | spellTrap
  /-- 哪种卡都可以；是怪兽卡的话要满足怪兽的条件（卡通目录：「卡通」卡） -/
  | any
  /-- 仪式怪兽或者仪式魔法卡（ygopro 的 `IsType(TYPE_RITUAL)`），怪兽要满足怪兽的条件。
  万手神（检索）、遗式纹身者（墓地的「遗式」仪式怪兽或者仪式魔法卡） -/
  | rite
  deriving Repr, DecidableEq

/-- 怎样特殊召唤的：效果（死者苏生、从卡组·手卡·墓地特殊召唤），融合召唤（融合魔法的效果），
同调、超量、连接召唤，灵摆召唤（`extra` 为真时是从额外卡组表侧表示的灵摆怪兽），
召唤规则的特殊召唤（`MonsterSpec.proc`，电子龙；从额外卡组的是 `contact`），仪式召唤（仪式魔法的效果，`Effect.ritual`），
效果从额外卡组特殊召唤、不当作融合召唤这些（`extra`：电子革命，`Effect.fromExtra`）。
融合、同调、超量、连接召唤都是从额外卡组特殊召唤 -/
inductive SpHow where
  | effect
  | extra
  | fusion
  | ritual
  | synchro
  | xyz
  | link
  | pendulum (extra : Bool)
  | proc
  /-- 接触融合：把写着的怪兽作为代价离场，从额外卡组用召唤规则特殊召唤（`MonsterSpec.far`），不是融合召唤。
  大地新宇侠、XYZ-神龙炮 -/
  | contact
  deriving Repr, DecidableEq

/-- 从额外卡组特殊召唤 -/
def SpHow.fromExtra : SpHow → Bool
  | .effect => false
  | .pendulum e => e
  | .proc => false
  | .ritual => false
  | _ => true

/-- 怪兽卡的条件里只有少数卡用到的（`CardFilter.only`，`SpecCond.ok`） -/
inductive SpecCond where
  /-- 没有效果的怪兽：通常怪兽，和没有效果的融合、仪式、同调怪兽（`MonsterSpec.plain`）。
  简素融合（没有效果的 6 星以下的融合怪兽） -/
  | plain
  /-- 可以通常召唤、盖放的怪兽（`MonsterSpec.summonable`；ygopro 的 `IsSummonableCard`）。牲祭人偶 -/
  | summonable
  /-- 卡上写着的融合素材里有卡名是 `name` 的怪兽，或者写着「`series` 系列的怪兽」的融合怪兽
  （ygopro 的 `IsMaterialListSetCard`）。电子革命（以「电子龙」怪兽为融合素材的融合怪兽） -/
  | lists (name series : String)
  /-- 灵魂怪兽（`MonsterSpec.spirit`）。荒魂（检索）、大和神（除外） -/
  | spirit
  /-- 调整（`MonsterSpec.tuner`）。强化调整龙（场上的表侧表示的调整）、打捞战士（手卡、墓地的调整） -/
  | tuner
  /-- 仪式怪兽（`MonsterSpec.ritual`）。占术姬 水晶球水精（从卡组、墓地加入手卡） -/
  | ritual
  /-- 二重怪兽（`MonsterSpec.gemini`）。双蝎（手卡）、化合兽 氢素鹰（墓地） -/
  | gemini
  /-- 等级或者阶级正好是 `n`。卫星闪灵·蓝色喷流灵、卫星闪灵·喷流灵（2） -/
  | levelRank (n : Nat)
  /-- 「连接怪兽以外的怪兽」。电脑网恢复（自己墓地） -/
  | noLink
  /-- 「灵摆怪兽以外的怪兽」。娱乐伙伴 手艺魔术家（解放的「娱乐伙伴」怪兽） -/
  | noPendulum
  /-- 效果怪兽（不是通常怪兽，也不是没有效果的怪兽；墓地的二重怪兽当作通常怪兽，`Card.lying`）。救魔之标（自己墓地） -/
  | effect
  /-- 「调整以外的怪兽」。薰风鹰（卡组的「薰风」怪兽） -/
  | noTuner
  /-- 灵摆怪兽（有灵摆刻度，`MonsterSpec.scale`）。娱乐伙伴 士兵虎、娱乐伙伴 俊侍狮虎（从卡组加入手卡） -/
  | pendulum
  /-- 反转怪兽（`MonsterSpec.isFlip`；ygopro 的 `TYPE_FLIP`）。里风之精灵（卡组）、深渊的暗杀者（自己墓地） -/
  | flip
  /-- 「必须用「……」特殊召唤」的怪兽（`MonsterSpec.only`）。暗黑神召（「暗黑融合」） -/
  | heeds (name : String)
  /-- 不能通常召唤·盖放的怪兽（`SpecCond.summonable` 以外的）。极超之龙辉巧（誓约的例外） -/
  | special
  /-- 攻击力或者守备力是 `n`。电子龙·次代星（2100） -/
  | stat (n : Nat)
  /-- 攻击力和守备力加起来是 `n`（连接怪兽没有守备力，不满足）。魂之造型家（`Tie.total`） -/
  | total (n : Nat)
  /-- 连接 `n` 以上的连接怪兽。转生炎兽 捻角山羊（3） -/
  | links (n : Nat)
  /-- 这几种怪兽中的一种（`MonsterSpec.madeBy`；只有一种的话用 `CardFilter.how`）。淘气仙星·胡蒂（融合·连接怪兽） -/
  | kinds (ks : List SpHow)
  /-- 「额外卡组的怪兽以外的怪兽」（不是融合、同调、超量、连接怪兽；ygopro 的 `not IsExtraDeckMonster`）。
  淘气仙星的花束（回到手卡的「淘气仙星」怪兽） -/
  | main
  /-- 「攻击力和守备力数值相同」的怪兽（卡上写着数值的，连接怪兽没有守备力；ygopro 的 `aux.AtkEqualsDef`）。
  机巧蛙-磐盾多迩具久 -/
  | even
  deriving Repr, DecidableEq

/-- 手卡、卡组里的卡要满足的条件：卡的种类（`sort`，默认是怪兽卡），怪兽卡的条件（「攻击力 1500 以下的地属性怪兽」
「3 星怪兽」「5 星以上的通常怪兽」，看的是卡上原本的数值），卡名，系列（「「元素英雄」怪兽」「「卡通」卡」），
「除了……以外」的卡名。列表是空的表示不限。 -/
structure CardFilter where
  races : List Race := []
  attrs : List Attribute := []
  minLevel : Nat := 0
  /-- 等级最多是多少（12 是没有上限，`levelMax`） -/
  maxLevel : Nat := 12
  /-- 攻击力最多是多少 -/
  maxAtk : Option Nat := none
  /-- 守备力最多是多少 -/
  maxDef : Option Nat := none
  /-- 守备力至少是多少，和 `maxDef` 一起写才看（「守备力 200 的怪兽」：`maxDef := some 200, minDef := 200`）。
  炎狱妖猴、炎狱反击、岚龙 -/
  minDef : Nat := 0
  /-- 攻击力至少是多少（后被称为龟的神「攻击力 1800 以下的怪兽不能特殊召唤」的例外是 `minAtk := some 1801`） -/
  minAtk : Option Nat := none
  /-- 攻击力是「?」的怪兽也算满足 `maxAtk`、`minAtk`。平时它在手卡、卡组、墓地里两样都不满足（ygopro 的 `IsAttackBelow`、
  `IsAttackAbove` 都不成立：三眼怪不能检索它），所以两只龟的禁令对它不起作用（写成例外的话要算满足） -/
  orAny : Bool := false
  /-- 不是这些属性（正义盟军 D.D.阻隔虫「光属性怪兽不能特殊召唤」的例外是 `notAttrs := [.light]`） -/
  notAttrs : List Attribute := []
  /-- 卡名是这个（「同名卡」） -/
  name : Option String := none
  /-- 有 `name` 的话，这个卡名的也可以。世界末日（「破灭之女神 露茵」或者「终焉之王 迪米斯」）。没有 `name`、有 `series`
  的话，不属于这个系列、卡名是这个的也可以。白之圣女 艾克莉西娅（「相剑」怪兽或者「阿不思的落胤」） -/
  orName : Option String := none
  /-- 只限通常怪兽（`MonsterSpec.normal`）。古之规则、召唤师的技艺 -/
  normal : Bool := false
  /-- 只限这个系列的卡（`Card.series`）。E-紧急呼唤（「元素英雄」怪兽）、卡通目录（「卡通」卡） -/
  series : Option String := none
  /-- 有 `series` 的话，这个系列的也可以。加速之光、银河远征（「光子」或「银河」怪兽） -/
  orSeries : Option String := none
  /-- 卡的种类。魔法陷阱卡只看卡名和系列，不看上面怪兽的条件 -/
  sort : CardSort := .monster
  /-- 「除了……以外」：这些卡名的卡不能选。子狸 当当（除了「子狸 当当」以外的 2 星兽族怪兽）、
  武器召唤师（除了「精灵剑士」「冥界的番人」……以外的「守护者」卡） -/
  except : List String := []
  /-- 只限这种怪兽（`MonsterSpec.madeBy`）：融合怪兽（`.fusion`）、同调怪兽（`.synchro`）、超量怪兽（`.xyz`）、
  连接怪兽（`.link`）、仪式怪兽（`.ritual`）。精神同调波（同调怪兽）、世代之力（超量怪兽） -/
  how : Option SpHow := none
  /-- 阶级（`MonsterSpec.rank`）至少是多少的超量怪兽；0：不看。超量爆发（6 阶以上的超量怪兽） -/
  minRank : Nat := 0
  /-- 另外还要满足的条件（`SpecCond`）。简素融合、牲祭人偶、电子革命 -/
  only : Option SpecCond := none
  /-- 「1 只「恐龙摔跤手」怪兽或者 1 张「恐龙摔跤世界」」：从卡组检索、从卡组送去墓地、以墓地（除外状态）的卡为对象
  加入手卡（`Effect.recover`，毛绒动物·兔子）的话，这个卡名的卡也可以，不看上面
  别的条件（`CardFilter.takes`；别的效果不看这一项）。恐龙摔跤手·西斯特玛剑龙、绚岚之风神 -/
  also : Option String := none
  deriving Repr, DecidableEq

/-- 「发动的回合，自己不能……」（誓约）：这回合已经做过这件事的话不能发动；发动之后，这回合自己不能做这件事
（发动被无效的话，这个限制也不算）。只限制发动的一方。魔法陷阱卡（`Card.oath`）和怪兽的起动效果
（`IgnAbility.oath`）都有 -/
structure Oath where
  /-- 不能特殊召唤（同调、超量、连接召唤和效果的特殊召唤都不行）。黑羽之宝札 -/
  noSpecial : Bool := false
  /-- 「除了……以外不能特殊召唤」：不能特殊召唤的只是不满足这个条件的怪兽（`noSpecial` 为真时才有意义）；
  这回合已经特殊召唤过的怪兽都满足的话也还能发动。独奏的第1乐章（「幻奏」怪兽）、
  幻奏的音姬 天才之莫扎特（光属性怪兽） -/
  spExcept : Option CardFilter := none
  /-- 「除了超量召唤以外不能特殊召唤」：用这些方法的特殊召唤不受限制（`noSpecial` 为真时才有意义）。
  我我我学园的紧急联络网（`[.xyz]`）；「除了从额外卡组以外」是 `[.fusion, .synchro, .xyz, .link, .pendulum true]`；
  「除了灵摆召唤以外」是 `[.pendulum false, .pendulum true]`（金满之壶） -/
  spHows : List SpHow := []
  /-- 「不能把其他的怪兽特殊召唤」「除了这张卡的效果以外」：这张卡（这个效果）自己结算时的特殊召唤不受这个限制
  （`State.lift`）。这回合已经特殊召唤过的怪兽照样要看（发动前的条件里不算例外） -/
  spSelf : Bool := false
  /-- 只限制从额外卡组的特殊召唤（「不能从额外卡组特殊召唤」，`noSpecial` 为真时才有意义） -/
  spExtra : Bool := false
  /-- 不能进行战斗阶段。休战增援 -/
  noBattle : Bool := false
  /-- 不能通常召唤、盖放。加速之光 -/
  noNormal : Bool := false
  /-- 不能通常召唤（表侧表示）、反转召唤，可以盖放。替罪羊、迷途的羔羊（「不能把怪兽召唤·反转召唤·特殊召唤」，
  和 `noSpecial`、`spSelf` 一起） -/
  noSummon : Bool := false
  /-- 不能宣言攻击（可以进入战斗阶段；ygopro 的 `EFFECT_CANNOT_ATTACK_ANNOUNCE`）。齿轮齿轮钻地人 -/
  noDeclare : Bool := false
  /-- 「除了……以外的自己的怪兽不能攻击」：满足这个条件的怪兽才能攻击（ygopro 的 `EFFECT_CANNOT_ATTACK`，
  已经宣言的攻击也停下来：`State.attackable`）。星因士 河鼓二（「星骑士」怪兽） -/
  atkOnly : Option CardFilter := none
  deriving Repr, DecidableEq

/-- 有限制（不是什么都不限制的誓约） -/
def Oath.any (o : Oath) : Bool :=
  o.noSpecial || o.noBattle || o.noNormal || o.noSummon || o.noDeclare || o.atkOnly.isSome

/-- 召唤无效的卡另外还能无效什么的发动（`SumWhen.alt`） -/
inductive NegAlt where
  /-- 只能无效召唤。升天之角笛、黑角笛、混沌落穴 -/
  | none
  /-- 魔法·陷阱卡的发动（哪一方的都可以）。神之宣告、布朗宁力、花粉症 -/
  | spellTrap
  /-- 怪兽的效果的发动。神之通告 -/
  | monster
  /-- 包含特殊召唤怪兽效果的魔法·陷阱卡、怪兽的效果的发动（`Effect.spSummons`）。神之警告 -/
  | summons
  /-- 魔法·陷阱卡、怪兽的效果的发动，哪种都可以。神之忠告 -/
  | both
  deriving Repr, DecidableEq

/-- 「怪兽召唤之际」的时点（`Trigger.summoning`）：哪几种召唤（`SumKind`）可以无效，`opp` 为真时只限对方的召唤，
`single` 为真时只限正好 1 只怪兽的召唤（黑角笛），`alt` 是另外还能无效的发动（神之宣告：魔法·陷阱卡的发动） -/
structure SumWhen where
  normal : Bool := true
  flip : Bool := true
  special : Bool := true
  opp : Bool := false
  single : Bool := false
  alt : NegAlt := .none
  deriving Repr, DecidableEq

/-- 「以……为对象的……发动时」（`Chaining.aims`）：连锁上最后一环的对象（`State.shots`）是什么 -/
inductive Aimed where
  /-- 对象里有场上的满足 `f` 的怪兽（「对方」「自己」都是相对于发动的一方）；`only` 为真时正好以这 1 只怪兽为对象，
  没有别的对象。暗之幻影、精神界恶魔（`only`） -/
  | mon (f : MonsterFilter) (only : Bool := false)
  /-- 对象里有场上的卡；`only` 为真时正好以场上的 1 张卡为对象。椿姬 提泰妮娅、自然地星狮（`only`） -/
  | field (only : Bool := false)
  /-- 对象里有发动的一方场上、墓地、除外状态的卡。圣刻天龙-九神龙 -/
  | own
  /-- 对象里有发动的一方场上的卡；`sets` 为真时只看魔法·陷阱卡。航空母舰机人（`sets`） -/
  | mine (sets : Bool := false)
  /-- 对象里有墓地的卡。英雄规则2 -/
  | grave
  /-- 对象里有发动的一方场上的卡，它是满足 `f` 的表侧表示的卡，或者是里侧表示的卡（怪兽、魔法·陷阱卡都可以）。
  神碑之翼 穆宁（「神碑」卡、盖放的卡） -/
  | ownOr (f : CardFilter)
  deriving Repr, DecidableEq

/-- 发动效果的卡，发动的时候在哪里（`Link.place`；ygopro 的 `CHAININFO_TRIGGERING_LOCATION`） -/
inductive Place where
  | field
  | hand
  | grave
  /-- 别的地方（除外状态） -/
  | away
  deriving Repr, DecidableEq

/-- 「破坏场上的卡的效果发动时」（`Deed.wrecks`）：那个效果要破坏的卡（`State.perils`；ygopro 的
`Duel.GetOperationInfo(ev,CATEGORY_DESTROY)`）里，场上的、满足这些条件的至少 `least` 张 -/
structure Harm where
  /-- 只算要发动的一方场上的卡。星光大道、反大革命 -/
  own : Bool := false
  /-- `some true`：只算怪兽；`some false`：只算魔法·陷阱卡。我身作盾（怪兽）、阿努比斯的裁决（魔法·陷阱卡） -/
  prey : Option Bool := none
  least : Nat := 1
  /-- 无效并破坏的效果不算：`some false` 是无效「卡的发动」的不算（星尘龙），`some true` 是全部不算 -/
  noNeg : Option Bool := none
  /-- 不在场上的（要被无效并破坏的手卡的怪兽、召唤被无效的怪兽）也算。六尺琼勾玉 -/
  raw : Bool := false
  /-- 要破坏的正好 1 张。王家的诅咒 -/
  sole : Bool := false
  deriving Repr, DecidableEq

/-- 「包含……效果的卡的效果发动时」（`Chaining.does`、`Deed.ok`）：那个效果做什么。ygopro 看脚本里登记的
`CATEGORY_*`，模型里看效果本身（和接着处理的效果） -/
inductive Deed where
  /-- 破坏场上的卡。星尘龙、我身作盾 -/
  | wrecks (h : Harm)
  /-- 给与伤害（`me` 为真时：给与要发动的一方伤害）。生命协调体、废品栗子球（`me`） -/
  | hurts (me : Bool)
  /-- 从卡组把卡加入手卡（抽卡也算）、从卡组特殊召唤、从卡组送去墓地。灰流丽 -/
  | digs
  /-- 把墓地的卡加入手卡、回到卡组、除外，从墓地特殊召唤。屋敷童 -/
  | robs
  /-- 把怪兽的召唤无效。角笛粉碎 -/
  | foils
  /-- 特殊召唤怪兽（`Effect.spSummons`，把自己特殊召唤的效果也算）。珠泪哀歌族·鲁莎卡人鱼 -/
  | calls
  /-- 让发动的一方丢弃自己的手卡（`Effect.rakes`）。守墓的监视者 -/
  | rakes
  /-- 把怪兽的召唤无效，或者把魔法·陷阱卡的发动无效。失速倒转 -/
  | denies
  deriving Repr, DecidableEq

/-- **这次发动怎么来的、什么时候发动的**（`Chaining.cue`、`Cue.ok`）：前三种发动时记在那一环上（`Link.cues`） -/
inductive Cue where
  /-- 支付了基本分发动的（代价是支付基本分；ygopro 的 `EVENT_PAY_LPCOST`）。现金返还 -/
  | lp
  /-- 取除了发动的怪兽自己的超量素材发动的（ygopro 的 `EVENT_DETACH_MATERIAL`）。纹章的记录 -/
  | mats
  /-- 怪兽特殊召唤成功时诱发的怪兽的效果（这张卡自己的、看别的怪兽的都算；ygopro 的 `re:GetCode()==
  EVENT_SPSUMMON_SUCCESS`）。燕返 -/
  | landed
  /-- 在伤害步骤里发动的。真剑胜负 -/
  | inStep
  /-- 在要发动的一方的怪兽向对方怪兽攻击宣言的时候发动的（ygopro 的 `Duel.CheckEvent(EVENT_ATTACK_ANNOUNCE)`）。
  纠错小松狮 -/
  | clash
  /-- 反转召唤的怪兽的反转效果（`Monster.flipUp`；`Did.flipped`）。伤炎星-狼武松 -/
  | flipped
  deriving Repr, DecidableEq

/-- 「……发动时」的时点（`Trigger.chaining`）：连锁上最后一环是什么样的发动。卡的发动（魔法·陷阱卡、发动到灵摆区的
灵摆怪兽卡：`Link.card` 是这张卡）要满足 `card`，怪兽的效果的发动（`Link.card` 是 `none`）要 `monster` 为真，
魔法·陷阱卡的别的效果要 `other` 为真。
陷阱干扰阵、铠甲破坏、魔力终了宣告、王宫的陷落、反击反击、羽翼之风、威风堂堂、猛力反击 -/
structure Chaining where
  /-- 只限对方的发动 -/
  opp : Bool := false
  /-- 能响应的卡的发动：发动的卡满足的条件（`none`：不响应卡的发动） -/
  card : Option CardFilter := none
  /-- 也响应怪兽的效果的发动 -/
  monster : Bool := false
  /-- 也响应不是卡的发动的魔法·陷阱卡的效果（从墓地发动的、离场时诱发的：`Link.spellFx`）。红莲守卫者（「卡的效果」） -/
  other : Bool := false
  /-- 只在战斗阶段（ygopro：`ph>PHASE_MAIN1 and ph<PHASE_MAIN2`） -/
  battle : Bool := false
  /-- 伤害计算时不能发动（陷阱干扰阵：`ph>=PHASE_BATTLE_START and ph<=PHASE_DAMAGE`） -/
  notCalc : Bool := false
  /-- 伤害步骤（`State.inDamage`）不能发动：不是反击陷阱、只把效果无效的卡（ygopro：没有 `EFFECT_FLAG_DAMAGE_STEP`）。
  灰流丽、星光大道、虫惑的落穴 -/
  noStep : Bool := false
  /-- 只限取对象的，对象要满足这个条件。力场、图坦假面、暗之幻影 -/
  aims : Option Aimed := none
  /-- 只限从这些地方发动的（`[]`：哪里都可以）。透破拔（手卡·墓地）、骷髅大王（墓地） -/
  spot : List Place := []
  /-- 只限场上满足这个条件的怪兽发动的效果。健忘（对方的攻击表示怪兽）、舍金纳迦（特殊召唤的怪兽）。
  把自己解放作为代价发动的怪兽看它发动时的样子（`Body.mon`）；写了表示形式的（健忘：那只怪兽变成守备表示）要还在场上 -/
  doer : Option MonsterFilter := none
  /-- 发动效果的卡（`State.doerCard`）要满足的条件。超量诛罚（5 星以上的怪兽） -/
  src : Option CardFilter := none
  /-- 只限这样的效果。星尘龙、灰流丽 -/
  does : Option Deed := none
  /-- 发动的一方（`Link.who`）的墓地有和那张卡同名的卡。看破的极意 -/
  twin : Bool := false
  /-- 作为代价丢弃（送去墓地）的手卡要和那张卡是同一种类（怪兽、魔法、陷阱；`State.kinOk`）。神之摄理、梅尔卡巴 -/
  kin : Bool := false
  /-- 只限这样发动的、这时候发动的（`Cue`）。现金返还、纹章的记录、燕返、真剑胜负、纠错小松狮 -/
  cue : Option Cue := none
  deriving Repr, DecidableEq

/-- 自己的怪兽战斗的伤害步骤里才能发动的时点（`Trigger.brawl`、`State.brawlOk`）。攻击对象是里侧表示的话，这时已经翻开了
（`State.brawler`）。黑羽-月影之卡鲁特、欧尼斯特、突进战士 -/
structure Brawl where
  /-- 真：伤害计算时（`Event.damageCalc`；ygopro 的 `EVENT_PRE_DAMAGE_CALCULATE`）；假：伤害步骤开始到伤害计算之前
  （`Event.damageStep`；ygopro 的 `EFFECT_FLAG_DAMAGE_STEP`、`not Duel.IsDamageCalculated()`） -/
  late : Bool := true
  /-- 战斗的自己的怪兽要满足 `f`；`none` 的话不看有没有自己的怪兽在战斗（炸药人） -/
  f : Option MonsterFilter := none
  /-- 和对方的怪兽战斗（直接攻击不行） -/
  foe : Bool := true
  /-- `some true`：自己的怪兽攻击时；`some false`：对方的怪兽攻击时。跃跃节奏、牙城守护者 -/
  atk : Option Bool := none
  /-- 战斗的自己的怪兽的攻击力比对方的怪兽低。九十九斩 -/
  weaker : Bool := false
  /-- 自己要受到战斗伤害（`State.takesBattleDamage`）。炸药人、救援隔行人 -/
  hurt : Bool := false
  deriving Repr, DecidableEq

/-- 卡的效果什么时候能发动（「对方」都是相对于发动的一方） -/
inductive Trigger where
  /-- 没有条件：伤害步骤以外，有优先权的任何时候。通常陷阱、速攻魔法 -/
  | free
  /-- 对方怪兽宣言攻击时（`direct`：只限直接攻击）。神圣防护罩、速攻稻草人。`whose`：谁的怪兽攻击（相对于发动的一方），
  `none` 是哪一方的都可以。心太炮式、自奏圣乐的起音（`none`）。`f`：攻击的怪兽要满足的条件。牲祭怀抱的爆弹
  （上级召唤的怪兽） -/
  | attack (direct : Bool) (whose : Option Side := some .opp) (f : Option MonsterFilter := none)
  /-- 自己的满足 `f` 的怪兽被对方怪兽选择为攻击对象时（攻击宣言时，重新选择了攻击对象时；ygopro 的
  `EVENT_BE_BATTLE_TARGET`）。D-反击（「命运英雄」怪兽）、棘之壁（植物族） -/
  | targeted (f : MonsterFilter)
  /-- 对方通常召唤、反转召唤（`special` 为真时还有规则上的特殊召唤：同调、超量、连接、灵摆召唤，召唤规则的特殊召唤）
  怪兽成功时（`anyone` 为真时哪一方召唤的都可以）。`minAtk` 不是 0 的话，召唤的怪兽里要有一只还表侧表示在场上、
  攻击力 `minAtk` 以上。落穴、奈落的落穴、激流葬、伏兵 -/
  | summon (minAtk : Nat) (special : Bool := false) (anyone : Bool := false)
  /-- 对方怪兽攻击的伤害计算时。栗子球 -/
  | damageCalc
  /-- 陷阱卡发动时。盗贼的七道具 -/
  | trapActivated
  /-- 对方发动魔法、陷阱卡时。魔宫的贿赂 -/
  | oppSpellTrap
  /-- 对方发动陷阱卡时。陷阱处理班 A组 -/
  | oppTrap
  /-- 对方发动魔法卡时。魔力吸收球体 -/
  | oppSpell
  /-- 怪兽的效果发动时（`opp` 为真时只限对方发动的）。死灵骑士、无偿交换、天罚 -/
  | monsterEffect (opp : Bool)
  /-- 魔法卡发动时（哪一方发动的都可以）。魔法干扰阵 -/
  | spellActivated
  /-- 通常召唤成功时诱发的怪兽效果发动时。叠返 -/
  | summonEffect
  /-- 怪兽召唤之际（召唤之际的窗口 `Event.summoning`，只能作为连锁的第 1 环发动），
  或者 `w.alt` 的卡、效果发动时（`SumWhen`）。神之宣告、升天之角笛、黑角笛、神之警告 -/
  | summoning (w : SumWhen)
  /-- 自己的主要阶段、开放状态（没有连锁、没有响应窗口），只能作为连锁的第 1 环：从手卡发动的起动效果
  （速度 1，`MonsterSpec.handTrap`）。守墓的司令官、电虫、傀儡植物 -/
  | main
  /-- 自己场上的满足 `f` 的怪兽被战斗破坏时（`grave` 为真时还要送去了墓地：衍生物、灵摆怪兽不算），
  伤害步骤里战斗破坏之后的窗口（`Event.battleDestroyed`）。英雄标记、子机猎手、黑翼雷电、小道里的牲祭 -/
  | battleDestroyed (f : CardFilter) (grave : Bool)
  /-- 伤害计算时（`Event.damageCalc`），自己要受到 `n` 以上的战斗伤害（哪一方的回合都可以；`State.hurtAtLeast`）。
  体力增强剂 超级Z（ygopro：`Duel.GetBattleDamage(tp)>=2000`） -/
  | hurt (n : Nat)
  /-- 自己的怪兽战斗的伤害步骤里、伤害计算之前或者伤害计算时（`Brawl`）。黑羽-月影之卡鲁特、突进战士 -/
  | brawl (b : Brawl)
  /-- 连锁上最后一环是 `k` 这样的发动时（`Chaining`）。陷阱干扰阵、铠甲破坏、魔力终了宣告、反击反击、威风堂堂 -/
  | chaining (k : Chaining)
  /-- 对方的主要阶段（`battle` 为真时：对方的战斗阶段），别的和 `free` 一样：这一回合只有对手能发动。
  回合玩家要进入战斗阶段的时候，主要阶段的还可以发动（`State.mainEnd`）。效果遮蒙者、命运英雄 匕首人（`battle`） -/
  | foeTurn (battle : Bool)
  deriving Repr, DecidableEq

/-- 战斗破坏的怪兽的哪个数值（`TrigEffect.foe`、`Effect.lost`）：原本攻击力（`half` 为真时一半，小数舍去）、原本守备力、
等级 × `n`（超量、连接怪兽的等级是 0）、原本攻击力和守备力里高的那个（`top`，邪心英雄 业火翼魔）。被破坏的怪兽已经不在场上，ygopro 的 `GetAttack`、`GetDefense`、
`GetLevel` 也就是卡上写的数值（`FoeStat.of`） -/
inductive FoeStat where
  | atk (half : Bool)
  | dfn
  | level (n : Nat)
  | top
  deriving Repr, DecidableEq

/-- 「不能发动……」不能发动的是什么（`Gag.blocks`、`State.gagged`；ygopro 的 `EFFECT_CANNOT_ACTIVATE`、
`Duel.SetChainLimit`）。卡的发动和效果的发动分开写：「不能发动魔法·陷阱卡」不限制在墓地发动的效果 -/
structure Gag where
  /-- 魔法卡的发动（把灵摆怪兽卡放到灵摆区也是） -/
  spells : Bool := false
  /-- 陷阱卡的发动 -/
  traps : Bool := false
  /-- 速攻魔法卡的发动 -/
  quickPlays : Bool := false
  /-- 反击陷阱卡的发动 -/
  counters : Bool := false
  /-- 怪兽的效果（手坑、诱发效果、起动效果、诱发即时效果、在墓地发动的效果） -/
  monsters : Bool := false
  /-- 魔法·陷阱卡的效果（不是卡的发动）：在墓地发动的效果（`GraveFx`），从场上送去墓地时诱发的效果（`LeaveFx`） -/
  spellFx : Bool := false
  deriving Repr, DecidableEq

/-- 「不能对应这张卡的发动（这个效果的发动）把……发动」：这一环是连锁上最后一环的时候，发动它的一方（`mine`）、
对方（`opp`）不能发动什么（`Link.limit`、`State.chainGag`）。只管下一环：别的卡先加入了连锁的话就没有这个限制了
（ygopro 的 `Duel.SetChainLimit`）。冥王结界波（双方的怪兽的效果）、超次元机器人 银河破坏王（对方的魔法·陷阱卡） -/
structure ChainLimit where
  mine : Gag := {}
  opp : Gag := {}
  /-- 「不能把作为对象的卡对应这张卡的发动来发动」：这一环的对象里的盖放的卡（`State.jammed`；双方都一样）。
  夜摄、炎舞-「玉衡」 -/
  aimed : Bool := false
  deriving Repr, DecidableEq

/-- 效果特殊召唤的怪兽的攻击限制（`Monster.limit`；怪兽自己的「发动这个效果的回合不能攻击」也记在这里，
`IgnAbility.noAttack`）：没有（`free`）；「不能直接攻击」（`noDirect`：电子革命、铠龙-武装龙-）；
「不能攻击」（`noAttack`：简易融合、沉默的死者）；「不能作为同调素材」（`noSynchro`：由魔界到现世的死亡导游、混沌之女神；
`Monster.lends`）。直到它离场或者变成里侧表示；是让它特殊召唤的那张卡的效果，
所以怪兽自己的效果被无效也还在。「结束阶段破坏」「结束阶段回到手卡」在这个模型算的一个回合之后，没有写 -/
inductive AtkLimit where
  | free
  | noDirect
  | noAttack
  | noSynchro
  deriving Repr, DecidableEq

/-- 「场上有……的场合才能发动」（`Card.ifControl`）的一个条件：场上满足 `filter` 的卡至少有 `count` 张
（`Player.ctlCount`）。只算表侧表示的卡：怪兽区的怪兽（看卡上原本的数值，`Monster.toCard`）；`filter.sort` 不只是
怪兽的话，魔法与陷阱区里表侧表示的卡（场地魔法、灵摆区的卡也是）也算（ygopro 的 `LOCATION_ONFIELD`）。
千把刀（「黑魔术师」）、黄金色的竹光（「竹光」装备魔法卡）、猛禽突风（「急袭猛禽」卡） -/
structure Control where
  filter : CardFilter := {}
  /-- 至少几张。暗黑灭绝切割（暗属性怪兽 3 只以上）、吊顶（场上的怪兽 4 只以上） -/
  count : Nat := 1
  /-- 对方场上的也算（「场上有……存在的场合」）。流星（「星尘」怪兽）、神罚（「天空圣域」） -/
  both : Bool := false
  /-- 只算表侧攻击表示的怪兽。永火防护罩 -/
  attack : Bool := false
  /-- 只算表侧守备表示的怪兽。借机巧整备藏 -/
  dfn : Bool := false
  /-- 里侧表示的怪兽也算。吊顶（「场上有怪兽 4 只以上」，ygopro 的 `GetFieldGroupCount`）、同调控制（「自己场上没有同调怪兽」：
  脚本不看表示形式）；魔法与陷阱区的卡也是（绚岚之达维：「对方场上没有魔法·陷阱卡」） -/
  faceDown : Bool := false
  /-- 现在的攻击力（`State.atkOf`，不是卡上原本的数值）至少是多少；0：不看。朱罗纪冲击（2500 以上的恐龙族怪兽） -/
  minAtk : Nat := 0
  /-- `minAtk` 看的是现在的攻击力比原本的攻击力高多少（`State.sizeOf`）。笑容药水（只要比原本的高：1） -/
  grown : Bool := false
  /-- 反过来：没有 `count` 张才能发动。同调控制（自己场上没有同调怪兽） -/
  no : Bool := false
  /-- 怪兽区的怪兽只算特殊召唤的、从额外卡组特殊召唤的。战友的誓言（自己场上没有从额外卡组特殊召唤的怪兽） -/
  came : Came := .any
  /-- 不是自己场上的，是对方场上的。光波双颚机（对方场上有从额外卡组特殊召唤的怪兽） -/
  foe : Bool := false
  /-- 数的是**不**满足 `filter` 的卡。妖仙兽的秘技（没有「妖仙兽」怪兽以外的表侧表示怪兽：和 `no` 一起用）；加上 `faceDown`
  的话里侧表示的怪兽一律算不满足。增压（自己场上的怪兽只有机械族「机人」怪兽，里侧表示的「机人」也不行） -/
  rest : Bool := false
  /-- 只数额外怪兽区（`some true`）、主要怪兽区（`some false`）的怪兽。电脑网融合（自己的额外怪兽区没有怪兽） -/
  emz : Option Bool := none
  /-- 只算有超量素材的怪兽。超量复仇（对方场上有持有超量素材的超量怪兽） -/
  mats : Bool := false
  /-- 只算有等级的、场上还有别的表侧表示的同等级怪兽的怪兽（`Player.paired`）。共同战线（「相同等级的怪兽 2 只以上」） -/
  paired : Bool := false
  /-- 不数怪兽，只数魔法与陷阱区的里侧表示的卡（看不到是什么卡，`filter` 不看）。神之忠告（盖放的只有这张卡：不到 2 张） -/
  sets : Bool := false
  /-- 怪兽区的怪兽只算现在的等级和原本的等级不同的（`Monster.shifted`）。翻脸不认人 -/
  shifted : Bool := false
  deriving Repr, DecidableEq

/-- 「墓地有……的场合才能发动」（`Card.ifGrave`，`GraveCond.holds`；后半句、处理的条件也用它：`Follow.piles`、
`Way.piles`）：自己（`opp` 为真时是对方）墓地里满足 `f` 的卡有 `least` 张以上，`most` 不是 `none` 的话最多那么多张 -/
structure GraveCond where
  opp : Bool := false
  f : CardFilter := { sort := .any }
  /-- 墓地墓地的怨恨（对方墓地 8 张以上） -/
  least : Nat := 0
  /-- 狡猾的落穴（自己墓地没有陷阱卡：`some 0`） -/
  most : Option Nat := none
  /-- 同名卡只算 1 张（「卡名不同的」）。红莲地带的飞鹰 -/
  names : Bool := false
  /-- 墓地的怪兽只有满足 `f` 的（「自己墓地的怪兽只有……」）。森之圣兽 绿叶独角兽（兽族，至少 1 只）、毒蛇苏生（爬虫类族，
  没有怪兽也可以） -/
  only : Bool := false
  deriving Repr, DecidableEq

/-! ### 融合召唤的素材从哪里来、到哪里去 -/

/-- 融合召唤的素材在哪里（`Stock.srcs`）：自己的手卡，自己场上，对方场上（只有表侧表示的），自己、对方的墓地，自己除外的卡，
自己的卡组、额外卡组 -/
inductive MatSrc where
  | hand
  | field
  | foe
  | grave
  | foeGrave
  | banished
  | deck
  | extra
  deriving Repr, DecidableEq

/-- 融合召唤的素材到哪里去（`Stock.to`）：送去墓地（一般的融合召唤），除外（奇迹融合），回到卡组（平行世界融合） -/
inductive MatTo where
  | grave
  | banish
  | deck
  deriving Repr, DecidableEq

/-- 融合召唤能用的一批素材（`Melt.stocks`）：在 `srcs` 这些地方的、满足 `f` 的怪兽，作为素材的话按 `to` 离开 -/
structure Stock where
  srcs : List MatSrc
  to : MatTo := .grave
  /-- 只能用这样的怪兽。探物融合（灵摆怪兽）、D-融合（「命运英雄」怪兽） -/
  f : CardFilter := {}
  /-- 最多用几只。电脑网融合（墓地的电子界族连接怪兽 1 只）、绘札融合（卡组的怪兽 1 只） -/
  most : Nat := 99
  /-- 场上有……的场合才能用这一批（`Control.holds`）。影依融合（对方场上有从额外卡组特殊召唤的怪兽的话，卡组的怪兽） -/
  ifs : List Control := []
  /-- `ifs` 里有一个成立就可以。绘札融合（「王后骑士」「国王骑士」「卫兵骑士」的其中任意种） -/
  any : Bool := false
  /-- 自己的基本分比对方少的场合才能用这一批。幽合-幽鬼融合 -/
  behind : Bool := false
  /-- 融合召唤这样的怪兽的场合才能用这一批。召唤魔术（「召唤兽」怪兽的话，自己场上、双方墓地的怪兽） -/
  as : Option CardFilter := none
  /-- 用了 `keyAt` 这些地方的这样的怪兽的场合才能用这一批。古代的机械融合（自己场上的「古代的机械巨人」的话，卡组的怪兽）、
  白之烙印（手卡、场上、墓地的「阿不思的落胤」的话，墓地的怪兽） -/
  key : Option CardFilter := none
  keyAt : List MatSrc := [.field]
  deriving Repr, DecidableEq

/-- **融合召唤的效果用什么素材**（`Effect.fusion`）：不写的话是自己的手卡·场上的怪兽，送去墓地（融合）。
每一个地方的素材属于 `stocks` 里第一个写着那个地方的（`Melt.stock`） -/
structure Melt where
  stocks : List Stock := [{ srcs := [.hand, .field] }]
  /-- 素材里要有这样的怪兽（至少 `needs` 只；`mine` 的话只数自己场上的）。神圣法典（魔法师族）、
  捕食霸种融合（自己场上的暗属性怪兽 2 只以上） -/
  need : Option CardFilter := none
  needs : Nat := 1
  mine : Bool := false
  /-- 素材里要有场上表侧表示的这张卡自己（怪兽的效果）。花骑士团的骏马、幻奏的歌姬 索普拉诺 -/
  me : Bool := false
  /-- 上面那张卡在场上的编号：发动的时候写上（`Effect.named`） -/
  self : Option Nat := none
  /-- 素材最少、最多几只。大融合（3 只以上）、烙印融合（2 只） -/
  least : Nat := 0
  most : Nat := 99
  /-- 融合召唤的怪兽的攻击限制（`Monster.limit`）。赫之烙印、影依的伪典（这回合不能直接攻击） -/
  lim : AtkLimit := .free
  /-- 是哪种卡的效果：不受这种卡的效果影响的场上的怪兽不能作为素材（`State.canMelt`） -/
  kind : FxKind := .spell
  /-- 算是用这个卡名的卡融合召唤：能融合召唤「必须用「……」特殊召唤」的怪兽（`MonsterSpec.only`）。
  暗黑融合、暗黑神召（「暗黑融合」） -/
  calls : Option String := none
  deriving Repr, DecidableEq

/-- **当作超量召唤**，用自己场上的 1 只表侧表示怪兽作为素材，从额外卡组把 1 只超量怪兽重叠在上面特殊召唤
（`Call.rank`，`State.riseOver`）：素材有超量素材的话也变成新的怪兽的超量素材。「升阶魔法」这些、永远的银河、袭击队骑士。
结算时素材要还是自己场上的表侧表示怪兽，不受这种卡（`kind`）的效果影响的话不行（`State.canMelt`） -/
structure RankUp where
  /-- 以自己场上满足它的 1 只表侧表示怪兽为对象；`none` 的话不取对象，素材是发动效果的这张卡自己（袭击队骑士） -/
  aim : Option MonsterFilter := none
  /-- 新的怪兽的阶级比素材的高多少；`none` 是哪种阶级都可以（创造之圣刻印） -/
  step : Option Nat := some 1
  /-- 低 `step` 的也可以。光虫信号、袭击队骑士 -/
  either : Bool := false
  /-- 和素材种族、属性相同。升阶魔法-星光之力 -/
  race : Bool := false
  attr : Bool := false
  /-- 和素材的卡名不同。创造之圣刻印 -/
  rename : Bool := false
  /-- 只能以自己场上的超量怪兽里阶级最高的为对象。升阶魔法-星光之力 -/
  top : Bool := false
  /-- 新的怪兽要是这些系列之一的（空的表示不限；最多两个系列的用 `CardFilter.series`、`CardFilter.orSeries`）。
  袭击队骑士（「幻影骑士团」「急袭猛禽」「超量龙」） -/
  series : List String := []
  kind : FxKind := .spell
  deriving Repr, DecidableEq

/-- 效果怎么从额外卡组特殊召唤（`Effect.fromExtra`） -/
structure Call where
  /-- 当作融合召唤，要是融合怪兽（简易融合、简素融合） -/
  fus : Bool := false
  /-- 攻击的限制（`Monster.limit`） -/
  lim : AtkLimit := .free
  /-- 当作超量召唤，用 1 只怪兽作为素材（`RankUp`） -/
  rank : Option RankUp := none
  /-- 作为素材的那只怪兽的编号：发动的时候写上（对象是 `Effect.bound`，这张卡自己是 `Effect.named`） -/
  self : Option Nat := none
  /-- 特殊召唤的怪兽效果无效（`Monster.negate`；不用素材的）。同调变化、乌合无象 -/
  negate : Bool := false
  /-- 算是用这个卡名的卡特殊召唤（`MonsterSpec.only`；这样特殊召唤的算正规召唤过）。假面变化、假面变化二型、
  形态变化（「假面变化」） -/
  calls : Option String := none
  /-- 只能特殊召唤到额外怪兽区。闪刀姬-零衣（还没有导入） -/
  emz : Bool := false
  deriving Repr, DecidableEq

/-- 以自己场上的怪兽为对象的升阶 -/
def Call.aimed (m : Call) : Bool := m.rank.any (·.aim.isSome)

/-- `x` 的素材属于哪一批：第一个写着 `x` 的 -/
def Melt.stock (m : Melt) (x : MatSrc) : Option Stock := m.stocks.find? (·.srcs.contains x)

/-- `x` 的素材到哪里去（不能用那里的素材的话没有意义） -/
def Melt.toOf (m : Melt) (x : MatSrc) : MatTo := ((m.stock x).map Stock.to).getD .grave

/-- 有素材回到卡组吗：卡组、额外卡组的卡变多（`Effect.growth`） -/
def Melt.sinks (m : Melt) : Bool := m.stocks.any (·.to == .deck)

/-- 素材只从手卡、自己场上来吗：选法不用另外列（`State.effectTargets`） -/
def Melt.near (m : Melt) : Bool := m.stocks.all fun k => k.srcs.all fun x => x == .hand || x == .field

/-- **仪式召唤怎么进行**（`Effect.ritual`）：不写的话是自己手卡的仪式怪兽，解放自己的手卡·场上的怪兽 -/
structure Rite where
  /-- 素材从哪里来、到哪里去，和融合召唤的一样（`Melt`）：手卡·场上的怪兽送去墓地是解放，卡组、额外卡组的送去墓地不是。
  高等仪式术（卡组的通常怪兽）、降魔镜（墓地的「影灵衣」怪兽除外）、机械天使的绝对仪式（墓地的天使族·战士族怪兽回到卡组） -/
  melt : Melt := {}
  /-- 仪式怪兽在自己的哪里（手卡、墓地、卡组）。影灵衣的返魂术（手卡·墓地）、高尚仪式术（卡组） -/
  srcs : List MatSrc := [.hand]
  /-- 素材里要有这样的怪兽，每一个条件至少 1 只。超战士的萌芽（光属性、暗属性） -/
  each : List CardFilter := []
  /-- 不用素材，支付仪式怪兽的等级 × 这么多的基本分（结算时支付，要比自己的基本分少）。遗式的写魂镜（500） -/
  toll : Option Nat := none
  deriving Repr, DecidableEq

/-- 只用手卡·场上的怪兽仪式召唤手卡的仪式怪兽吗：选法都在 `State.ritualTargets` 里 -/
def Rite.near (m : Rite) : Bool :=
  m.srcs == [.hand] && m.melt.stocks.all fun k => k.srcs.all fun x => x == .hand || x == .field

/-- 仪式召唤让局面变大吗：有素材回到卡组，或者仪式怪兽不是从手卡、卡组来的（`Effect.growth`） -/
def Rite.grows (m : Rite) : Bool := m.melt.sinks || !m.srcs.all fun x => x == .hand || x == .deck

/-- 从 `x` 特殊召唤的怪兽记作从哪里特殊召唤的（`Monster.sp`） -/
def MatSrc.birth : MatSrc → Birth
  | .hand => .hand
  | .grave => .grave
  | .deck => .deck
  | .banished => .banished
  | .extra => .extra
  | _ => .other

/-- 素材回到卡组的融合召唤最多用几只素材（`State.fusionOk`；预算按这么多算，`Effect.growth`）。
现在的融合怪兽最多 5 只（五神龙） -/
def maxSunk : Nat := 5

/-- 素材回到卡组的仪式召唤最多用几只素材（`State.ritualOk`；预算按这么多算，`Effect.growth`）：等级最多 12，每只素材至少 1 星，
没有多余的素材（`ritualSum`） -/
def maxRite : Nat := 12

/-- 「场上的……全部回到手卡（卡组）」（`Sweep.back`）一次最多几张：双方各 7 只怪兽、8 张魔法陷阱卡（场地区、灵摆区也算） -/
def maxSwept : Nat := 30

/-- 得到控制权的效果只能选什么样的怪兽（`Take.only`，除了 `MonsterFilter` 以外的条件；`State.takeIf`） -/
inductive TakeIf where
  | any
  /-- 可以通常召唤·盖放的怪兽（`MonsterSpec.summonable`）。洗脑 -/
  | summonable
  /-- 现在的攻击力是 0 的表侧表示怪兽。爬虫妖蛇 -/
  | noAtk
  /-- 现在的守备力是 0 的表侧表示怪兽（连接怪兽没有守备力，不行）。自然飞蝇 -/
  | noDfn
  /-- 里侧守备表示的怪兽。正义盟军 擒敌乌贼 -/
  | faceDown
  deriving Repr, DecidableEq

/-- 控制权怎么转移（`Take.how`） -/
inductive TakeHow where
  /-- 自己得到对方的怪兽：「直到结束阶段」，或者没有写期限（No.11 巨眼） -/
  | plain
  /-- 只要这张卡表侧表示在场上，自己得到对方的怪兽（`Monster.hook`、`State.regrip`）。地灵使 奥丝 这些灵使。
  发动时不看自己的怪兽区放不放得下（ygopro 的 `IsAbleToChangeControler`；`State.takeRoom`） -/
  | hold
  /-- 那只怪兽这回合可以直接攻击（`Monster.direct`）；发动时不看放不放得下。外界异物 -/
  | direct
  /-- 那只怪兽这回合不能攻击，也不能解放（`Monster.noRelease`）。精神操作 -/
  | bound
  /-- 自己的怪兽的控制权交给对方。紫炎的间者 -/
  | give
  deriving Repr, DecidableEq

/-- 得到控制权的效果（`Effect.control`）的条件和做法 -/
structure Take where
  only : TakeIf := .any
  how : TakeHow := .plain
  /-- 结算时不再看条件（`MonsterFilter`、`Take.only`），那只怪兽还在场上就行：No.34 电脑兽 太字节。
  `how` 不是 `plain` 的（灵使、外界异物、精神操作、紫炎的间者）也都不再看（`Take.again`） -/
  loose : Bool := false
  /-- 发动时不看自己的怪兽区放不放得下（和灵使一样，ygopro 的 `IsAbleToChangeControler`）。剑斗调教 -/
  full : Bool := false
  deriving Repr, DecidableEq

/-- 结算时还要再看一次条件吗 -/
def Take.again (h : Take) : Bool := h.how == .plain && !h.loose

/-- 效果从哪里特殊召唤怪兽（`Effect.summonCard`）：自己的手卡、卡组、墓地里写着的几处，结算时选从哪一处拿 -/
structure SummonFrom where
  /-- 可以从手卡 -/
  fromHand : Bool := false
  /-- 可以从卡组 -/
  fromDeck : Bool := false
  /-- 可以从墓地（结算时会让局面「变大」，见 `Effect.safe`） -/
  fromGrave : Bool := false
  /-- 特殊召唤的怪兽效果无效（`Monster.negate`）。缔结契约的龙之战士、黑羽-苍炎之修罗 -/
  negate : Bool := false
  /-- 特殊召唤的怪兽的攻击限制（`Monster.limit`）。速攻旋转、冒牌英雄（不能攻击） -/
  limit : AtkLimit := .free
  /-- 「无视召唤条件」特殊召唤手卡的仪式怪兽（`Card.canCall`）：没有正规召唤过的仪式怪兽也可以，
  这样特殊召唤的不算正规召唤过（`Monster.improper`）。限定解除、仪水镜的幻影术 -/
  ritual : Bool := false
  /-- 特殊召唤的怪兽这回合不受这些效果影响（`Monster.immunes`）。雾动机龙突进 -/
  immune : Option Immune := none
  /-- 守备表示的话是里侧守备表示（`SummonFrom.posOf`）。怒怒怒魔女 -/
  down : Bool := false
  /-- 算是用这个卡名的卡特殊召唤：能特殊召唤「必须用「……」特殊召唤」的怪兽（`MonsterSpec.only`、`Card.heeds`；
  这样特殊召唤的算正规召唤过）。万华镜-华丽的分身-、爆裂模式、骑士的称号 -/
  calls : Option String := none
  /-- 「从场上离开的场合除外」（`Monster.outcast`）。萨卡班盾鱼群、模仿黏土 -/
  out : Bool := false
  /-- 从手卡、卡组选的怪兽，卡名要和自己场上表侧表示的卡不同（`State.newName`）。命运女郎呼召 -/
  fresh : Bool := false
  /-- 从手卡、卡组选的怪兽，攻击力要在刚被战斗破坏的自己的怪兽的攻击力以下（`State.calling`）。布局上钩拳 -/
  under : Bool := false
  deriving Repr, DecidableEq

/-- 从手卡、卡组、墓地特殊召唤（`Effect.summonCard`）的怪兽的表示形式：`pos` 是效果写着的，`d` 是选的（守备表示）。
写着「攻击表示或里侧守备表示」（`pos := none`）、「里侧守备表示」（`pos := some .defense`）的话 `down` 为真；
写着「表侧或里侧守备表示」的是 `pos := some .faceDown`，`d` 为真的话是里侧守备表示 -/
def SummonFrom.posOf (src : SummonFrom) (pos : Option Position) (d : Bool) : Position :=
  if pos == some .faceDown then (if d then .faceDown else .defense)
  else if d then (if src.down then .faceDown else .defense) else .attack

/-- 从手卡。古之规则、光子引导 -/
def SummonFrom.hand : SummonFrom := { fromHand := true }
/-- 从卡组。巨大老鼠、三叉戟战士 -/
def SummonFrom.deck : SummonFrom := { fromDeck := true }
/-- 从手卡或卡组：结算时选手卡的一张或者卡组的一张。网络小龙、三轮车人、紧急瞬间移动 -/
def SummonFrom.handOrDeck : SummonFrom := { fromHand := true, fromDeck := true }
/-- 从卡组或墓地：结算时还可以选自己墓地的一只（连接怪兽要选放在哪一格，不能选）。迅捷河狸 -/
def SummonFrom.deckOrGrave : SummonFrom := { fromDeck := true, fromGrave := true }
/-- 从手卡或墓地。黑魔术的帷幕、加把劲枪兵、娱乐伙伴 助手驴 -/
def SummonFrom.handOrGrave : SummonFrom := { fromHand := true, fromGrave := true }

/-- 双方各自从手卡选卡送去墓地的效果（`Effect.deal`）：双方先各抽 `first` 张（0 或 1），然后各自从手卡选 `lose` 张
丢弃（`discard` 为假时只是送去墓地，不诱发「被丢弃时」的效果），之后双方各抽 `last` 张。`turn` 为真时回合玩家先选，
否则发动的一方先选。`first` 是 1 时没有抽到卡的一方不丢弃；`first` 是 0 时双方的手卡都要够 `lose` 张，不然什么也不做。
暗黑界的取引（各抽 1 张，各丢弃 1 张）、手札断杀（各送 2 张去墓地，各抽 2 张，回合玩家先选） -/
structure Deal where
  first : Nat := 0
  lose : Nat := 1
  discard : Bool := true
  last : Nat := 0
  turn : Bool := false
  deriving Repr, DecidableEq

/-- 双方各自从手卡选卡（`Effect.deal`）的时候先选的一方，`who` 是发动的一方 -/
def Deal.lead (d : Deal) (who : Side) : Side := if d.turn then .mine else who

/-- 「特殊召唤任意数量的……」（`Effect.swarm`）：从自己卡组或手卡特殊召唤任意数量满足条件的怪兽（导入的卡都是同名卡），
最多是怪兽区放得下的只数。结算时一次选好特殊召唤哪几张、各自的表示形式（`Target.many`） -/
structure Swarm where
  /-- 从手卡（否则从卡组）。首领龟 -/
  fromHand : Bool := false
  /-- 可以特殊召唤的怪兽（`CardFilter.name`：同名卡） -/
  f : CardFilter
  /-- 表示形式：`none` 是表侧攻击表示或表侧守备表示（每一只各自选），`some .attack` 只能表侧攻击表示
  （D少年组、巨型病毒），`some .faceDown` 是里侧守备表示（迅捷鼯鼠） -/
  pos : Option Position := none
  /-- 「可以」特殊召唤：结算时可以一只也不特殊召唤，卡组（手卡）里没有、怪兽区没有空位也能发动（巨型病毒、
  迅捷鼯鼠：必发效果，先给与伤害、回复基本分，然后可以特殊召唤）；否则至少特殊召唤 1 只，
  卡组（手卡）里要有、怪兽区要有空位才能发动 -/
  opt : Bool := false
  /-- 先给与对方的伤害。巨型病毒（500） -/
  burn : Nat := 0
  /-- 先回复的基本分。迅捷鼯鼠（1000） -/
  heal : Nat := 0
  /-- 特殊召唤之后，自己受到特殊召唤的只数 × `hurt` 的伤害。D少年组（1000） -/
  hurt : Nat := 0
  /-- 最多特殊召唤几只。机械复制术（2 只） -/
  most : Nat := 5
  /-- 特殊召唤的话至少几只（怪兽区要有这么多空位，卡组里要有这么多）。「把 2 只卡名不同的……特殊召唤」是
  `least := 2, most := 2, apart := true`。机怪虫·轴突虫 -/
  least : Nat := 1
  /-- 特殊召唤的怪兽卡名要各不相同 -/
  apart : Bool := false
  deriving Repr, DecidableEq

/-- 以场上 1 张卡为对象的效果（`Effect.destroyCard`）能选哪些卡：怪兽（`monsters`）、魔法与陷阱区的卡
（`spellTraps`，包括灵摆区的卡），只限一方（`side`：`some .mine` 是发动效果的一方，`some .opp` 是对方），
表侧表示的（`faceUp`）、里侧表示的（`faceDown`）。「场上 1 张卡」是默认值，「对方场上 1 张魔法·陷阱卡」是
`{ monsters := false, side := some .opp }`，「场上 1 张盖放的卡」是 `{ faceUp := false }` -/
structure FieldFilter where
  monsters : Bool := true
  spellTraps : Bool := true
  side : Option Side := none
  faceUp : Bool := true
  faceDown : Bool := true
  /-- 场地区的卡以外的（「魔法与陷阱区盖放的卡」），只用在 `Effect.destroyCards` 里（`State.spotId`）。虎龙 -/
  noField : Bool := false
  /-- 只能以满足这个条件的卡为对象，只用在 `Effect.bounce`、`Effect.destroyCards` 这些里（`FieldFilter.fits`；
  `Effect.destroyCard` 不看它）。亚马逊灵术师（表侧表示的「亚马逊」卡）、吓灼之魔神（表侧表示的炎属性怪兽）、
  狱炎诅咒之龙（场地魔法，盖放的也可以） -/
  card : Option CardFilter := none
  /-- 不是以卡为对象，而是发动效果的这只怪兽自己（`TrigEffect.aboutSelf`），只用在 `Effect.bounce` 里。
  欧尼斯特（「让场上的表侧表示的这张卡回到手卡」） -/
  me : Bool := false
  /-- 盖放的魔法与陷阱区的卡不知道是什么也可以成为对象，结算时确认，不满足 `card` 的话不破坏；只用在 `Effect.destroyCards` 里。
  陷阱大师（「对象的卡是盖放的场合，那张卡翻开确认，是陷阱卡的场合破坏」） -/
  peek : Bool := false
  /-- 几张卡一起成为对象，结算时有一张不在场上了、不是这种表示形式了的话都不处理（`State.pairs`；只用在
  `Effect.destroyCards`、`Effect.bounceCards` 里，每个条件都写）。食使徒虫、龙卷鸟（脚本检查还在的对象正好 2 张）、
  毒蛇供物（3 张，自己的爬虫类族怪兽还要是表侧表示） -/
  whole : Bool := false
  /-- 怪兽要是「特殊召唤的怪兽」（选对象时看，里侧表示的也可以；只用在 `Effect.destroyCards`、`Effect.bounceCards` 里，
  `State.spotId`）。滚蛋！（从额外卡组特殊召唤的怪兽）、入魔浑沌 阿撒托斯 -/
  came : Came := .any
  deriving Repr, DecidableEq

/-- 离场的卡回到持有者的哪里（`Effect.bounce`、`Effect.bounceCards`、`Sweep.back`、`Player.back`）；额外卡组的怪兽都是
回到额外卡组 -/
inductive Home where
  | hand
  /-- 回到卡组（洗切；模型里放在最下面，`Player.sink`） -/
  | deck
  /-- 放到卡组最上面（`Player.stackTop`）。凤翼的爆风、风帝 莱扎 -/
  | top
  deriving Repr, DecidableEq

/-- 不取对象、把场上符合条件的卡全部破坏的效果（`Effect.sweep`）的范围：自己（`mine`）、对方（`opp`）场上，
表侧表示的（`faceUp`）、里侧表示的（`faceDown`）卡。魔法与陷阱区的卡还要满足 `f`（只看这张卡是什么，默认哪种都可以；
灵摆区的怪兽卡当作魔法卡，`Sweep.hits`）；`monsters` 为真时怪兽也算（不看 `f`）。都在结算时看。
* 「对方场上的卡全部破坏」：`{ mine := false, monsters := true }`（扰乱三角飓风！！）；
  「场上的卡全部破坏」：`{ monsters := true }`（最终战争、朱罗纪冲击）；
* 「对方场上盖放的卡全部破坏」：`{ mine := false, monsters := true, faceUp := false }`（超量爆发）；
  「对方场上盖放的魔法·陷阱卡全部破坏」：`{ mine := false, faceUp := false }`（解放埋伏爆发）；
* 「场上的装备卡全部破坏」：`{ f := { sort := .spell (some .equip) } }`（武装解除；脚本的 `filter` 只看
  `IsType(TYPE_EQUIP)`，盖放的装备魔法也算）；「场上表侧表示的永续陷阱卡（永续魔法卡）全部破坏」：
  `{ faceDown := false, f := { sort := .trap (some .continuous) } }`（邪气退散、魔力净化）。
`gain`：之后自己回复破坏的魔法与陷阱区的卡的张数 × `gain` 的基本分（狮鹫的羽毛扫，500）。
`send`：不是破坏，是送去墓地（`Effect.sendMonster` 那样）。深渊激流（场上的魔法·陷阱卡全部）。
`ban`：不是破坏，是除外。战甲机人 铠电合（场上的魔法·陷阱卡全部）。
`others`：怪兽的效果，发动的怪兽自己除外（「场上的其他卡全部破坏」，`Sweep.strikes`）。裁决之龙、终焉之王 迪米斯
`back`：不是破坏，是全部回到持有者的手卡（`some .hand`）、卡组（`some .deck`）（`State.sweepBack`）：
飓风（场上的魔法·陷阱卡）、电击拷问机（场上盖放的卡）、撤收命令（自己场上的怪兽，`f` 是 `{}`：只有怪兽）、
波纹防护罩 -波浪之力-（对方场上攻击表示的怪兽，卡组）。
`mon`：怪兽还要满足的条件。大爆冷门（表侧表示的 7 星以上的特殊召唤的怪兽）、神风防护罩 -大气之力-（攻击表示）。
`noField`：场地区的卡不算。针剑士 -/
structure Sweep where
  mine : Bool := true
  opp : Bool := true
  monsters : Bool := false
  faceUp : Bool := true
  faceDown : Bool := true
  f : CardFilter := { sort := .any }
  gain : Nat := 0
  send : Bool := false
  ban : Bool := false
  others : Bool := false
  back : Option Home := none
  mon : Option MonsterFilter := none
  noField : Bool := false
  /-- 「……以外的」：魔法与陷阱区满足这个条件的表侧表示的卡不算（里侧表示的算）。狱火机·莉莉丝 -/
  spare : Option CardFilter := none
  /-- 「……以外的」怪兽：满足这个条件的怪兽不算。正义雷破（表侧攻击表示的通常怪兽） -/
  keep : Option MonsterFilter := none
  /-- 和 `send` 一起：不是效果送去墓地，是双方玩家必须送去（ygopro 的 `REASON_RULE`），不受效果影响的怪兽也一样。
  魔炮战机 达磨羯磨 -/
  rule : Bool := false
  deriving Repr, DecidableEq

/-- 衍生物的数值（`Effect.tokens`）：卡名、等级、攻击力、守备力、种族、属性（都是通常怪兽，`TokenSpec.spec`）。
`noTribute`：「这衍生物不能为上级召唤而解放」（替罪羊的羊衍生物） -/
structure TokenSpec where
  name : String
  level : Nat
  atk : Nat
  dfn : Nat
  race : Race
  attr : Attribute
  noTribute : Bool := false
  /-- 不能解放（`Monster.noRelease`：上级召唤、代价都不行）。闪刀机-大黄蜂浮游单元 -/
  noRelease : Bool := false
  /-- 结算时墓地满足这个条件的话，攻击力·守备力变成这个数值（`TokenSpec.now`）。闪刀机-大黄蜂浮游单元（自己墓地有
  3 张以上的魔法卡：1500） -/
  rise : Option (GraveCond × Nat) := none
  /-- 属于哪些系列（卡名里有系列的名字）。闪刀姬衍生物（「闪刀姬」「闪刀」：可以作为闪刀姬-燎里的连接素材） -/
  series : List String := []
  deriving Repr, DecidableEq

/-- 诱发的效果对和这张卡战斗的对方怪兽做什么（`Effect.foeDo`；不取对象，发动时记住它，结算时它还在对方场上才有效） -/
inductive FoeDo where
  /-- 回到持有者的手卡、卡组或者卡组最上面（`State.bounceMonster`）；`self` 为真时发动的怪兽自己也一起回去；
  `hid` 为真时结算时还是里侧表示才回去（地中族射手）。幻影壁（手卡）、传说的柔术家（卡组最上面） -/
  | back (to : Home) (self : Bool := false) (hid : Bool := false)
  /-- 是攻击表示的话变成表侧守备表示。袋鼠冠军 -/
  | tire
  /-- 表侧表示的话效果无效，去了墓地也还是无效（`Monster.hushed`）。入魔鬼火、电气红松鼠、正义盟军 遮光吸收兵 -/
  | mute
  /-- 效果无效；和它战斗的自己的怪兽（要表侧表示）不会被那次战斗破坏，那次战斗的战斗伤害有变化 `t`（`State.duel`）。
  No.105 燃烧拳击手 流星之指套拳士 -/
  | duel (t : Toll)
  /-- 给与对方和它战斗的那只怪兽现在的攻击力一半（小数舍去）的伤害；「这张卡是攻击对象的场合」是诱发的条件
  （`TrigCond.hidden`）。异虫贵族 -/
  | sting
  deriving Repr, DecidableEq

/-- 几只怪兽回到手卡、卡组（`Effect.growth`） -/
def FoeDo.count : FoeDo → Nat
  | .back _ self _ => 1 + self.toNat
  | _ => 0

/-- 哪些怪兽变成里侧守备表示（`Hide.who`） -/
inductive HideWho where
  /-- 以 1 只表侧表示怪兽为对象。月之书 -/
  | one
  /-- 自己场上（`mine`）、对方场上（`opp`）的全部，不取对象。日全食之书 -/
  | all (mine opp : Bool)
  /-- 刚召唤成功的那些怪兽（`State.summonedNow`），不取对象。无底的落穴 -/
  | fresh
  /-- 和这张卡战斗的对方怪兽，不取对象；战斗已经结束的话是把这张卡战斗破坏的怪兽（`State.slayer`）。滚滚球、鬼计雪女 -/
  | foe
  /-- 攻击的怪兽，不取对象。鬼计霜精 -/
  | attacker
  deriving Repr, DecidableEq

/-- 是只对一只怪兽的吗 -/
def HideWho.single : HideWho → Bool
  | .one | .foe | .attacker => true
  | _ => false

/-- 把别的怪兽变成里侧守备表示的效果（`Effect.toFaceDown`）：`who` 里满足 `f` 的表侧表示怪兽。连接怪兽、衍生物不能变成
里侧表示（`Monster.canHide`）。`stuck`：「这个效果变成里侧守备表示的怪兽不能改变表示形式」，这回合不能反转召唤
（`Monster.posChanged`；卡的效果照样可以改变，和 ygopro 的 `EFFECT_CANNOT_CHANGE_POSITION` 一样）。
月之书 `{}`；迎击准备（战士族·魔法师族怪兽）；日全食之书 `{ who := .all true true }`；
沙尘防护罩 -尘埃之力-（对方的攻击表示怪兽全部，`stuck`） -/
structure Hide where
  who : HideWho := .one
  f : MonsterFilter := {}
  stuck : Bool := false
  /-- `HideWho.fresh` 的那些怪兽的编号：诱发效果在诱发的时候记下（`TrigEffect.withNew`；入魔梦魇骑士）；`none` 是看召唤成功的
  窗口（`State.summonedNow`；无底的落穴） -/
  ids : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- 攻击力·守备力的变化到什么时候消失（`Grow.till`、`Pump.till`、`SetStat.till`；`none` 是直到回合结束） -/
inductive Until where
  /-- 直到伤害步骤结束时（ygopro 的 `RESET_PHASE+PHASE_DAMAGE`）：这次攻击结束的时候，攻击被无效、没有进入伤害步骤也一样 -/
  | damage
  /-- 直到战斗阶段结束时（`RESET_PHASE+PHASE_BATTLE`） -/
  | battle
  deriving Repr, DecidableEq

/-- 到了 `u` 的时候，到 `t` 为止的变化消失吗：战斗阶段结束的时候两种都消失 -/
def Until.over (t u : Until) : Bool := t == u || u == .battle

/-- 直到回合结束的攻击力·守备力变化（`Effect.pump`）：以场上 1 只满足 `f` 的表侧表示怪兽为对象
（`f.side` 相对于发动效果的一方），`attacking` 为真时只能以正在攻击的怪兽为对象；攻击力上升（`up` 为假时下降）`n`，
`dfn` 为真时守备力也一样变化。突进（700）、盾矛（攻击力·守备力 +400）、鼓舞（自己的怪兽 +700）、
弱体化之假面（攻击的怪兽 −700） -/
structure Pump where
  f : MonsterFilter := {}
  attacking : Bool := false
  up : Bool := true
  n : Nat
  dfn : Bool := false
  /-- 那只怪兽的效果也无效（`Monster.negate`）。禁忌的圣杯 -/
  negate : Bool := false
  /-- 那只怪兽这回合可以攻击 2 次（`Monster.twice`）：只能以还不能攻击 2 次的怪兽（`State.maxAttacks` 是 1）为对象，
  只能在还能进入战斗阶段的时候发动（`State.canEnterBP`；ygopro 的 `Duel.IsAbleToEnterBP`）；
  对象在结算时变成里侧表示（还在场上）也记下。奇异三叶草 -/
  twice : Bool := false
  /-- `twice` 没有上面的这些限制：什么时候、以什么怪兽为对象都能发动，对象在结算时变成里侧表示的话什么也没有。
  幻奏的幻像 -/
  anyTime : Bool := false
  /-- 「这张卡发动的回合，自己场上存在的其他怪兽不能攻击宣言」：结算时记下对象（`Player.attackOnly`）。奇异三叶草，
  电子负载融合（融合召唤的怪兽以外不能攻击） -/
  solo : Bool := false
  /-- 扩散的波动（`Monster.wave`）：结算时对象还在自己场上表侧表示的话，这回合它必须向对方怪兽全部各作 1 次攻击，
  自己的其他怪兽不能攻击（`Player.attackOnly`），它战斗破坏的怪兽的效果不能发动、无效。只能在还能进入战斗阶段的时候发动 -/
  wave : Bool := false
  /-- 只能以被攻击的自己的怪兽为对象（攻击怪兽要在场上；ygopro：`Duel.GetAttackTarget()`、
  `Duel.GetAttacker():IsOnField()`）。半反击 -/
  attacked : Bool := false
  /-- 结算时再加上攻击怪兽的原本攻击力的一半（小数进位，ygopro：`math.ceil(atk/2)`；`State.pumpBy`）。半反击 -/
  half : Bool := false
  /-- 那只怪兽这回合还不受这些效果影响（`Monster.immunes`）。禁忌的圣枪（魔法·陷阱卡）、No.81 超重型炮塔列车 优越多拉炮
  （`n` 是 0：只有这个） -/
  immune : Option Immune := none
  /-- 上升的攻击力·守备力到什么时候消失（`Ebb`；只用在 `up` 为真的时候）。虚荣巨影 -/
  till : Option Until := none
  deriving Repr, DecidableEq

/-- 召唤被无效的怪兽怎么处理（`Effect.negateSummon`） -/
inductive Fate where
  | destroy
  | banish
  | hand
  /-- 回到持有者的卡组。龙辉巧流星群 -/
  | deck
  deriving Repr, DecidableEq

/-- 「每有 1 张……」的张数数哪些地方（`Effect.tally`、`State.tally`），相对于发动效果的一方：
自己场上（`mine`）和 / 或对方场上（`opp`）满足 `f` 的怪兽（`none`：全部怪兽；`faceUp` 为真时只数表侧表示的，
`noTokens` 为真时衍生物不算），
对方的魔法与陷阱区的卡（`oppSpellTraps`，场地魔法和灵摆区的卡也在这里，连锁上对方发动的卡也算：
`State.chainCards`），对方的手卡（`oppHand`）、墓地（`oppGrave`）、
除外的卡（`oppBanished`），自己墓地满足条件的卡（`myGrave`）。`need` 为真时一张都没有的话不能发动（魔法陷阱卡、起动效果的
`Duel.GetFieldGroupCount(...)>0`）；反转效果没有这个条件，一张都没有的话给与 0 伤害。
革命（对方手卡）、自业自得（对方场上的怪兽）、内置式机枪（对方的手卡和场上的卡）、太阳射线（自己场上表侧表示的光属性怪兽）、
剑之女王（反转，对方场上的魔法·陷阱卡）、死亡兔（反转，自己场上表侧表示的通常怪兽，衍生物不算）、
炎狱恶魔（给与战斗伤害时，自己墓地的炎族怪兽）、魔力爆发（自己墓地的魔法卡） -/
structure Tally where
  f : Option CardFilter := none
  mine : Bool := false
  opp : Bool := false
  faceUp : Bool := false
  noTokens : Bool := false
  oppSpellTraps : Bool := false
  oppHand : Bool := false
  oppGrave : Bool := false
  oppBanished : Bool := false
  myGrave : Option CardFilter := none
  need : Bool := true
  /-- 双方场上里侧表示的卡（怪兽和魔法与陷阱区的卡）。鬼计狼人 -/
  sets : Bool := false
  deriving Repr, DecidableEq

/-- 发动效果的怪兽自己的攻击力变化（`Effect.grow`）：攻击力上升（`up` 为假时下降）`n`（`per` 是 `some t` 的话 `n` × 张数，
`State.tally`，结算时数），再加上自己场上满足 `sum` 的怪兽现在的攻击力合计（结算时算，`State.growBy`）；`dfn` 为真时
守备力也一样变化。这张卡自己的效果给自己的变化在它的效果被无效时消失（`Monster.own`；ygopro 的 `RESET_DISABLE`）。
炎龙（给与战斗伤害时，200）、废品战士（同调召唤成功时，自己场上的 2 星以下的怪兽的攻击力合计）、
暗黑英雄 尸魔侠（战斗破坏怪兽时，下降 200） -/
structure Grow where
  up : Bool := true
  n : Nat := 0
  per : Option Tally := none
  sum : Option MonsterFilter := none
  dfn : Bool := false
  /-- 这张卡这回合还不受这些效果影响（`Monster.immunes`）。入魔死神 塔那托斯（别的怪兽的效果） -/
  immune : Option Immune := none
  /-- 变化的不是这张卡，是用这张卡作为素材召唤的怪兽（「那只怪兽的攻击力上升」，`Pend.sum`）：不是它自己的效果给的，
  所以它的效果被无效时不消失（不记在 `Monster.own` 里；ygopro 的重置条件没有 `RESET_DISABLE`）。高超同调士 -/
  mat : Bool := false
  /-- 上升的攻击力·守备力到什么时候消失（`Ebb`；只用在 `up` 为真的时候）。毛绒动物·狮子、灵魂龙 -/
  till : Option Until := none
  deriving Repr, DecidableEq

/-- 怪兽的哪一个数值（`Than`）：现在的攻击力、守备力（连接怪兽没有守备力，不满足），原本的攻击力（`State.origAtkOf`） -/
inductive ThanStat where
  | atk
  | dfn
  | base
  deriving Repr, DecidableEq

/-- 对象的数值 `stat` 和发动效果的怪兽现在的攻击力比较（`Send.than`、`State.thanOk`）：`more` 为真时要比它高，否则要比它低；
`eq` 为真时相同也可以。`own` 是发动时这张卡的攻击力（`IgnEffect.eval` 填上；选对象时看），结算时看那时的攻击力。
元素英雄 雷霆巨人（原本的攻击力比它低）、流浪勇者 弗里德（攻击力比它高）、魔轰神 加尔巴斯（守备力不超过它的攻击力） -/
structure Than where
  stat : ThanStat := .atk
  more : Bool := false
  eq : Bool := false
  own : Nat := 0
  /-- 只在选对象的时候比较，处理的时候不再看。念力控轮人（比用它作为素材的同调怪兽低，`TrigEffect.madeFor` 填上 `own`） -/
  once : Bool := false
  deriving Repr, DecidableEq

/-- 以场上 1 只满足 `f` 的怪兽为对象，把它送去墓地（`Effect.sendMonster`）。不是破坏：「不会被效果破坏」挡不住，
「不受……的效果影响」挡得住（`killer`）；也不是解放。`still`：结算时对象还要在 `f.side` 那一方的场上（ygopro 的
`tc:IsControler(1-tp)`）。`maxAtk`：现在的攻击力不超过这个数值的怪兽才能选（只在发动时看）。`burn`：送去墓地的话给与对方
这么多伤害（衍生物、灵摆怪兽不去墓地，没有伤害）。`toll`：「这张卡的攻击力（守备力）下降……，那样做的话」：发动时和结算时
这张卡现在的数值都要够（`State.tollOk`），结算时这张卡还表侧表示在场上才变化、送去墓地。
即神佛（自己的怪兽，`still`）、黑翼射击（对方的守备表示怪兽）、暗黑终结龙（`toll` 是 500，`still`）、
堕天使 迪赛尔（`toll` 是 1000，只有攻击力）、No.50 黑玉米号（`maxAtk` 是这张卡的攻击力，`burn` 是 1000）。
`than`：对象要和这张卡的攻击力比较，发动时和结算时都看，结算时这张卡、对象都要还表侧表示在场上（`State.sendBy`）。
`kill`：不是送去墓地，是破坏（「不会被效果破坏」挡得住）。元素英雄 雷霆巨人 -/
structure Send where
  f : MonsterFilter
  still : Bool := false
  maxAtk : Option Nat := none
  burn : Nat := 0
  toll : Option Grow := none
  than : Option Than := none
  kill : Bool := false
  deriving Repr, DecidableEq

/-- 效果结算时要看发动的怪兽自己（`Send.toll`、`Send.than`）：连锁的一环上对象和自己都记着 -/
def Send.withSelf (h : Send) : Bool := h.toll.isSome || h.than.any (!·.once)

/-- 场上满足 `f` 的怪兽全部攻击力变化（`Effect.raise`；不取对象）：发动的一方场上（`mine`）和 / 或对方场上（`opp`）的，
攻击力上升（`up` 为假时下降）`n`（`per` 是 `some t` 的话 `n` × 张数，结算时数），`dfn` 为真时守备力也一样变化。
只对结算时在场上的怪兽有效，之后变成里侧表示、离场的话消失。`need` 为真时，范围里没有这样的怪兽（或者 `per` 数出来是
0 张、`Tally.need` 为真）的话不能发动（魔法卡：ygopro 的 `chk==0`）；怪兽的必发效果什么都没有也会发动。
百兽大行进（自己场上的兽族怪兽，200 × 兽族怪兽的数量）、大薰风飞隼（双方场上的「薰风」怪兽，600）、
妖精王 阿尔维德（地属性以外的怪兽攻击力·守备力下降 500） -/
structure Raise where
  mine : Bool := true
  opp : Bool := false
  f : MonsterFilter := {}
  up : Bool := true
  n : Nat
  per : Option Tally := none
  dfn : Bool := false
  need : Bool := false
  /-- 只有现在的攻击力 `minAtk` 以上的（`Raise.hits`）。黑魔导幻像（2000） -/
  minAtk : Nat := 0
  /-- 那些怪兽的效果也无效（`Monster.negate`）。黑魔导幻像、冥王结界波 -/
  negate : Bool := false
  /-- 只有效果能无效的怪兽（`Monster.live`；ygopro 的 `aux.NegateMonsterFilter`）。冥王结界波 -/
  live : Bool := false
  /-- 那些怪兽这回合还有这种保护（`Monster.wards`）。黑魔导幻像（不会被战斗破坏） -/
  ward : Option Ward := none
  /-- 那些怪兽这回合还不受这些效果影响（`Monster.immunes`）。侵略的泛发感染、星圣·欧米伽星云（`n` 是 0） -/
  immune : Option Immune := none
  /-- 「……以外的」：满足这个条件的怪兽不变。欧佩拉异虫（爬虫类族的「异虫」怪兽） -/
  keep : Option MonsterFilter := none
  deriving Repr, DecidableEq

/-- 「攻击力变成……」变成多少（`SetStat`、`State.setVals`）。「一半」的小数进位（ygopro：`math.ceil`） -/
inductive SetVal where
  /-- 变成 `n`。零鸟姬 冰鸟女妖（0）、狮面草的鬃毛（3000） -/
  | const (n : Nat)
  /-- 现在的数值（只用在 `SetStat.copy`：变成对象、攻击怪兽现在的数值）。黑羽-龙卷之哈里肯、神圣之铠 -反射镜甲- -/
  | same
  /-- 变成现在的一半。颠倒眼镜、元素英雄 大龙卷侠 -/
  | half
  /-- 变成现在的 2 倍。限制解除、英豪机会 -/
  | double
  /-- 变成原本数值的 `k` 倍。英豪冠军 断钢剑王（2） -/
  | orig (k : Nat)
  /-- 攻击力和守备力交换（连接怪兽没有守备力，不受影响）。娱乐伙伴 鞭子蛇 -/
  | swap
  /-- 变成对方基本分的一半。茫漠的死者 -/
  | foeLP
  /-- 原本的数值变成一半（`Monster.batk`：之前、之后的上升下降照样算，之前「攻击力变成……」的不再算）。收缩 -/
  | halfOrig
  /-- 原本的攻击力和守备力交换（连接怪兽不受影响；之前「变成……」的也不再算）。右手持盾左手持剑 -/
  | swapOrig
  /-- 原本的数值变成 `n`（和 `halfOrig` 一样：上升下降照样算，之前「变成……」的不再算）。六武众之影-紫炎（2000） -/
  | origTo (n : Nat)
  /-- 原本的数值上升 `n`（和 `halfOrig` 一样）。千之能量（1000）、三角力量（2000） -/
  | origUp (n : Nat)
  /-- 守备力变成自己场上的表侧表示怪兽原本守备力的合计（`State.wall`；连接怪兽没有守备力，不算）。团结 UNITY -/
  | allies
  /-- 变成原本数值的一半（不是原本的数值变成一半：之后的上升下降才照样算）。勇气机关车 勇敢噗噗 -/
  | origHalf
  /-- 攻击力变成和它战斗的怪兽现在的攻击力，那只怪兽要表侧表示、攻击力比它低，不然不变（只用在 `SetWho.fight`）。
  漆黑之朱姆沃尔特 -/
  | rival
  deriving Repr, DecidableEq

/-- 等级的一次变化（`Monster.lvs`；ygopro 的 `EFFECT_CHANGE_LEVEL`、`EFFECT_UPDATE_LEVEL`） -/
inductive LvOp where
  /-- 变成 `n` 星 -/
  | to (n : Nat)
  /-- 上升 `n` 星 -/
  | up (n : Nat)
  /-- 下降 `n` 星 -/
  | down (n : Nat)
  deriving Repr, DecidableEq

/-- 效果让等级怎么变（`SetStat.lv`） -/
inductive LvVal where
  /-- 变成、上升、下降固定的数值。骚骚虫（上升 1）、波动共鸣（变成 4 星） -/
  | op (o : LvOp)
  /-- 发动的怪兽自己变成对象现在的等级（只用在 `SetStat.copy`）。复制植物、幻木龙 -/
  | same
  /-- 发动的怪兽自己上升对象现在的等级（只用在 `SetStat.copy`）。黑羽-沙尘之哈麦丹 -/
  | add
  /-- 对象和发动的怪兽自己都变成两只现在的等级的合计。光子卫星、行列怪兽 枪之香车 -/
  | sum
  deriving Repr, DecidableEq

/-- 伤害步骤里战斗的怪兽的攻击力·守备力上升多少（`Fight.gain`，`State.gainOf`；结算时算） -/
inductive Gain where
  /-- `n`。黑羽-月影之卡鲁特（1400） -/
  | flat (n : Nat)
  /-- 和它战斗的对方怪兽现在的攻击力。欧尼斯特 -/
  | foe
  /-- 它原本的攻击力。淘气仙星·卡罗贝恩 -/
  | orig
  /-- 双方基本分的差。九十九斩 -/
  | lpGap
  deriving Repr, DecidableEq

/-- 伤害步骤里对战斗的怪兽的效果（`SetWho.fight`、`State.brawl`；不取对象）：`SetStat.atk`、`SetStat.dfn` 的数值变成 `SetStat.val`，
再上升 `gain` -/
structure Fight where
  /-- 变化的是战斗的对方怪兽（假：自己的怪兽）。幻奏的音女 丝可尔 -/
  foe : Bool := false
  gain : Option Gain := none
  /-- `gain` 让攻击力上升吗 -/
  up : Bool := true
  /-- `gain` 让守备力上升吗。宝石商人、牙城守护者 -/
  dfn : Bool := false
  /-- 只在这次伤害计算时（`Attack.briefs`）；假的话直到回合结束 -/
  brief : Bool := false
  /-- 那只怪兽不会被这次战斗破坏（`Attack.guards`）。苍天之捷特、守卫竹篱、护盾战士 -/
  safe : Bool := false
  /-- 那只怪兽要满足 `f` 才能发动（只在发动时看；`{}`：不看）。决斗融合（融合怪兽） -/
  f : MonsterFilter := {}
  /-- 数值什么都不变，战斗的双方的怪兽都不会被这次战斗破坏，发动的一方不受这次战斗的战斗伤害（`State.truce`）。
  海晶少女 石狗公 -/
  truce : Bool := false
  deriving Repr, DecidableEq

/-- 「攻击力变成……」的是哪些怪兽（`SetStat.who`） -/
inductive SetWho where
  /-- 以场上 1 只满足 `f` 的表侧表示怪兽为对象 -/
  | one (f : MonsterFilter)
  /-- 发动这个效果的怪兽自己（不是对象，`TrigEffect.selfRef`） -/
  | me
  /-- 发动的一方场上（`mine`）和 / 或对方场上（`opp`）满足 `f` 的怪兽全部（没有对象，结算时看）；
  `need` 为真时范围里没有这样的怪兽的话不能发动 -/
  | all (mine opp : Bool) (f : MonsterFilter) (need : Bool)
  /-- 被攻击的自己的怪兽（表侧表示；攻击怪兽也要在场上），变成攻击怪兽的数值（ygopro：两只都 `CreateEffectRelation`）。
  神圣之铠 -反射镜甲- -/
  | attacked
  /-- 进行中的战斗里战斗的怪兽（`Fight`、`State.brawl`；没有对象，结算时看）。黑羽-月影之卡鲁特、突进战士 -/
  | fight (k : Fight)
  /-- 刚特殊召唤成功的那些怪兽（`State.summonedNow`；不是对象，发动的时候记下，结算时看还表侧表示在场上的）。黏着的落穴 -/
  | fresh
  deriving Repr, DecidableEq

/-- 「攻击力变成……」（`Effect.setStat`；ygopro 的 `EFFECT_SET_ATTACK_FINAL`、`EFFECT_SET_BASE_ATTACK_FINAL`）：`who` 的
攻击力（`atk`）和 / 或守备力（`dfn`）变成 `val`。变成的时候已经有的上升下降都不再算（突进这些清零，场上现在表侧表示的卡的
持续效果记进 `Fix.seen`），之后才来的、只在战斗里适用的照样加减；原本的数值变化（`SetVal.halfOrig`、`SetVal.swapOrig`、
`SetVal.origTo`）只改原本的数值。
只对结算时在场上的怪兽有效，直到离场、变成里侧表示（「直到回合结束」「直到下次的准备阶段」在算的一个回合里没有区别） -/
structure SetStat where
  who : SetWho
  val : SetVal
  atk : Bool := true
  dfn : Bool := false
  /-- 只能以攻击力会变的怪兽为对象（`SetVal.moves`：攻击力大于 0，变成 2000 的话现在不是 2000；全部的话范围里要有一只；
  ygopro 的 `aux.nzatk`）。暗叛逆超量龙、电控魔术师 -/
  nonzero : Bool := false
  /-- 有 `nonzero` 的话，攻击力不会变、但是效果能无效的怪兽（`Monster.live`）也能作为对象（ygopro 的 `GetAttack()>0 or
  aux.NegateMonsterFilter(c)`）。辉剑鸟之影灵衣 -/
  orMute : Bool := false
  /-- 结算时再看一次，不是的话什么也不做（`SetStat.still`）：攻击力大于 0（零鸟姬 冰鸟女妖、霞鸟 辉剑鸟）；等级下降 `k` 星的话
  是等级还大于 `k`（缓存猫娃L2：3 星以上才下降 2 星） -/
  again : Bool := false
  /-- 只能以现在的攻击力低于 `n` 的怪兽为对象，结算时再看一次，不是的话什么也不做。六武众之影-紫炎（2000） -/
  below : Option Nat := none
  /-- 给自己的变化在效果被无效时消失（`Fix.own`；ygopro 的 `effect::is_available`：效果的主人就是那只怪兽、没有
  `EFFECT_FLAG_CANNOT_DISABLE`）。英豪冠军 断钢剑王；取对象的（`SetStat.withSelf`）只在对象就是自己的时候。电控魔术师、
  No.94 极冰姬 晶零 -/
  own : Bool := false
  /-- 变化的不是对象，是发动的怪兽自己：变成对象的数值（`val` 是 `.orig 1` 的话是对象原本的数值，`.same` 的话是现在的）。
  黑羽-龙卷之哈里肯、模仿的幻想师 -/
  copy : Bool := false
  /-- 发动的怪兽自己的攻击力上升对象失去的数值（它还表侧表示在场上的话；效果被无效也留着）。暗叛逆超量龙、元素英雄 大地侠；
  `atk` 是假的话对象不变，只有自己上升 `val` 的数值：急袭猛禽-起翼猎鹰、英豪挑战者 斯巴达兵（对象原本的攻击力） -/
  gain : Bool := false
  /-- 那只怪兽的效果也无效（`Monster.negate`）。狮面草的鬃毛、霞鸟 辉剑鸟 -/
  negate : Bool := false
  /-- 那只怪兽这回合可以攻击 2 次（`Monster.twice`）。英雄之心 -/
  twice : Bool := false
  /-- 那只怪兽不能直接攻击（`AtkLimit.noDirect`）。肥大化、英豪机会 -/
  noDirect : Bool := false
  /-- 那只怪兽不能改变表示形式（手动的；`Monster.posChanged`）。爬虫妖女·美杜莎 -/
  noTurn : Bool := false
  /-- 那只怪兽这回合还有这种保护（`Monster.wards`）。半封（不会被战斗破坏）、极弱音（不会被战斗·效果破坏） -/
  ward : Option Ward := none
  /-- 这回合已经受到过这个效果的怪兽（有 `ward` 这种保护的）不能再作为对象，结算时再看一次。极弱音 -/
  fresh : Bool := false
  /-- 那只怪兽这回合还不受这些效果影响（`Monster.immunes`）。水物语-浦岛 -/
  immune : Option Immune := none
  /-- 等级的变化（`Monster.lvs`；超量怪兽、连接怪兽没有等级，不变）。只改变等级的效果 `atk`、`dfn` 都是假 -/
  lv : Option LvVal := none
  /-- 那只怪兽的攻击力另外上升 `plus`（`Monster.atkBonus`）。发条士兵（等级上升 1，攻击力上升 400） -/
  plus : Nat := 0
  /-- 只能以等级会变的怪兽为对象（「变成 `n` 星」的话现在不是 `n` 星，自己变成对象的等级的话两只现在的等级不一样；
  只在发动时看：`LvVal.moves`、`State.selfAim`）。波动共鸣、幻木龙 -/
  lvMoves : Bool := false
  /-- 那只怪兽当作调整使用（`Monster.tune`）。电光调整、双头共鸣者 -/
  tune : Bool := false
  /-- 只要那只怪兽在场上表侧表示存在，发动的一方不能做这些（`Monster.bar`）。疯狂杀人小丑、溟界之滓-努尔 -/
  bar : Option Oath := none
  /-- 那些怪兽先变成表侧守备表示，变了的才变化数值（全部的怪兽，`SetWho.all`）。阿努比斯的诅咒 -/
  turn : Bool := false
  /-- 「变成……」的数值（`Fix.till`）、上升的数值（`Fight.gain`、`gain`，`Ebb`）到什么时候消失。原本的数值变化、`plus`、等级
  这些不看。恶魔混沌王、勇气机关车 勇敢噗噗、决斗融合 -/
  till : Option Until := none
  deriving Repr, DecidableEq

/-- 攻击力和守备力都要看的：没有守备力的连接怪兽不受影响，也不能作为对象（ygopro：`IsDefenseAbove(0)`） -/
def SetStat.needsDef (z : SetStat) : Bool :=
  match z.val with
  | .swap | .swapOrig => true
  | _ => !z.atk && z.dfn

/-- 取对象的（`SetWho.one`） -/
def SetStat.targeted (z : SetStat) : Bool :=
  match z.who with
  | .one _ => true
  | _ => false

/-- 对象和发动的怪兽自己的等级都变（`LvVal.sum`） -/
def SetStat.both (z : SetStat) : Bool := z.lv == some .sum

/-- 结算时既要看对象，又要看发动的怪兽自己：变成对象的数值（`SetStat.copy`）、上升对象失去的数值（`SetStat.gain`）、
两只的等级都变（`SetStat.both`）、对象可能就是自己（`SetStat.own`） -/
def SetStat.withSelf (z : SetStat) : Bool := z.copy || z.gain || z.both || (z.own && z.targeted)

/-- 怎么改变攻击对象（`Effect.redirect`） -/
inductive Redirect where
  /-- 变成直接攻击。星光体障壁；`burn` 为真的话先给与对方攻击对象的攻击力数值的伤害，给与了伤害才变
  （攻击对象要是表侧攻击表示）。二重巴塞舞姿 -/
  | direct (burn : Bool := false)
  /-- 变成发动这个效果的怪兽自己（`TrigEffect.selfRef`）。死体守卫者 -/
  | me
  /-- 结算时发动的一方选：别的可以攻击的怪兽，或者直接攻击（攻击的怪兽能直接攻击的话）。地缚灵的引诱 -/
  | free
  deriving Repr, DecidableEq

/-- 「特殊召唤，那之后攻击对象转移为那只怪兽」：这个效果把怪兽特殊召唤成功的话，攻击对象变成那只怪兽
（`State.lured`；`Watch.lure`、`Card.lure`） -/
structure Lure where
  /-- 马上进行伤害计算（`State.calcNow`；这时「不能选择为攻击对象」不看）。诱饵龙、通向进化的吊桥、工作列车 红色信号 -/
  now : Bool := false
  /-- 攻击对象变了的话，攻击的怪兽的攻击力变成一半。巧克力魔术少女、柠檬魔术少女 -/
  half : Bool := false
  /-- 那只怪兽不会被那次战斗破坏（`Attack.safe`；只和 `now` 一起用）。工作列车 红色信号 -/
  safe : Bool := false
  deriving Repr, DecidableEq

/-- 作为对象的墓地的卡去哪里（`Graves.to`）：除外，加入手卡，或者回到卡组（卡组洗切不建模：放在最下面）；
额外卡组的怪兽不加入手卡、不回到卡组，回到额外卡组 -/
inductive GraveTo where
  | banish
  | hand
  | deck
  /-- 放回卡组最上面。魔法猫（魔法卡） -/
  | top
  deriving Repr, DecidableEq

/-- 发动无效时另外怎样（`Effect.negateActivation`） -/
structure Negation where
  /-- 发动的一方抽 1 张。魔宫的贿赂、无偿交换 -/
  bribe : Bool := false
  /-- 不破坏那张卡（怪兽的效果的话留在原来的地方；魔法陷阱卡的发动无效的话照样送去墓地）。No.65 裁断魔人、屋敷童 -/
  spare : Bool := false
  /-- 不是发动无效，只是效果无效（ygopro 的 `Duel.NegateEffect`）：发动照样成立。灰流丽、超量诛罚（无效并破坏） -/
  soft : Bool := false
  /-- 不是破坏，是除外、回到手卡或者卡组。透破拔（除外）、龙星的九支（卡组）、魔偶甜点茶休（手卡） -/
  to : Option GraveTo := none
  /-- 破坏（除外）了的话，这回合对方不能发动那张卡的同名卡（和它们的效果；`Player.locked`）。封魔的咒印、电脑网冲突 -/
  ban : Bool := false
  deriving Repr, DecidableEq

/-- 怪兽 `mon` 的效果的发动无效时，破坏的怪兽 -/
def Negation.hits (z : Negation) (mon : Option Nat) : Option Nat := if z.spare || z.to.isSome then none else mon

/-- 那张卡回到手卡或者卡组：局面会变大（`Effect.growth`） -/
def Negation.gives (z : Negation) : Bool := z.to.any (· != .banish)

/-- 对攻击的怪兽（和攻击对象）做什么（`Effect.smite`） -/
structure Smite where
  /-- 破坏攻击的怪兽；`false`：不破坏。神圣标枪 -/
  kill : Bool := true
  /-- 攻击对象也一起破坏（发动时要有攻击对象；结算时两只都还在场上才破坏）。仇恨炸弹、黏土冲撞 -/
  both : Bool := false
  /-- 取对象（`Effect.aims`）。穿刺的落穴不取 -/
  aim : Bool := true
  /-- 攻击的怪兽已经不能继续攻击（`State.attackable`、`Attack.stopped`）、攻击对象是里侧表示的话什么都不做。仇恨炸弹 -/
  live : Bool := false
  /-- 攻击的怪兽要是这回合召唤、特殊召唤的（反转召唤的不算；只在发动时看）。穿刺的落穴 -/
  fresh : Bool := false
  /-- 之后给与对方的伤害。黏土冲撞（800） -/
  burn : Nat := 0
  /-- 破坏了攻击的怪兽的话，给与对方它的原本攻击力除以 `orig` 的伤害（0：没有）。仇恨炸弹（1）、穿刺的落穴（2） -/
  orig : Nat := 0
  /-- 自己回复攻击的怪兽的攻击力的数值（还表侧表示在场上的话）。神圣标枪 -/
  heal : Bool := false
  /-- 给与对方攻击的怪兽的守备力数值的伤害（还表侧表示在场上的话）。波动障壁 -/
  dfn : Bool := false
  deriving Repr, DecidableEq

/-- 攻击被无效之后的附加效果 -/
inductive Reward where
  | none
  /-- 给与对方那只怪兽攻击力数值的伤害。魔法筒 -/
  | damage
  /-- 回复那只怪兽攻击力数值的基本分。吸收盾 -/
  | heal
  /-- 给与对方 `n` × 张数的伤害（`Tally`，相对于发动的一方，结算时数：`State.tally`；`need` 不看，
  0 张的话不给与伤害）。波塞冬之浪（自己场上表侧表示的鱼族·海龙族·水族怪兽每只 800） -/
  | tally (n : Nat) (t : Tally)
  /-- 给与对方那只怪兽攻击力一半（小数舍去）的伤害。武神器-八咫 -/
  | half
  /-- 那只怪兽是表侧表示的超量怪兽的话，发动的怪兽自己（表侧表示在场上才有）的攻击力上升那只怪兽的阶级 × `n`
  （`State.rankUp`；它的效果无效时消失）。No.39 希望皇 霍普·源望 -/
  | rank (n : Nat)
  deriving Repr, DecidableEq

/-- 「破坏攻击力（守备力）最高（最低）的 1 只怪兽（相同的话自己选）」的候选（`Effect.destroyTop`）：
自己场上（`mine`）和 / 或对方场上（`opp`）的表侧表示怪兽，`atkPos` 为真时只限攻击表示；比较守备力（`dfn`）的话
连接怪兽不算（没有守备力，ygopro 的 `IsDefenseAbove(0)`）；`low` 为真时是最低的。
槌击（双方场上攻击表示，攻击力最高）、万能地雷 阔剑式（对方场上攻击表示，攻击力最高）、
地碎（对方场上，守备力最高）、地割（对方场上，攻击力最低） -/
structure Top where
  mine : Bool := false
  opp : Bool := true
  atkPos : Bool := false
  dfn : Bool := false
  low : Bool := false
  deriving Repr, DecidableEq

/-- 看双方基本分的效果（`Effect.lp`）：`a` 是发动的一方的基本分，`b` 是对方的，都是结算时的。
基本分「变成」某个数（ygopro 的 `Duel.SetLP`）不是伤害也不是回复（`LPFx.mine`、`LPFx.opp`、`LPFx.draws`、`LPFx.ok`） -/
inductive LPFx where
  /-- `a > b` 的话交换双方的基本分（发动时也要 `a > b`）。身份转换 -/
  | swap
  /-- 双方的基本分变成 `n`。生命转换（3000） -/
  | both (n : Nat)
  /-- 双方各回复 `n` 基本分。月光红狐（1000） -/
  | gain (n : Nat)
  /-- `b` 不是 `n` 的话变成 `n`，然后自己从卡组抽 `draw` 张（`b` 已经是 `n` 的话什么都不做）；
  发动时卡组要有 `draw` 张。英豪礼物（8000，2） -/
  | reset (n draw : Nat)
  /-- `b ≥ min` 的话 `a` 变成 `b - n`；发动时要 `b ≥ min`，`a` 还不是 `b - n`。伤停补时（1000，4000） -/
  | trail (n min : Nat)
  /-- 双方的基本分每相差 `per`，自己从卡组抽 1 张；发动时卡组要有那么多张（支付了代价之后的基本分，
  `Effect.costFirst`）。对活路的希望（2000） -/
  | drawGap (per : Nat)
  deriving Repr, DecidableEq

/-- 以墓地或除外状态的卡为对象的效果（`Effect.reborn`、`Effect.recover`）的对象在哪里 -/
inductive Pile where
  /-- 墓地（`Target.grave`） -/
  | grave
  /-- 除外状态（`Target.banished`；除外的卡在模型里都是表侧表示） -/
  | banished
  /-- 墓地或者除外状态，两处的都可以选。紧急物体显形、超越天翔 -/
  | both
  deriving Repr, DecidableEq

/-- 手卡的卡选了之后放到哪里（`More.toss`） -/
inductive Toss where
  /-- 丢弃（诱发「被丢弃时」的效果，`Card.discardFires`） -/
  | discard
  /-- 送去墓地，不是丢弃 -/
  | send
  /-- 放回卡组最下面 -/
  | bottom
  /-- 放回卡组最上面。鲜花机器人 -/
  | top
  /-- 除外，那样做的话抽 1 张。可以不是后半句：手卡要有那样的卡，卡组要有卡（`Player.tossable`）。调皮宝贝·岩石娃 -/
  | trade
  deriving Repr, DecidableEq

/-- 效果给哪只怪兽超量素材、取除哪只怪兽的超量素材（`Stack.on`、`Strip.on`） -/
inductive Whose where
  /-- 作为对象的怪兽 -/
  | aim
  /-- 发动效果的这张卡自己。电子龙·无限、扫兴书呆魔术师 -/
  | me
  /-- 不取对象：结算时选；作为后半句（`Next.pick`）的话是前半句特殊召唤的那只怪兽 -/
  | free
  deriving Repr, DecidableEq

/-- 成为超量素材的卡从哪里来（`Stack.what`） -/
inductive Under where
  /-- 发动的这张魔法·陷阱卡自己（`Card.hangs`）：这一环处理完的时候重叠在怪兽下面，不送去墓地（`State.settle`）。
  叠光再生、超量苏生 -/
  | me
  /-- 发动效果的墓地的这张卡自己（`GraveFx.stay`）；`name` 是它的卡名，发动时写上（`Effect.bound`），结算时它要还在墓地。
  超量谍报士、银河眼云笼 -/
  | grave (name : Option String := none)
  /-- 作为对象的满足 `g` 的怪兽（它自己的超量素材送去墓地）。电子龙·无限（场上的别的攻击表示怪兽）；
  超量输入（对方的攻击力不高于那只超量怪兽的怪兽，`State.stackAim`） -/
  | field (g : MonsterFilter)
  /-- 结算时从自己手卡（`hand`）、卡组（`deck`，只选 1 张的才有）选的 `n` 张满足 `f` 的卡；发动时就要有。
  编号系叠光推进（手卡 2 只怪兽）、光虫基盘（手卡 1 只昆虫族怪兽）、时间潜行者飞返（手卡、卡组） -/
  | pick (f : CardFilter) (n : Nat := 1) (hand : Bool := true) (deck : Bool := false)
  /-- 结算时选的对方墓地的 1 张卡。时间潜行者飞返（墓地的效果） -/
  | foeGrave
  /-- 结算时选的对方场上的怪兽的 1 个超量素材。升阶魔法-异晶人的魔力、叠光吞噬者、超量复仇 -/
  | steal
  deriving Repr, DecidableEq

/-- 结算时这样会让局面「变大」吗：墓地的卡成为超量素材（`Effect.safe`） -/
def Under.gains : Under → Bool
  | .grave _ | .foeGrave => true
  | _ => false

/-- **把卡变成超量素材**（`More.stack`、`State.stack`）：`what` 重叠在 `on` 那只满足 `f` 的怪兽下面。`to` 是接受素材的怪兽的编号，
发动时（`Effect.named`、`Effect.bound`）、作为后半句停下来选的时候（`State.sequel`）写上 -/
structure Stack where
  f : MonsterFilter := {}
  what : Under
  on : Whose := .aim
  to : Option Nat := none
  deriving Repr, DecidableEq

/-- 以 2 只怪兽为对象：接受素材的怪兽和成为素材的怪兽（超量输入） -/
def Stack.pairs (k : Stack) : Bool :=
  k.on == .aim && match k.what with
    | .field _ => true
    | _ => false

/-- **作为效果取除超量素材**（`More.strip`、`State.stripMats`）：从 `on` 那只怪兽、不取对象的话从场上满足 `f` 的怪兽（可以是几只）
取除一共 `n` 个。`of` 是从哪只怪兽取除，发动时写上（和 `Stack.to` 一样）。太空旋风（场上 1 个）、超量礼物（自己场上 2 个）、
电击栗子（对象的怪兽 1 个） -/
structure Strip where
  f : MonsterFilter := {}
  n : Nat := 1
  on : Whose := .free
  of : Option Nat := none
  deriving Repr, DecidableEq

/-- 结算时选好一张卡之后对它做什么（`Way`） -/
inductive WayTo where
  /-- 从卡组加入手卡；`grave` 为真的话墓地的卡也可以选 -/
  | add (grave : Bool := false)
  /-- 从卡组送去墓地 -/
  | send
  /-- 放到卡组最上面（`More.load`；只能选卡组的卡）。告知不幸的黑猫（陷阱卡） -/
  | top
  /-- 特殊召唤：从哪里（`SummonFrom`）、什么表示形式，和 `Effect.summonCard` 一样 -/
  | call (src : SummonFrom := { fromDeck := true }) (pos : Option Position := none)
  deriving Repr, DecidableEq

/-- **结算时选一种处理**（`More.either`）的一种：选 1 张满足 `f` 的卡，按 `to` 处理。`ifs`、`piles` 是这一种处理的条件
（`State.wayOpen`：「自己场上有……的场合，可以作为代替特殊召唤」），不满足的话不能选这一种 -/
structure Way where
  to : WayTo
  f : CardFilter
  ifs : List Control := []
  piles : List GraveCond := []
  deriving Repr, DecidableEq

/-- 结算时会让局面「变大」吗（从墓地选的，`Effect.safe`） -/
def Way.gains (w : Way) : Bool :=
  match w.to with
  | .add g => g
  | .send | .top => false
  | .call src _ => src.fromGrave

/-- 特殊召唤吗 -/
def Way.calls (w : Way) : Bool :=
  match w.to with
  | .call .. => true
  | _ => false

/-- 从卡组选卡吗（灰流丽，`Effect.fetches`） -/
def Way.digs (w : Way) : Bool :=
  match w.to with
  | .call src _ => src.fromDeck
  | .top => false
  | _ => true

/-- **作为对象的墓地的几只怪兽一起特殊召唤**（`Graves.call`、`State.callGraves`）：和 `Effect.reborn` 一样，`dfn` 为真时
表侧守备表示（刚鬼再战），`neg` 为真时效果无效（尖嘴鸟、永火将军），`lim` 是攻击限制（星遗物的引导：不能攻击） -/
structure GroupCall where
  dfn : Bool := false
  neg : Bool := false
  lim : AtkLimit := .free
  /-- 等级各不相同。刚鬼再战 -/
  levels : Bool := false
  /-- 结算时怪兽区的空位不够全部的话，一只也不特殊召唤（没有写的话，放得下几只就特殊召唤几只）。尖嘴鸟、永火将军、
  加特姆士的紧急指令 -/
  tight : Bool := false
  deriving Repr, DecidableEq

/-! ### 用效果盖放魔法·陷阱卡 -/

/-- **用效果把魔法·陷阱卡在自己场上盖放**的方法（`More.lay`、`Graves.lay`、`Card.resets`；`SetHow.put`）：这回合盖放的陷阱卡、
速攻魔法卡这回合不能发动（`SetCard.jammed`），别的魔法卡能发动 -/
structure SetHow where
  /-- 「这个效果盖放的卡在这个回合不能发动」：别的魔法卡也不能。古代的采掘机、威风妖怪·蛤蟆 -/
  lock : Bool := false
  /-- 「在盖放的回合也能发动」：陷阱卡、速攻魔法卡也能。鬼计巫妖 -/
  ready : Bool := false
  /-- 「从场上离开的场合除外」（`Card.outcast`）。编号系防护、微睡之罪宝-梦王鸦 -/
  ban : Bool := false
  deriving Repr, DecidableEq

/-- 结算时选 1 张满足 `f`（或者 `alt`）的魔法·陷阱卡盖放（`More.lay`）：从卡组、手卡、自己墓地 -/
structure Lay where
  f : CardFilter
  deck : Bool := true
  /-- 沙尘之大龙卷（只有手卡） -/
  hand : Bool := false
  grave : Bool := false
  how : SetHow := {}
  /-- 满足这个条件的也可以：鬼计巫妖（「鬼计」速攻魔法卡或者「鬼计」通常陷阱卡）、师徒的牵绊（4 种卡名里的 1 张） -/
  alt : Option CardFilter := none
  deriving Repr, DecidableEq

/-- 结算时选 1 张满足 `f` 的卡放到自己的卡组最上面（`More.load`）：从卡组、手卡、自己墓地。
`two` 为真时从卡组选的话卡组里要有 2 张以上（ygopro 的脚本在发动时看） -/
structure Load where
  f : CardFilter
  deck : Bool := true
  hand : Bool := false
  grave : Bool := false
  two : Bool := false
  deriving Repr, DecidableEq

/-- 以墓地的复数的卡为对象的效果（`Effect.graves`；对象是 `Target.graves`）。
`fs` 是要选的卡：每个条件和张数（一张卡只满足一个条件：假面充能的「英雄」怪兽和「变化」速攻魔法）；`up` 为假时每个条件
正好选那么多，为真时最多那么多，合计至少 1 张。`side` 是谁的墓地：`some .mine` 自己的，`some .opp` 对方的，`none` 双方的 -/
structure Graves where
  fs : List (CardFilter × Nat)
  up : Bool := false
  side : Option Side := some .mine
  to : GraveTo := .hand
  /-- 对象有一张已经不在墓地里了的话什么都不做（ygopro：`tg:FilterCount(Card.IsRelateToEffect,nil,e)~=5 then return`）。
  没有写的话，还在的照样处理。贪欲之壶（5 只怪兽回到卡组） -/
  all : Bool := false
  /-- 卡名都要不同。石油采掘 -/
  differ : Bool := false
  /-- 不是送到 `to`，是在发动的一方的场上一起特殊召唤（`to` 是 `.hand`，只用来算 `Effect.growth`）。三白骨区（3 只
  2 星以下的通常怪兽）、真红莲地毯（最多 2 只「共鸣者」怪兽）、加特姆士的紧急指令（双方墓地的 2 只「X-剑士」怪兽） -/
  call : Option GroupCall := none
  /-- 不是送到 `to`，是在发动的一方的场上盖放（只有自己墓地的魔法·陷阱卡；`State.layGraves`）。转生炎兽 猎鹰；
  「这张卡盖放」（`GraveFx.me`）也是。微睡之罪宝-梦王鸦 -/
  lay : Option SetHow := none
  /-- 不取对象，处理的是墓地里这个卡名的这张卡自己：在墓地诱发的效果（`GraveFx.on`；`State.ownGrave`）的「这张卡盖放」。
  编号系防护 -/
  own : Option String := none
  /-- 不取对象，处理的是这次战斗破坏送去墓地的那只对方怪兽：写在卡上的时候 `own` 是 `none`，诱发的时候按那只怪兽填上
  （`TrigEffect.withFoe`），之后和 `own` 一样，只是在对方的墓地里找。胡狼圣战士（回到卡组最上面） -/
  foe : Bool := false
  deriving Repr, DecidableEq

/-- 离开墓地的卡不算预算的：只是除外 -/
def Graves.light (g : Graves) : Bool := g.to == .banish && g.call.isNone && g.lay.isNone

/-- 合计最多选几张 -/
def Graves.most (g : Graves) : Nat := (g.fs.map (·.2)).sum

/-- 墓地的卡的效果（`Effect.graves`）结算时让预算多几张卡的：除外的 0，加入手卡、回到卡组、特殊召唤、盖放的是合计的张数 -/
def Graves.extra (g : Graves) : Nat := if g.light then 0 else g.most

/-! ### 两个对象，处理的方法不同（`Duo`） -/

/-- 两个对象处理方法不同的效果（`Duo`）的一半以什么为对象：场上的卡（`fs`：每个条件 1 张，和 `Effect.destroyCards` 一样），
或者墓地的卡（`g`，和 `Effect.graves` 一样） -/
structure Half where
  fs : List FieldFilter := []
  g : Option Graves := none
  deriving Repr, DecidableEq

/-- 前一半的对象怎么处理（`Duo.how`） -/
inductive Kick where
  /-- 破坏 -/
  | kill
  /-- 场上的卡除外 -/
  | banish
  /-- 场上的卡回到持有者的卡组。仪水镜的返魂术 -/
  | deck
  /-- 墓地的卡按 `Graves` 处理：除外（永火雷破、生者之书-禁断的咒术-），回到卡组（薰风的神官 穆斯托） -/
  | graves
  /-- 攻击力正好下降 `n`（攻击力不到 `n` 的话什么都不做）；`kinds` 不是空的话，发动时对象还要满足里面的一个条件
  （「「龙辉巧」怪兽或者仪式怪兽」）。星彩之龙辉巧 -/
  | lose (n : Nat) (kinds : List MonsterFilter := [])
  /-- 两只怪兽的原本攻击力交换（两只都还表侧表示在场上的话，直到回合结束；`State.barter`）。亚马逊诅咒师 -/
  | barter
  /-- 前一只的攻击力变成后一只的原本攻击力（两只都还表侧表示在场上的话，直到回合结束）。极星宝 布里希嘉·曼 -/
  | mimic
  /-- 前一只回到持有者的手卡，那样做的话后一只的攻击力上升前一只的原本攻击力数值（卡上写的）。淘气仙星的花束 -/
  | hand
  /-- 两只怪兽都写在前一半（`Duo.fst`），都变成里侧守备表示（发动时都要能变，`Monster.canHide`；结算时还能变的那些变）。
  月全食之书、活回忆之羽衣精 -/
  | hide
  deriving Repr, DecidableEq

/-- 后一半的对象发动时另外要满足的（前一半的对象已经离开场上的话算起，`State.without`） -/
inductive Seat where
  | free
  /-- 墓地的那只怪兽能特殊召唤、有空位（`Marks.zone`：放在哪里）。炎王炎环、刚鬼反派转正、生者之书-禁断的咒术- -/
  | call
  /-- 自己的那只怪兽的控制权能给对方、对方有空位。死之魔术箱 -/
  | give
  deriving Repr, DecidableEq

/-- **两个对象，处理的方法不同**（`More.duo`）：「以自己的 1 张……和对方的 1 张……为对象发动。那张自己的卡破坏，那张对方的卡
回到卡组」。这里写的是两边的对象，和前一半怎么处理；后一半是后半句（`Card.follow` 这些：前一半做到了的话（`Did`）
接着处理的效果，对象是 `FollowOn.second`）。`keep`：结算时前一半的对象还要满足它（猛突进：表侧表示的兽族怪兽），
默认只要还在场上 -/
structure Duo where
  how : Kick := .kill
  fst : Half
  snd : Half
  keep : FieldFilter := {}
  seat : Seat := .free
  deriving Repr, DecidableEq

/-- 前一半让预算多几张卡的（`More.extra`）：回到卡组的那一张、`Graves.extra`；两只怪兽变成里侧守备表示（每只 16）算 1 张 -/
def Duo.extra (d : Duo) : Nat :=
  match d.how with
  | .deck | .hand | .hide => 1
  | .graves => (d.fst.g.map Graves.extra).getD 0
  | _ => 0

/-- 结算时选好场上（手卡）的 1 张卡之后对它做什么（`More.wreck`） -/
inductive Touch where
  /-- 破坏 -/
  | kill
  /-- 送去墓地。珠泪哀歌族·鲁莎卡人鱼 -/
  | send
  /-- 对那张卡什么都不做，给与对方它的攻击力数值的伤害。征服斗魂 龙帝之枪 -/
  | scorch
  /-- 送去墓地，那之后对方回复那只怪兽原本的攻击力、守备力中高的数值（卡上写的）。念力抹除光 -/
  | atone
  /-- 回到持有者的手卡。凭依觉醒-螺旋龙 -/
  | back
  /-- 对那只怪兽什么都不做，给与对方它现在的原本攻击力（`State.origAtkOf`，大于 0 的才能选）数值的伤害。
  凭依觉醒-大稻荷火 -/
  | singe
  deriving Repr, DecidableEq

/-- 结算时再选卡、选做不做的效果（`Effect.more`、`State.more`） -/
inductive More where
  /-- 自己从手卡选 1 张满足 `f` 的卡丢弃、送去墓地或者放回卡组最下面、最上面（`Toss`）。手卡没有这样的卡的话什么都不做。
  只作为后半句（`Next.pick`）：暗黑界之雷（丢弃 1 张）、熔岩谷龙骑士（「熔岩」怪兽送去墓地）、白兵战型援助机器人（回到卡组最下面） -/
  | toss (f : CardFilter) (to : Toss)
  /-- 自己可以从卡组抽 `n` 张（选抽不抽；卡组不足 `n` 张时不能选抽）。只作为后半句（`Next.pick`）：同调贪欲 -/
  | mayDraw (n : Nat)
  /-- 从自己卡组选 1 只满足 `f`、卡组里还有同名卡的怪兽送去墓地，那 1 张同名卡加入手卡（卡组里没有这样的怪兽的话
  不能发动）。苦涩的决断（4 星以下的通常怪兽） -/
  | dupe (f : CardFilter)
  /-- 选场上的 1 张满足 `f` 的卡破坏（不取对象；没有这样的卡的话什么都不做）。`burn` 为真时，破坏的是怪兽的话给与对方
  它的攻击力数值的伤害。`hand` 为真时自己手卡的满足 `f.card` 的卡也可以选。`how` 是对选的卡做什么（`Touch`，默认是破坏）。
  `others` 为真时发动的怪兽自己不能选（「另外 1 只」）：`but` 是它的编号（处理时写上，`Effect.sparing`）。
  只作为后半句（`Next.pick`）：龙星的九支、阿努比斯的裁决（`burn`）、炎王兽 甘尼许（手卡、场上的炎属性怪兽，`others`） -/
  | wreck (f : FieldFilter) (burn : Bool := false) (hand : Bool := false) (how : Touch := .kill)
      (others : Bool := false) (but : Option Nat := none)
  /-- 双方场上（`f.side`）满足 `f`、现在的攻击力（`dfn` 为真的话是守备力；连接怪兽没有守备力，不满足）在 `cap` 以下的怪兽全部破坏
  （没有对象，结算时看；没有这样的怪兽的话不能发动）。`cap` 是按代价算的（`Meter`）。
  摩门、爆裂龙息（双方场上，守备力） -/
  | raze (f : MonsterFilter) (cap : Nat) (dfn : Bool := false)
  /-- 把卡变成超量素材（`Stack`） -/
  | stack (k : Stack)
  /-- 取除超量素材（`Strip`）。取除的素材送去持有者的墓地 -/
  | strip (k : Strip)
  /-- 以场上 1 只满足 `f` 的表侧表示怪兽为对象，处理的时候对它什么都不做：后半句按那只怪兽选卡（`Kin.tie`）。
  `cap` 是 `some n` 的话现在的攻击力要在 `n` 以下（机械复制术：500）。机械复制术、急袭猛禽-呼唤、对手登场！ -/
  | aim (f : MonsterFilter) (cap : Option Nat := none)
  /-- 选 1 张卡，在 `ws` 这几种处理里选一种（「加入手卡或者特殊召唤」）：选的是 `Target.altAt k t`，第 `k` 种处理选 `t`；选好之后
  这一环换成那一种处理的效果（`Link.steer`、`Way.effect`）。魔妖回天（加入手卡或者送去墓地）、光翼之龙（加入手卡，自己场上有
  「霸王龙 扎克」的话也可以特殊召唤） -/
  | either (ws : List Way)
  /-- 自己墓地选 1 张满足 `f` 的卡加入手卡（不取对象；没有的话什么都不做）。只作为后半句（`Next.pick`）：仪式的准备
  （仪式魔法卡）、气魄之力（守备力 1500 以下的战士族调整） -/
  | salvage (f : CardFilter)
  /-- 从卡组（手卡、自己墓地）选 1 张魔法·陷阱卡在自己场上盖放（`Lay`、`SetHow`）。勇炎星-猿胜（「炎舞」魔法卡）、
  沙尘之大龙卷（那之后，可以从手卡：`Next.pick`） -/
  | lay (z : Lay)
  /-- 两个对象，处理的方法不同（`Duo`） -/
  | duo (d : Duo)
  /-- 从卡组（手卡、自己墓地）选 1 张卡放到自己的卡组最上面（`Load`）。火山转轮（「火山」怪兽） -/
  | load (z : Load)
  /-- 看自己（`foe` 为真：对方）的卡组最上面的 `n` 张，用喜欢的顺序放回卡组最上面；卡组不够 `n` 张的话有几张看几张，
  `need` 为真时不能发动。选的是 `.discard`：新的顺序（`Player.sortOk`）。魔导书整理（3 张，`need`）、眼球大王（最多 5 张：
  看 5 张、后面的不动也一样） -/
  | sort (n : Nat) (foe : Bool := false) (need : Bool := false)
  deriving Repr, DecidableEq

/-- 以怪兽为对象的（`Effect.aims`）：叠放、取除素材的对象 -/
def More.aims : More → Bool
  | .stack k => k.on != .free
  | .strip k => k.on == .aim
  | .aim .. | .duo _ => true
  | _ => false

/-- 结算时让预算多几张卡的（每张 86；`Under.gains`、`Way.gains`、`Duo.extra`） -/
def More.extra : More → Nat
  | .stack k => k.what.gains.toNat
  | .either ws => (ws.any Way.gains).toNat
  | .salvage _ => 1
  | .lay z => z.grave.toNat
  | .load z => z.grave.toNat
  | .duo d => d.extra
  | .wreck _ _ _ .back .. => 1
  | _ => 0

/-- 结算时会让局面「变大」吗 -/
def More.gains (m : More) : Bool := m.extra != 0

/-- 发动效果的怪兽自己可以多攻击的方法（`Effect.strikes`） -/
inductive Strikes where
  /-- 这回合可以攻击 2 次（`Monster.twice`）：结算时它还表侧表示在场上的话才可以。灰翼龙 -/
  | twice
  /-- 只再 1 次可以继续攻击（`State.encore`，ygopro 的 `Duel.ChainAttack`）。`foes` 为真的话只能向怪兽攻击：
  这回合之后不能直接攻击。核成双刀手；冥界浊龙 龙叹（`foes`） -/
  | encore (foes : Bool := false)
  deriving Repr, DecidableEq

/--
卡的效果：一个很小的领域专用语言。和炉石那边一样，效果是**数据**，
它的含义只由 `Rules.lean` 里的 `State.resolve` 给出。「自己」「对方」都是相对于发动效果的一方。
-/
inductive Effect where
  /-- 自己从卡组抽 `n` 张（卡组不足 `n` 张时不能发动）。强欲之壶 -/
  | draw (n : Nat)
  /-- 自己基本分回复 `n`。红色药剂 -/
  | gainLP (n : Nat)
  /-- 给与对方 `toOpp` 伤害，给与自己 `toMe` 伤害。火球（500, 0）、火炎地狱（1000, 500） -/
  | damage (toOpp toMe : Nat)
  /-- 破坏自己场上（`mine`）和 / 或对方场上（`opp`）满足 `f` 的全部怪兽（默认是全部怪兽，里侧表示的也算）。
  黑洞、雷击；战士抹杀（场上表侧表示的战士族怪兽：`{ races := [.warrior] }`，里侧表示的怪兽不算）。
  范围内没有满足条件的怪兽时不能发动。`burn` 不是 0 的话，之后给与对方 `burn` × 破坏的怪兽数的伤害
  （`grave` 为真时只数送去墓地的：衍生物消失、灵摆怪兽加入额外卡组，不算）。
  雷轰（自己场上的全部怪兽，每只 300）、冰晶（场上表侧表示的水属性怪兽，送去墓地的每只 500） -/
  | destroyMonsters (mine opp : Bool) (f : MonsterFilter := { faceDown := true }) (burn : Nat := 0)
      (grave : Bool := false)
  /-- 以场上 1 只满足 `p.f` 的表侧表示怪兽为对象，攻击力（`p.dfn` 为真时还有守备力）上升或下降 `p.n`
  直到回合结束（`Pump`）。突进、盾矛、弱体化之假面 -/
  | pump (p : Pump)
  /-- 发动这个效果的怪兽自己的攻击力变化（`Grow`、`State.growBy`）。和 `turnSet` 一样，这一环记着那只怪兽
  （`TrigEffect.selfRef`；不是以它为对象）：结算时它还表侧表示在场上才变化（ygopro：`IsRelateToEffect`、`IsFaceup`） -/
  | grow (g : Grow)
  /-- 场上满足条件的怪兽全部攻击力变化（`Raise`；没有对象） -/
  | raise (r : Raise)
  /-- 攻击力·守备力变成某个数值（`SetStat`、`State.applySet`） -/
  | setStat (z : SetStat)
  /-- 表侧表示的怪兽变成里侧守备表示（`Hide`）：以 1 只为对象（月之书），或者全部（日全食之书） -/
  | toFaceDown (h : Hide := {})
  /-- 把发动这个效果的怪兽自己变成里侧守备表示（起动效果 `TrigEffect.turnSet`）。这一环记着那只怪兽
  （`IgnEffect.selfRef`；不是以它为对象）：结算时它还表侧表示在场上的话变成里侧守备表示，和月之书一样之前受到的效果
  （攻击力上升这些）消失、装备卡送去墓地，但是「1 回合 1 次」不重置（`MonsterSpec.keepsOnce`）。
  反转时会诱发效果的怪兽（`MonsterSpec.canTurnSet`）要写 `again`：之后又能诱发，发动要用掉 1 次
  `Player.effectsLeft`。死亡骆驼、圣甲虫群、石像迎击炮；雀姐妹（`again`） -/
  | turnSet (again : Bool := false)
  /-- 发动这个效果的怪兽自己按 `p` 改变表示形式（诱发效果 `TrigEffect.selfPos`）。这一环记着那只怪兽（`TrigEffect.selfRef`）：
  结算时它还在场上、`p` 改变它的话才改变。暗黑剑龙（攻击表示变成守备表示）、机巧忍者 九一九（表侧的互相变）。
  `stop` 为真时「那样做的话，那次攻击无效」：娱乐伙伴 小艇水黾 -/
  | selfPos (p : PosMap) (stop : Bool := false)
  /-- 发动这个效果的怪兽自己可以多攻击（`Strikes`；起动效果 `TrigEffect.twice`、诱发效果 `TrigEffect.encore`）。
  这一环记着那只怪兽（`IgnEffect.selfRef`、`TrigEffect.selfRef`） -/
  | strikes (k : Strikes)
  /-- 以对方场上 1 只守备表示怪兽为对象，变成攻击表示（里侧的翻成表侧）。『守备』封禁 -/
  | toAttack
  /-- 自己场上（`mine`）和 / 或对方场上（`opp`）的怪兽全部按 `p` 改变表示形式（`PosMap`，没有对象）；
  范围内没有会改变表示形式的怪兽时不能发动。伊塔库亚的暴风、重力解除、地震、进入禁止！No Entry！！、卡片反转者、沙漠之光 -/
  | positions (mine opp : Bool) (p : PosMap)
  /-- 以自己场上（`mine`）或对方场上（`opp`）1 只会按 `p` 改变表示形式的怪兽为对象，按它结算时的表示形式改变
  （那时 `p` 不改变它的话什么都不做）。『攻击』封禁（对方表侧攻击表示的怪兽变成守备表示）、
  太阳之书（场上里侧表示的怪兽变成表侧攻击表示） -/
  | repos (mine opp : Bool) (p : PosMap)
  /-- 以双方墓地（`own` 为真时只限自己墓地）1 只满足 `f` 的怪兽为对象，在自己场上特殊召唤（攻击表示；
  `dfn` 为真时表侧守备表示，连接怪兽不能这样特殊召唤，选不到）。
  死者苏生；苏生纹章（「纹章兽」怪兽）、银龙的轰咆（龙族通常怪兽）只以自己墓地满足条件的怪兽为对象；
  战线复归、浮上守备表示特殊召唤。`neg` 为真时特殊召唤的怪兽效果无效（`Monster.negate`）。
  留在场上的卡（活死人的呼声、过早的埋葬）之后和这只怪兽连在一起（怎么连着见 `Card.bond`）。
  这回合不能特殊召唤的话不能发动，发动之后才不能特殊召唤的话（连锁上后面的卡的誓约）结算时不特殊召唤。
  `pile` 是对象在哪里（`Pile`）：除外状态（`Target.banished`）的奇迹之光临（天使族）、化石岩之解放（岩石族）、
  暗次元之解放（暗属性）、异次元复活；墓地或除外状态的紧急物体显形（自己的 5 星以下的念动力族）、
  超越天翔（双方的恐龙族）。`lim` 是特殊召唤的怪兽的攻击限制（`Monster.limit`）：沉默的死者（不能攻击）。
  `wake` 为真时特殊召唤的二重怪兽变成再度召唤的状态（`Monster.wake`）：炎妖蝶 维尔普斯。
  `down` 为真时是里侧守备表示（`dfn` 也为真）：爆裂埋伏。
  `out` 为真时特殊召唤的怪兽从场上离开的场合除外（`Monster.outcast`）：刚炎之剑士。
  `foe` 为真时（`own` 是假）只限对方墓地：自律行动装置 -/
  | reborn (own : Bool) (f : CardFilter := {}) (dfn : Bool := false) (neg : Bool := false) (pile : Pile := .grave)
      (lim : AtkLimit := .free) (wake : Bool := false) (down : Bool := false) (out : Bool := false)
      (foe : Bool := false)
  /-- 破坏自己（`mine`）和 / 或对方（`opp`）的魔法与陷阱区的全部卡。大风暴、鹰身女妖的羽毛扫。
  范围内没有卡时不能发动。 -/
  | destroySpellTraps (mine opp : Bool)
  /-- 场上符合条件的卡全部破坏（`Sweep`；不取对象，结算时在范围里的卡一起破坏）。范围内没有卡时不能发动
  （不算发动的这张卡自己，`State.onlySelf`）。扰乱三角飓风！！、最终战争、武装解除、邪气退散、狮鹫的羽毛扫 -/
  | sweep (w : Sweep)
  /-- 自己（`mine`）和 / 或对方（`opp`）场上盖放的魔法·陷阱卡全部回到手卡（`State.bounceSets`）。范围内没有盖放的卡时
  不能发动。盖放的卡回到手卡预算不变。局部性飓风 -/
  | bounceSets (mine opp : Bool)
  /-- 以场上 1 张魔法陷阱卡为对象，破坏（`banish` 为真时除外）。旋风 -/
  | removeSpellTrap (banish : Bool)
  /-- 对方场上攻击表示（`attackPos`）或守备表示（否则）的怪兽全部破坏（`banish` 为真时除外）。
  对方场上没有这样的怪兽时不能发动；发动条件是对方场上有 `min` 只以上这样的怪兽（闪光防护罩 -光明之力-：
  对方场上攻击表示怪兽有 3 只以上存在的场合）。`burn` 为真时，之后自己受到破坏的怪兽的原本攻击力合计一半
  （小数舍去）的伤害，那之后自己基本分还有剩的话给与对方相同数值的伤害（业炎防护罩 -火焰之力-；ygopro：
  `Duel.GetOperatedGroup()` 的 `GetTextAttack()`，`Duel.GetLP(tp)>0 and dam>0` 才给与对方伤害）。
  神圣防护罩 -反射镜力-、邪恶防护罩 -暗黑之力-（除外守备表示的） -/
  | massRemoval (attackPos banish : Bool) (min : Nat := 1) (burn : Bool := false)
  /-- 以攻击的怪兽为对象，破坏（`banish` 为真时除外），之后给与对方 `burn` 伤害。炸裂装甲、次元幽闭；
  `aim` 为假时不取对象（`Effect.aims`）。毒蝎的陷阱 -/
  | removeAttacker (banish : Bool) (burn : Nat) (aim : Bool := true)
  /-- 以攻击的怪兽为对象，攻击无效（`endBattle` 为真时之后结束战斗阶段），再按 `reward` 附加效果。
  攻击无力化、魔法筒；`aim` 为假时不取对象（`Effect.aims`）。速攻稻草人 -/
  | negateAttack (endBattle : Bool) (reward : Reward) (aim : Bool := true)
  /-- 改变攻击对象（`Redirect`、`State.redirect`；不取对象）。星光体障壁、死体守卫者、地缚灵的引诱、二重巴塞舞姿 -/
  | redirect (r : Redirect)
  /-- 对攻击的怪兽（和攻击对象）做什么（`Smite`）。神圣标枪、仇恨炸弹、黏土冲撞、穿刺的落穴 -/
  | smite (z : Smite)
  /-- 以召唤的怪兽（灵摆召唤的话是召唤的全部怪兽）为对象，其中结算时还表侧表示在场上、攻击力 `minAtk` 以上的破坏
  （`banish` 为真时破坏之后除外）。发动时其中要有一只满足条件。落穴；`aim` 为假时不取对象（`Effect.aims`）。奈落的落穴 -/
  | destroySummoned (minAtk : Nat := 0) (banish : Bool := false) (aim : Bool := true)
  /-- 这回合对方不能宣言攻击。威吓之咆哮。`over` 为真的话是战斗阶段结束（`State.endBattle`；不在战斗阶段的话什么都不做）：
  D-幸运、超电磁龟、纹章变换 -/
  | noAttacks (over : Bool := false)
  /-- 这回合自己不受战斗伤害，自己的怪兽不会被战斗破坏。和睦的使者 -/
  | waboku
  /-- 这次战斗自己不受战斗伤害。栗子球：自己要受到这次战斗的伤害时才能发动（`State.takesBattleDamage`） -/
  | noBattleDamage
  /-- 这次战斗自己不受战斗伤害，之后自己抽 `n` 张。自己要受到这次战斗的伤害、卡组有 `n` 张以上时才能发动
  （ygopro：`Duel.GetBattleDamage(tp)>0`、`Duel.IsPlayerCanDraw(tp,1)`）。护卫防壁 -/
  | shieldDraw (n : Nat)
  /-- 连锁上前一环的发动无效并破坏（`bribe` 为真时，发动它的一方抽 1 张，所以它的卡组要有卡才能发动）：魔法陷阱卡的话破坏那张卡，
  怪兽的效果的话破坏那只怪兽（还表侧表示在场上的话）。盗贼的七道具、魔宫的贿赂、死灵骑士、无偿交换 -/
  | negateActivation (z : Negation)
  /-- 召唤之际（`Event.summoning`）：那次召唤的满足 `f` 的怪兽召唤无效，然后破坏（`fate`）。破坏的怪兽不是从场上
  送去墓地（还没有召唤成功）：「从场上离开时」「送去墓地时」的效果不诱发，灵摆怪兽也送去墓地，不算正规召唤过
  （`Card.proper`）；反转召唤被无效的怪兽本来就在场上，和别的效果破坏一样。时点是 `alt` 的发动时（`SumWhen.alt`）
  的话，和 `negateActivation {}` 一样：那个发动无效并破坏。
  神之宣告、升天之角笛、升天之黑角笛（破坏），混沌落穴（光·暗属性，除外），反冲（回到手卡） -/
  | negateSummon (f : MonsterFilter) (fate : Fate)
  /-- 发动时没有效果，只是把卡放到场上（场地魔法、永续魔法、永续陷阱） -/
  | nothing
  /-- 以满足 `f` 的 1 只怪兽为对象：结算时这张卡留在场上，作用于这只怪兽。装备魔法、六芒星之咒缚。
  `grab` 为真时：这张卡装备着的时候自己得到那只怪兽的控制权（`State.grab`、`State.regrip`），所以只能选控制权能变更、
  自己的怪兽区放得下的怪兽。强夺 -/
  | attach (f : MonsterFilter) (grab : Bool := false)
  /-- 以满足 `f` 的场上 1 只怪兽为对象，破坏。食人虫。条件有表示形式（盾碎的守备表示）、怪兽的种类
  （融合体驱除装置的融合怪兽）的话，结算时对象不再是那种表示形式、变成了里侧表示就不破坏（`MonsterFilter.stillOk`）。
  `banish` 为真时除外：东方龙（对方场上的同调怪兽） -/
  | destroyMonster (f : MonsterFilter) (banish : Bool := false)
  /-- 以场上满足 `f` 的 1 张卡（怪兽或者魔法与陷阱区的卡）为对象，破坏（`banish` 为真时除外）。雷破（场上 1 张卡）、
  龙卷（场上 1 张表侧表示的魔法·陷阱卡）、地帝 格兰玛格（场上 1 张盖放的卡）、黑核（除外场上 1 只表侧表示怪兽）。
  结算时对象变成了不满足 `f` 的表示形式（比如盖放的卡被翻开）的话不破坏（不除外）。
  `draw` 不是 0 的话，破坏了的话之后自己从卡组抽 `draw` 张（卡组不足 `draw` 张时不能发动）：
  鱼弹突击（解放 1 只鱼族怪兽）、粗人对刺（解放 1 只战士族怪兽），场上 1 张卡，抽 1 张。
  `burn` 是 `some (g, k)` 的话，离场了的是满足 `g` 的怪兽卡（衍生物不算）的场合，再给与对方 `k` 伤害（`State.burnIf`）：
  邪帝 盖乌斯（除外场上 1 张卡，暗属性怪兽，1000） -/
  | destroyCard (f : FieldFilter) (banish : Bool := false) (draw : Nat := 0) (burn : Option (CardFilter × Nat) := none)
  /-- 以场上的复数的卡为对象，一起破坏（`Target.cards`）：第 `k` 张对象要满足 `fs` 的第 `k` 个条件，各不相同；
  `upTo` 为真时是「最多 `fs.length` 张」（至少 1 张），否则正好 `fs.length` 张。结算时还在场上、
  还是对象的条件里的表示形式的对象一起破坏（ygopro：`GetChainInfo(0,CHAININFO_TARGET_CARDS)` 里
  `IsRelateToEffect` 的卡 `Duel.Destroy`），不在了的对象不管。两个对象的条件相同时只是顺序不同的选法算一种
  （编号小的在前，`State.refFor`）。
  二重旋风（自己的 1 张魔法·陷阱卡和对方的 1 张魔法·陷阱卡）、超兽的咆哮（自己的 1 只怪兽和对方场上 1 张卡）、
  神鸟攻击（解放 1 只鸟兽族怪兽，场上 2 张卡）、双龙卷（丢弃 1 张手卡，场上最多 2 张魔法·陷阱卡） -/
  | destroyCards (fs : List FieldFilter) (upTo : Bool := false)
  /-- 从自己的 `src`（手卡、卡组、墓地里写着的几处）特殊召唤 1 只满足 `f` 的怪兽，表示形式是 `pos`
  （`none`：表侧攻击表示或表侧守备表示，自己选）。巨大老鼠、三叉戟战士、古之规则、光子引导、紧急瞬间移动、
  黑魔术的帷幕（手卡或墓地） -/
  | summonCard (src : SummonFrom) (f : CardFilter) (pos : Option Position)
  /-- 从自己卡组（`fromGrave` 为真时：卡组或墓地）把 1 张满足 `f` 的卡加入手卡；`lock` 为真时，
  这回合自己不能发动这个卡名的卡和效果。三眼怪、增援、召唤师的技艺、星球改造、龙破坏之证（卡组或墓地）。
  能从墓地选魔法陷阱卡的（占术姬 弓箭风精、火山火箭弹）只有怪兽的效果有（`Effect.growth` 是 86） -/
  | search (f : CardFilter) (lock : Bool) (fromGrave : Bool)
  /-- 以自己墓地 1 张满足 `f` 的卡为对象，加入手卡。魔法石采掘、魔法再生（魔法卡），死者转生（怪兽）。
  先支付代价、再选对象（「丢弃 2 张手卡，然后以……为对象」：可以选作为代价送去墓地的卡，见 `State.activateCard`）。
  可以选魔法陷阱卡（`f` 的种类不是怪兽卡）、又没有丢弃手卡的代价的话，发动要用掉 `Player.effectsLeft`（`Card.fee`）。
  `pile` 是对象在哪里（`Pile`）：除外状态的牙龙转生（龙族）、救援光（光属性）、混沌之种（光属性或暗属性的战士族） -/
  | recover (f : CardFilter) (pile : Pile := .grave)
  /-- 以攻击的怪兽为对象，那只怪兽的攻击力只在这次伤害计算时变成 0。雷魔神-桑迦、风魔神-修迦、水魔神-斯迦 -/
  | zeroAttacker
  /-- 从额外卡组融合召唤 1 只满足 `f` 的融合怪兽（表侧攻击表示或表侧守备表示，自己选），素材是 `m` 说的那些：不写的话是
  自己的手卡·场上的怪兽，送去墓地。融合怪兽和素材都在结算时才选。融合、瞬间融合（只有场上的）、奇迹融合（场上·墓地的，除外）、
  超融合（双方场上的） -/
  | fusion (f : CardFilter) (m : Melt := {})
  /-- 从自己的额外卡组把 1 只满足 `f` 的怪兽特殊召唤（表侧攻击表示或表侧守备表示，自己选；结算时才选），`m` 是怎么召唤：
  不写的话不用素材（电子革命；星光大道的星尘龙：「必须融合（同调……）召唤」的怪兽不行，不算正规召唤过，
  `Monster.improper`）；`Call.fus` 当作融合召唤，要是融合怪兽（简易融合、简素融合：「必须融合召唤」的怪兽也可以，算正规召唤过）；
  `Call.rank` 当作超量召唤，用自己场上的 1 只怪兽作为素材（升阶魔法）。召唤方法是 `Call.how`，`Call.lim` 是攻击限制 -/
  | fromExtra (f : CardFilter) (m : Call := {})
  /-- 仪式召唤：自己手卡 1 只满足 `f` 的仪式怪兽（`MonsterSpec.ritual`），解放自己的手卡·场上的怪兽，
  等级合计在那只怪兽的等级以上（`exact` 为真时：正好等于），表侧攻击表示或表侧守备表示（自己选）特殊召唤。
  仪式怪兽和解放的怪兽都在结算时才选（`State.ritualOk`）。混沌的仪式（「混沌战士」）、与奈落的契约（暗属性，正好等于）。
  别的地方的仪式怪兽、素材，不用素材的写在 `m` 里（`Rite`）；怪兽的效果也可以（巨石遗物·海基思） -/
  | ritual (f : CardFilter) (exact : Bool) (m : Rite := {})
  /-- 从自己墓地的灵摆怪兽和额外卡组里表侧表示的灵摆怪兽（`Player.extraUp`）之中选合计 3 只回到卡组，
  之后自己从卡组抽 2 张。金满之壶。发动时要有 3 只可以选的灵摆怪兽，卡组要有 2 张；结算时才选，
  那时不到 3 只的话什么都不做。回到卡组的卡放在卡组最下面（卡组洗切不建模）。
  一回合里每一方只能结算一次（`Player.refilled`，见 `TurnBound.lean`：卡组多了 3 张卡）：
  金满之壶「1 回合只能发动 1 张」，发动被无效的话也没有结算，所以和真实游戏一样 -/
  | refill
  /-- 以对方墓地 1 张满足 `f` 的卡为对象，除外（结算时它还在墓地里的话）。D.D.乌鸦、卡片除外士。
  对方墓地里没有满足条件的卡时不能发动 -/
  | banishGrave (f : CardFilter)
  /-- 以墓地的复数的卡为对象（`Graves`、`Target.graves`），一起除外、加入手卡或者回到卡组（`Graves.to`）。
  结算时还在墓地里的对象处理，已经不在了的不管（ygopro：`GetChainInfo(0,CHAININFO_TARGET_CARDS)` 里
  `IsRelateToEffect` 的卡；`Graves.all` 的要都在）。除外：魂之解放（双方的墓地最多 5 张）、掘墓的食尸鬼（对方墓地最多 2 只
  怪兽）、魔弹-舞动之针、正义盟军 周期解读虫（手坑）；加入手卡：暗之量产工厂（2 只通常怪兽）、来自暗黑的军势；回到卡组：
  贪欲之壶（5 只怪兽，然后抽 2 张）、转生的预言（双方的墓地 2 张）。加入手卡、回到卡组会让局面「变大」
  （`Effect.growth`：每张 86），发动要用掉 `Player.effectsLeft` -/
  | graves (g : Graves)
  /-- 以场上满足 `f` 的 1 张卡为对象，回到持有者的手卡（结算时它还是满足 `f` 的表示形式的话）。强制脱出装置（场上 1 只怪兽）。
  额外卡组的怪兽回到额外卡组，下面的超量素材送去墓地，连着它的装备卡（暗之咒缚、过早的埋葬）送去墓地；
  活死人的呼声、六芒星之咒缚只在它的怪兽被破坏时才破坏，不连着怪兽留在场上（`State.release`）。回到手卡不是送去墓地，
  「送去墓地时」的效果不诱发。会让局面「变大」（`Effect.safe`、`Effect.growth`）：只能选盖放的魔法陷阱卡时安全，
  能选表侧表示的魔法陷阱卡、又没有丢弃手卡的代价的话，发动要用掉 `Player.effectsLeft`（`Card.fee`）。
  `to` 是回到哪里（`Home`）：振出（怪兽）、凤翼的爆风（对方场上的卡）是卡组最上面 -/
  | bounce (f : FieldFilter) (to : Home := .hand)
  /-- 以场上的复数的卡为对象，一起回到持有者的手卡（`Target.cards`，和 `destroyCards` 一样：第 `k` 张对象满足 `fs` 的
  第 `k` 个条件，`upTo` 为真时是「最多 `fs.length` 张」）。结算时还在场上、还是对象的条件里的表示形式的回到手卡，不在了的
  对象不管（`State.bounceAll`）。每张最多让预算增加 86（`Effect.growth`），所以只有怪兽的效果能用（用掉
  `Player.effectsLeft`）。企鹅士兵（场上最多 2 只怪兽）、XX-剑士 雷吉格拉（对方场上最多 2 张魔法·陷阱卡）。
  `to` 是回到哪里（`Home`） -/
  | bounceCards (fs : List FieldFilter) (upTo : Bool := false) (to : Home := .hand)
  /-- 以对方场上 1 只满足 `f`、`h.only` 的怪兽为对象（`Take`；`h.how` 是 `give` 的话以自己场上的怪兽为对象，交给对方），
  得到它的控制权，放在自己的 `zone`（发动时和对象一起选，`Target.take`；连接怪兽选主要怪兽区的一格，其他怪兽是
  `.main`）。「控制权不能变更」的怪兽（`MonsterSpec.steady`）不能选。
  心变、洗脑（支付 800 基本分，表侧表示的、可以通常召唤的怪兽）、恶魔驯服者（反转，恶魔族）。
  「直到结束阶段」：模型只到这回合结束，控制权在这之前不会回去。
  结算时对象已经不在对方场上、或者不再满足条件（比如变成了里侧表示）的话不处理；自己主要怪兽区放不下的话那只怪兽破坏
  （ygopro 的 `get_control`）。控制权转移不是召唤，那只怪兽的攻击次数、表示形式、这回合召唤过没有都不变；
  持有者不变（`Monster.foreign` 反过来），离场时回到持有者的墓地；装备在它身上的卡还连着它 -/
  | control (f : MonsterFilter) (h : Take := {})
  /-- 不取对象，得到对方场上满足 `f` 的全部怪兽的控制权（`State.handAll`）。发动时要有这样的怪兽，自己的怪兽区要全部放得下。
  凭依的血魂（表侧表示的 3 星以下） -/
  | controlAll (f : MonsterFilter)
  /-- 这张卡（记在这一环上，`TrigEffect.selfRef`）的控制权交给对方。异次元的案内人 -/
  | giveSelf
  /-- 以自己场上 1 只满足 `f` 的怪兽和对方场上 1 只满足 `g` 的怪兽为对象（`Target.swap`），交换它们的控制权
  （`State.swapPair`）。两只都要能变更控制权，各自离开之后对方要放得下。结算时两只都还在场上、控制者不同、
  都不是不受影响的话才交换（少了一样就整个不处理，ygopro 的 `field::swap_control`）；`up` 为真时结算时还都要表侧表示。
  `stuck` 为真时，交换了的 2 只怪兽这回合不能改变表示形式（`Monster.posChanged`）。
  TG1-EM1（「科技属」）、超量逆转（双方的超量怪兽）、强制切断（连接怪兽以外的和连接怪兽）、
  薰风的疾风 莉兹、念力跳跃者（`up`、`stuck`） -/
  | swap (f g : MonsterFilter) (up stuck : Bool := false)
  /-- 以对方场上 1 只怪兽为对象（`Target.take`：和对象一起选它放在自己的哪里），和这张卡交换控制权
  （`TrigEffect.selfRef` 把这张卡也记在这一环上）。王座侵略者 -/
  | swapSelf
  /-- 双方场上的怪兽全部交换控制权（`State.swapAll`）。双方怪兽的数量要相同（至少 1 只），全部能变更控制权，
  双方都要放得下；结算时再看一次。对调英雄 -/
  | swapAll
  /-- 不取对象，双方各选自己场上的 1 只怪兽，交换控制权。结算时才选，分两步：发动的一方先选自己场上 1 只满足 `f` 的怪兽，
  这一环就变成 `cede (some id)`（`Link.next`），再由对方选。选的怪兽都要能变更控制权，自己离开之后自己的怪兽区还放得下
  （`State.tradable`）；`loose` 为真时对方选的不看放不放得下（放不下的话交换不成）。发动时、结算时双方都要有这样的怪兽。
  `stuck` 为真时，交换了的 2 只怪兽这回合不能改变表示形式。
  强制转移（`stuck`，里侧表示的也可以选）、虏获装置（表侧表示的通常怪兽，`loose`） -/
  | trade (f : MonsterFilter) (loose stuck : Bool := false)
  /-- 不取对象，结算时对方选自己场上的 1 只怪兽，和编号 `a` 的怪兽交换控制权（选的条件、`loose`、`stuck` 和 `trade`
  一样）。编号 `a` 的怪兽不在自己场上、控制权不能变更、被战斗破坏了（`Monster.doomed`）这些情况，对方不选，什么也不做。
  强制转移、虏获装置的第二步，替身石人（`a` 是这张卡自己：发动时 `Effect.named` 记下） -/
  | cede (a : Option Nat) (loose stuck : Bool := false)
  /-- 场上的全部怪兽的控制权回到持有者（`State.returnAll`）。发动时要有控制者不是持有者的怪兽。所有者的刻印 -/
  | returnAll
  /-- 这张卡（记在这一环上）这回合可以直接攻击（`Monster.direct`）。机动城的齿轮巨人 -/
  | direct
  /-- 在自己场上（`opp` 为真时在对方场上）把 `n` 只衍生物 `t` 表侧守备表示特殊召唤（特殊召唤的是发动的一方）。
  替罪羊（4 只羊衍生物）、迷途的羔羊（2 只）、动态密码（1 只）、竹头木屑（在对方场上 2 只）。
  那一方的主要怪兽区要放得下 `n` 只、要能特殊召唤这种衍生物（`State.maySpecial`）才能发动；
  结算时再看一次，不满足的话一只都不特殊召唤。衍生物离场时消失（`State.toGrave`、`State.toHand`），
  不能成为超量素材，不能变成里侧表示。会让局面「变大」（`Effect.safe`） -/
  | tokens (t : TokenSpec) (n : Nat) (opp : Bool := false)
  /-- 自己从卡组抽 `n` 张，然后丢弃 `m` 张手卡（结算时选，可以选刚抽到的卡）。天使的施舍（3, 2）。
  卡组不足 `n` 张时不能发动；结算时抽到的不足 `n` 张的话不丢弃（ygopro：`Duel.Draw(p,d,REASON_EFFECT)==3` 才丢弃） -/
  | drawDiscard (n m : Nat)
  /-- 自己从卡组抽 `n` 张，那之后从手卡选 1 张满足 `f` 的卡除外（结算时选，可以选刚抽到的卡）；手卡没有这样的卡的话
  手卡全部送去墓地（不是丢弃）。暗之诱惑（暗属性怪兽）、凡人的施舍（通常怪兽）。卡组不足 `n` 张时不能发动；
  结算时抽到的不足 `n` 张的话后半句不处理 -/
  | drawBanish (n : Nat) (f : CardFilter)
  /-- 结算时再选卡、选做不做的效果（`More`）：从手卡丢弃 1 张、「可以抽卡」、苦涩的决断 -/
  | more (m : More)
  /-- 这回合自己不能……（`Oath`）：「……，直到回合结束时自己不能……」（`Follow`）。齿轮齿轮钻地人、水舞台装置 -/
  | swear (o : Oath)
  /-- 自己从卡组抽 `mine` 张，对方从卡组抽 `opp` 张；自己抽到了卡的话，之后对方基本分回复 `gain`。
  成金哥布林（1, 0, 1000）、强欲的赠物（0, 2, 0）。抽卡的一方卡组不足那么多张时不能发动 -/
  | draws (mine opp gain : Nat)
  /-- 自己抽卡直到手卡变成 `n` 张（结算时看手卡的张数，已经有 `n` 张以上的话不抽）。`need` 为真时，手卡不足 `n` 张、
  卡组有要抽的张数才能发动（选发的写法）；为假时总能发动（八俣大蛇，必发） -/
  | drawTo (n : Nat) (need : Bool)
  /-- 双方丢弃全部手卡，然后各自从卡组抽丢弃的张数（`n = some k` 时各自抽 `k` 张）。
  手札抹杀（发动时双方手卡合计至少 1 张、自己卡组至少有自己手卡的张数；这张卡已经离开手卡，不算）、
  变形壶（反转，各自抽 5 张）。卡组不够的话抽完为止（不会因为卡组没有卡而输） -/
  | handReset (n : Option Nat)
  /-- 「每有 1 张……」：给与对方（`gain` 为真时：自己基本分回复）`n` × 张数，张数在结算时数（`Tally`，`State.tally`）。
  革命（对方的手卡每张 200）、漏雷（对方场上的怪兽每只 400）、公墓炸弹（对方墓地的卡每张 100）、
  圣精灵的祝福（场上的怪兽每只回复 300）、元素充能（自己场上表侧表示的「元素英雄」怪兽每只回复 1000）。
  `t.need` 为真时数的地方一张都没有的话不能发动 -/
  | tally (n : Nat) (t : Tally) (gain : Bool := false)
  /-- 破坏这次战斗里和这张卡战斗的对方怪兽（不取对象；发动时记住它，结算时它还在对方场上、表示形式在 `pos` 里、
  满足 `f` 的话破坏）。只做怪兽在战斗里诱发的效果（`TrigWhen.clash`，`TrigEffect.destroyFoe`）、被战斗破坏之后的
  「那只对方怪兽破坏」（武神器-真经津，`State.slayer`）。
  一刀两断侍（只看还在不在：ygopro 的 `IsRelateToBattle`）、忍者头领 佐助、刷拉拉骑士（守备表示）、
  纳米破坏者（表侧表示的 3 星以下）、龙骨鬼（伤害步骤结束时） -/
  | destroyFoe (pos : List Position) (f : MonsterFilter)
  /-- 除外和这张卡战斗的对方怪兽（`self` 为真时：这张卡也除外；不取对象，发动时记住，结算时除外还在场上的）。
  正在被战斗破坏的怪兽也还在场上，除外的话不会送去墓地。正义盟军 未知轰击象、圣导骑士 伊什扎克、
  异次元的战士、D.D.暗杀者（`self`） -/
  | banishFoe (self : Bool)
  /-- 对和这张卡战斗的对方怪兽做 `k`（`FoeDo`；不取对象）。袋鼠冠军、入魔鬼火 -/
  | foeDo (k : FoeDo)
  /-- 破坏 `t` 的候选（`Top`）里攻击力（守备力）最高（最低）的 1 只怪兽（不取对象；`State.isTop`）。
  候选至少有 1 只才能发动；结算时最高的只有 1 只的话直接破坏，有几只相同的话停下来，发动的一方从中选 1 只
  （`State.choiceRef`；ygopro：`GetMaxGroup`，`tg:GetCount()>1` 时 `tg:Select(tp,1,1,nil)`），没有候选的话什么都不做。
  比较的是结算时的攻击力（守备力，`State.atkOf`、`State.defOf`）。槌击、万能地雷 阔剑式、地碎、地割 -/
  | destroyTop (t : Top)
  /-- 从自己卡组把满足 `f` 的 1 张卡送去墓地（不取对象）。卡组里有满足 `f` 的卡才能发动；结算时从卡组选 1 张
  （`State.choiceRef`；ygopro：`SelectMatchingCard(tp,…,LOCATION_DECK,0,1,1,nil)`、`SendtoGrave(g,REASON_EFFECT)`），
  没有的话什么都不做。卡组的卡计入预算、墓地的卡不计入，所以预算只会变少。
  愚蠢的埋葬（怪兽）、终末之骑士（召唤·反转召唤·特殊召唤成功时，暗属性怪兽）、沙尘之骑士（反转，地属性怪兽） -/
  | dump (f : CardFilter)
  /-- 对方从自己的卡组选满足 `f` 的 1 张卡送去墓地（不取对象，结算时由对方选：`Link.chooser`），没有的话什么都不做。
  `need` 为真时对方卡组要有卡才能发动（有没有满足 `f` 的不看）；为假时总能发动（必发）。
  武器库盗贼（装备魔法）、黑蝎盗掘团（给与对方战斗伤害时，魔法卡） -/
  | foeDump (f : CardFilter) (need : Bool := false)
  /-- 对方选自己的 1 张手卡丢弃（不取对象，结算时由对方选），没有手卡的话什么都不做。
  电气金鱼（直接攻击给与对方战斗伤害时） -/
  | foeDiscard
  /-- 对方丢弃全部手卡，然后抽 `n` 张。对方有手卡、卡组有 `n` 张才能发动；结算时没有手卡的话也不抽。礼物卡（5 张） -/
  | foeReset (n : Nat)
  /-- 双方各自从手卡选卡送去墓地（`Deal`）。结算时才选，分两步：先选的一方（`Deal.lead`）选好之后，这一环就变成
  `dealt d hs`（`Link.next`），再由另一方选，然后一起处理。发动的条件是双方都抽得到那么多张，`first` 是 0 的话双方的
  手卡（不算这张卡自己）还要够 `lose` 张。暗黑界的取引、手札断杀 -/
  | deal (d : Deal)
  /-- `deal` 的第二步：先选的一方选了 `hs`（编号是抽卡之后的手卡），等另一方选 -/
  | dealt (d : Deal) (hs : List Nat)
  /-- 看双方基本分的效果（`LPFx`）：身份转换、生命转换、英豪礼物、伤停补时、对活路的希望 -/
  | lp (k : LPFx)
  /-- 把自己卡组最上面 `mine` 张、对方卡组最上面 `opp` 张卡送去墓地（不用选，不取对象；卡组不够的话送到没有为止，
  ygopro 的 `Duel.DiscardDeck`）。`need` 为真时卡组要有那么多张才能发动（ygopro 的 `IsPlayerCanDiscardDeck`）。
  卡组的卡计入预算、墓地的卡不计入，所以预算只会变少。针虫的巢窟（自己 5 张，要有 5 张）、
  针虫（反转，对方 5 张）、吸血者、哥布林僵尸（给与对方战斗伤害时，对方 1 张） -/
  | mill (mine opp : Nat) (need : Bool := false)
  /-- 从自己卡组（手卡）特殊召唤任意数量的同名卡（`Swarm`）：结算时一次选好几张和各自的表示形式（`Target.many`），
  最多是怪兽区放得下的只数；之前先给与对方 `w.burn` 伤害、回复 `w.heal` 基本分，之后自己受到特殊召唤的只数 ×
  `w.hurt` 的伤害。卡离开卡组（手卡）、怪兽上场，预算只会变少。鬣狗、突击枪犬（被战斗破坏）、英雄小子（特殊召唤）、
  首领龟（召唤·反转召唤，手卡）、D少年组（反转）、巨型病毒、迅捷鼯鼠（被战斗破坏，必发） -/
  | swarm (w : Swarm)
  /-- 对方场上的表侧表示怪兽（`atkPos` 为真时只限攻击表示）全部攻击力下降 `n`（`per` 是 `some t` 的话下降
  `n` × 张数，`Tally` 相对于发动的一方，结算时数：`State.tally`；`need` 不看）。只对结算时在场上的怪兽有效
  （ygopro 给那时的每只怪兽一个效果），变成里侧表示的话和别的攻击力变化一样消失。对方场上没有这样的怪兽时
  不能发动。分断之壁（攻击表示的怪兽，对方场上的怪兽每只 800） -/
  | weaken (n : Nat) (atkPos : Bool) (per : Option Tally := none)
  /-- 自己回复（`gain` 为假时：给与对方）被战斗破坏送去墓地的自己的怪兽的数值（`FoeStat`，卡上写的数值）。
  只在战斗破坏之后的窗口里（`Trigger.battleDestroyed`）发动，结算时看那个窗口记着的怪兽（`State.lostValue`）。
  子机猎手（原本攻击力，回复） -/
  | lost (st : FoeStat) (gain : Bool)
  /-- 这回合，`to` 的怪兽有保护 `ws`（`Ward`：不会被战斗破坏、不能成为效果的对象、不会被效果破坏；只挡一部分效果的几种
  不一样的话是几个：亚马逊童军「不能成为怪兽的效果的对象」「不会被效果破坏」）。
  海龙神的加护、我我我防御、No.12 机甲忍者 红影、亚马逊童军、机装天使 引擎天兵、红莲守卫者 -/
  | ward (to : WardFor) (ws : List Ward)
  /-- 以场上 1 只怪兽为对象，送去墓地（`Send`）。即神佛、黑翼射击、暗黑终结龙、堕天使 迪赛尔、No.50 黑玉米号 -/
  | sendMonster (h : Send)
  /-- 对方场上的怪兽比自己场上的多 `gap` 只以上时才能发动：对方选自己场上的 1 只怪兽留下，别的全部送去墓地
  （按规则送去墓地：ygopro 的 `REASON_RULE`，「不受……的效果影响」也挡不住；对方只有 1 只的话什么也不做）。
  地磅计量（2 只）。`drop` 为真的话反过来：对方选的那 1 只送去墓地，别的留下（对方场上要有怪兽；`gap` 不看）。
  电子化天使-荼吉尼- -/
  | foeKeep (gap : Nat) (drop : Bool := false)
  /-- 这回合自己（`mine`）、对方（`opp`）不能发动 `g` 里的卡和效果（`Player.gags`、`State.gagged`；已经在连锁上的不受影响）。
  木鳞龙的鳞片（对方，陷阱卡）、惩罚游戏！（对方，魔法·陷阱卡）、大寒气（自己） -/
  | gag (mine opp : Bool) (g : Gag)
  /-- 这回合自己不受伤害（`Relief`） -/
  | relief (r : Relief)
  /-- 以盖放的魔法·陷阱卡为对象（`fs.length` 张，第 `k` 张满足第 `k` 个条件，和 `destroyCards` 一样）：它们不能发动
  （`State.jammed`）。`hold` 为假时是这回合（`SetCard.jammed`）；为真时是发动的卡表侧表示在场上的期间，记在那张卡上
  （怪兽的效果：`Monster.jams`；留在场上的魔法陷阱卡：`SetCard.jams`）。结算时还盖放着的才算。
  拘束足（墓地发动）、电力军曹（`hold`）、心镇壶（2 张，`hold`）、心镇壶的复制品、炎舞-「玉衡」（`hold`） -/
  | jam (fs : List FieldFilter) (hold : Bool := false)
  /-- 给与对方那只怪兽的原本攻击力一半（`whole` 为真的话是全部）的伤害：以对方场上 1 只满足 `f` 的怪兽为对象，结算时还表侧表示才给与。土俵间际。
  `heal` 为真时是自己回复那只怪兽现在的攻击力那么多的基本分（发动时、结算时攻击力都要大于 0）：红莲共鸣者 -/
  | halfHurt (f : MonsterFilter) (whole : Bool := false) (heal : Bool := false)
  /-- 发动时自己场上表侧表示、还没有再度召唤的二重怪兽全部变成再度召唤的状态（`Monster.wake`）；没有这样的怪兽时不能发动。
  发动时记下是哪几只（`Ref.cards`；不取对象），结算时还是这样的才变，一次最多 7 只（场上最多这么多）。力量解放 -/
  | rouse
  deriving Repr, DecidableEq

/-- 对象不写在动作里（`Target`）、但是取对象的效果：攻击的怪兽、召唤的怪兽。它们不能成为对象的话不能发动
（`State.aimOk`） -/
def Effect.aimsEvent : Effect → Bool
  | .removeAttacker _ _ aim | .negateAttack _ _ aim | .destroySummoned _ _ aim => aim
  | .smite z => z.aim
  | .zeroAttacker => true
  | _ => false

/-- 取对象的效果（`Source.aims`；ygopro 的 `EFFECT_FLAG_CARD_TARGET`） -/
def Effect.aims : Effect → Bool
  | .setStat z => z.targeted
  | .toFaceDown h => h.who == .one
  | .pump _ | .toAttack | .repos .. | .reborn .. | .removeSpellTrap _ | .attach .. | .destroyMonster ..
  | .destroyCard .. | .destroyCards .. | .bounceCards .. | .recover .. | .banishGrave _
  | .control ..
  | .swap .. | .swapSelf | .sendMonster _ | .jam .. | .halfHurt .. => true
  | .bounce f _ => !f.me
  | .fromExtra _ m => m.aimed
  | .graves g => g.own.isNone && !g.foe
  | .more m => m.aims
  | .ward (.one ..) _ => true
  | e => e.aimsEvent

/-- 结算时不会让局面「变大」的效果（见 `TurnBound.lean`）：除了把怪兽变回里侧表示（月之书：反转效果又能诱发了）、
特殊召唤衍生物、
让二重怪兽变成再度召唤的状态（力量解放：又有效果可以发动了）、
从墓地特殊召唤（死者苏生，可以从墓地特殊召唤的 `summonCard`）、从墓地加入手卡（可以从墓地检索的 `search`、以墓地的卡为对象的 `recover`）
和让怪兽或表侧表示的卡回到手卡（`bounce`、`FoeDo.back`：盖放的魔法陷阱卡回到手卡不变大；`negateSummon _ .hand`：召唤被无效的怪兽回到手卡）、
召唤、发动被无效的卡回到手卡或者卡组（`Negation.gives`）以外都是；把墓地的几张卡加入手卡、回到卡组（`graves`）也不是，除外是；
素材回到卡组的融合召唤（`Melt.sinks`）、翻开的怪兽可能变回里侧表示的（`PosMap.acid`）、把墓地的卡变成超量素材（`More.gains`）、场上的卡全部回到手卡或者卡组
（`Sweep.back`）也不是。
双方各选 1 只怪兽交换（`trade`）、双方各自从手卡选卡（`deal`）也不算：它们不让局面变大，但是要选两次，
第一次选完换成「安全」的 `cede`、`dealt`，这样每次选预算都减少。
怪兽的效果不是这样的话，发动时要用掉「会让局面变大的效果」的次数（`Player.effectsLeft`、`Effect.units`） -/
def Effect.safe : Effect → Bool
  | .toFaceDown _ | .reborn .. | .recover .. | .negateSummon _ .hand | .negateSummon _ .deck => false
  | .turnSet again => !again
  | .repos _ _ p => p.acid.isNone
  | .negateActivation z => !z.gives
  | .summonCard src _ _ => !src.fromGrave
  | .search _ _ g => !g
  | .bounce f _ => !f.monsters && !f.faceUp
  | .foeDo k => k.count == 0
  | .tokens .. | .trade .. | .deal .. | .bounceCards .. | .rouse => false
  | .sweep w => w.back.isNone
  | .graves g => g.light
  | .fusion _ m => !m.sinks
  | .ritual _ _ m => !m.grows
  | .more m => !m.gains
  | _ => true

/-- 效果结算时预算最多增加多少（见 `TurnBound.lean`）：「安全」的效果 0；从墓地把魔法陷阱卡加入手卡（`recover`、
可以从墓地检索的 `search`，种类不只是怪兽卡）86；让场上的卡回到手卡（`bounce`）：怪兽（离场的怪兽至少带走 4）、盖放的卡 82，
能选表侧表示的魔法陷阱卡的话 86；让最多 `n` 张卡回到手卡（`bounceCards`）`86 * n`；墓地的 `n` 张卡加入手卡、回到卡组、
一起特殊召唤（`graves`）、`n` 只素材回到卡组（`fusion`，`maxSunk`；`ritual`，`maxRite`）、场上的卡全部回到手卡或者卡组（`Sweep.back`，`maxSwept`）也是
`86 * n`；召唤被无效的怪兽回到卡组 `82 * 7`（最多 7 只）；发动被无效的卡回到手卡或者卡组 86；其他 82 -/
def Effect.growth (e : Effect) : Nat :=
  match e with
  | .recover f _ => if f.sort == .monster && f.also.isNone then 82 else 86
  | .search f _ true => if f.sort == .monster then 82 else 86
  | .bounce f _ => if !f.monsters && !f.faceUp then 0 else if f.spellTraps && f.faceUp then 86 else 82
  | .bounceCards fs .. => 86 * fs.length
  | .foeDo k => 86 * k.count
  | .sweep w => if w.back.isSome then 86 * maxSwept else 0
  | .graves g => if g.light then 0 else 86 * g.most
  | .negateSummon _ .deck => 82 * 7
  | .negateActivation z => 86 * z.gives.toNat
  | .fusion _ m => 86 * maxSunk * m.sinks.toNat
  | .ritual _ _ m => 82 * m.grows.toNat + 86 * maxRite * m.melt.sinks.toNat
  -- 每只怪兽最多 +8，每一方最多 7 只（`State.hideAll`）
  | .toFaceDown h => if h.who.single then 82 else 112
  | .more m => 86 * m.extra
  | _ => 82 * (!e.safe).toNat

/-- 怪兽的效果 `e` 发动一次用掉多少「会让局面变大的效果」的次数（`Player.effectsLeft`；每次在预算里算 90，放得下结算时
增加的 86）：「安全」的效果 0，别的一般是 1，让最多 `n` 张卡回到手卡的（`bounceCards`）、把墓地的 `n` 张卡加入手卡或者
放回卡组的（`graves`）差不多是 `n` -/
def Effect.units (e : Effect) : Nat := (e.growth + 85) / 86

/-- 包含特殊召唤怪兽的效果（神之警告能无效这样的发动，`NegAlt.summons`）：死者苏生、从手卡·卡组·墓地特殊召唤
（包括任意数量的 `swarm`）、融合召唤、从额外卡组特殊召唤（`fromExtra`）、仪式召唤、特殊召唤衍生物 -/
def Effect.spSummons : Effect → Bool
  | .reborn .. | .summonCard .. | .fusion .. | .fromExtra .. | .ritual .. | .tokens .. | .swarm _ => true
  | .more (.either ws) => ws.any Way.calls
  | .graves g => g.call.isSome
  | _ => false

/-- 怪兽在场上被用来召唤别的怪兽的方法（`TrigWhen.material`；ygopro 的 `EVENT_BE_MATERIAL` 的 `REASON_*`） -/
inductive MatFor where
  /-- 作为同调素材（`REASON_SYNCHRO`） -/
  | synchro
  /-- 作为连接素材（`REASON_LINK`） -/
  | link
  /-- 为上级召唤而解放（`REASON_SUMMON`；上级盖放不算） -/
  | tribute
  /-- 作为融合素材（`REASON_FUSION`；只用在 `BuryHow.used`） -/
  | fusion
  deriving Repr, DecidableEq

/-- 一次战斗的伤害步骤里，怪兽的效果诱发的三个时点 -/
inductive BattleTime where
  /-- 伤害步骤开始时：攻击对象被翻开、伤害计算之前（ygopro 的 `EVENT_BATTLE_START`） -/
  | start
  /-- 伤害计算后：战斗伤害已经给与，要被战斗破坏的怪兽已经决定、还在场上（ygopro 的 `EVENT_BATTLED`，
  `STATUS_BATTLE_DESTROYED`） -/
  | after
  /-- 伤害步骤结束时：战斗破坏的怪兽已经送去墓地（ygopro 的 `EVENT_DAMAGE_STEP_END`） -/
  | stop
  deriving Repr, DecidableEq

/-- 怪兽的诱发效果什么时候诱发 -/
inductive TrigWhen where
  /-- 反转：这张卡从里侧表示变成表侧表示时（反转召唤、被攻击翻开、被效果变成表侧表示）。食人虫 -/
  | flip
  /-- 这张卡通常召唤成功时（`flip` 为真时：通常召唤或者反转召唤成功时） -/
  | summoned (flip : Bool)
  /-- 「这张卡召唤·反转时」：通常召唤成功时，或者从里侧表示变成表侧表示时（反转召唤、被攻击翻开、被效果翻开；
  ygopro 的 `EVENT_SUMMON_SUCCESS` 和 `EVENT_FLIP`）。灵魂怪兽：龙宫之姬、凤凰、荒魂、沙尘之恶灵 -/
  | summonedOrFlip
  /-- 这张卡反转召唤成功时：只有反转召唤（被攻击翻开、被效果变成表侧表示都不诱发；ygopro 的
  `EVENT_FLIP_SUMMON_SUCCESS`）。死亡骆驼、圣甲虫群、隐形鸟 -/
  | flipSummoned
  /-- 这张卡被战斗破坏送去墓地时。巨大老鼠、杀人番茄 -/
  | battleDestroyed
  /-- 这张卡从场上送去墓地时（被破坏、被解放都算，除外不算）。三眼怪、黑森林的魔女 -/
  | toGrave
  /-- （场上的）这张卡被破坏送去墓地时（被战斗破坏、被卡的效果破坏、得到控制权放不下被规则破坏都算，被解放、作为素材不算；
  `effect` 为真时：只有被卡的效果破坏的时候）。ygopro 的脚本看 `IsReason(REASON_DESTROY)`（`effect` 为真时
  `REASON_DESTROY+REASON_EFFECT`），`field` 为真时（「场上的这张卡」）还看 `IsPreviousLocation(LOCATION_ONFIELD)`
  （`TrigEvent.toGrave`、`Gone`）。不看位置的（`field` 为假）召唤被无效、被破坏的时候也诱发（`TrigEvent.negated`：
  ygopro 里召唤被无效的怪兽 `previous.location` 是 0，没有从场上离开）。
  水精鳞-深渊琳德（场上，被破坏）、杀人马铃薯、暗海救生圈、XX-剑士 加尔塞姆（场上，被卡的效果破坏）、
  重装机甲 装甲车龙（被破坏）、小角龙、死之花、薰风松鼠（被卡的效果破坏）。科技属 强力角斗士的「场上的这张卡被破坏的场合」
  看的是离场（`EVENT_LEAVE_FIELD`），被破坏并除外（奈落的落穴）也诱发，模型里那是除外，不收录 -/
  | destroyed (effect field : Bool)
  /-- 这张卡战斗破坏对方怪兽时（`toGrave` 为真时：战斗破坏对方怪兽送去墓地时，被破坏的是衍生物、灵摆怪兽的话不诱发）。
  这张卡还在场上才诱发，两只怪兽互相破坏的话不诱发（`State.destroying`）。死魔袋獾、长毛兽化石；
  按被破坏的怪兽的数值给与伤害、回复基本分的（`TrigEffect.foe`）元素英雄 火焰翼侠、守护天使 贞德、
  强劲战士（不要求送去墓地）。炎狱龙人的脚本是怪兽被战斗破坏的场合（`EVENT_BATTLE_DESTROYED`）看破坏它的卡是不是
  这张卡（`GetReasonCard`），这张卡要在场上，和这里一样 -/
  | destroysByBattle (toGrave : Bool)
  /-- 这张卡给与对方战斗伤害时（`direct` 为真时：直接攻击给与对方战斗伤害时）。攻击力（守备力）高的一方给与伤害：
  攻击的怪兽（攻击表示的对方怪兽、贯通伤害、直接攻击），或者攻击力、守备力比攻击的怪兽高的被攻击的怪兽
  （和 ygopro 的 `reason_card` 一样）。基本分真的减少了才诱发（栗子球让伤害变成 0 的话不诱发；`State.hurtBy`）。
  假面魔道士、天空骑士 珀耳修斯、电气眼镜王蛇（直接攻击） -/
  | battleDamage (direct : Bool)
  /-- 这张卡和怪兽战斗给与对方战斗伤害时（直接攻击不诱发；ygopro 的 `Duel.GetAttackTarget()~=nil`）。吸血树熊 -/
  | clashDamage
  /-- 这张卡特殊召唤成功时（`normal` 为真时：通常召唤成功时也诱发；`flip` 为真时：反转召唤成功时也诱发）。
  规则上的特殊召唤（同调、超量、连接、灵摆召唤，召唤规则的特殊召唤）召唤成功时、效果的特殊召唤
  （死者苏生、融合、仪式召唤，怪兽效果的特殊召唤）结算时诱发。圣鸟 仙鹤（特殊召唤）、绿色零件（通常召唤或特殊召唤）、
  守墓的咒术师（召唤：通常召唤、反转召唤、特殊召唤） -/
  | spSummoned (normal flip : Bool)
  /-- 「这张卡融合（仪式、同调、超量、连接）召唤成功时」：只看召唤方法 `how`（`SpHow`；ygopro 的 `IsSummonType`）。
  从墓地特殊召唤、不当作融合召唤的特殊召唤（电子革命）都不诱发。魔轰神 雷吉恩（同调召唤） -/
  | summonedBy (how : SpHow)
  /-- 「这张卡从墓地（手卡）特殊召唤成功时」：只看从哪里特殊召唤的（`Monster.sp`、`TrigWhen.astray`），用什么方法都可以。
  灵魂剪刀、背护卫（墓地）、抒情歌鸲-绿松石莺（手卡） -/
  | born (o : Birth)
  /-- 这张卡从手卡被丢弃去墓地时（`byEffect` 为真时：只有被效果丢弃的时候，作为代价丢弃不算；`byOpp` 为真时：
  只有被对方的效果丢弃的时候）。在墓地里发动，由持有者发动（`Card.discardFires`）。
  魔轰神兽 凯希（被丢弃）、暗黑界的刺客 卡其、暗黑界的策士 格林（被效果丢弃）、电蛇（被对方的效果丢弃） -/
  | discarded (byEffect byOpp : Bool)
  /-- 这张卡进行战斗，到了时点 `t`（`BattleTime`）。`atk`：`some true` 只有这张卡攻击的时候，`some false` 只有这张卡
  被攻击的时候，`none` 都可以。直接攻击也诱发（要有战斗的怪兽的话写在发动条件里：`TrigCond.foe`）。
  一刀两断侍、忍者头领 佐助（攻击，伤害步骤开始时）、正义盟军 核灭虫（伤害步骤开始时）、异次元的战士（伤害计算后）、
  龙骨鬼（伤害步骤结束时） -/
  | clash (t : BattleTime) (atk : Option Bool)
  /-- 这张卡作为素材（为上级召唤解放）送去墓地，而且用它召唤的怪兽满足 `f` 的时候（`MatFor`；ygopro 的 `EVENT_BE_MATERIAL`）。
  不是送去墓地的时候诱发，是**召唤成功的时候**：和那只怪兽「召唤成功时」的效果同时诱发，所以不会因为召唤错过时点，
  召唤被无效的话不诱发。在墓地里发动，由持有者发动（`Monster.matFires`）。
  暗海救生艇（同调素材）、阳光妖精（光属性的同调怪兽）、骷髅骑士（恶魔族怪兽的上级召唤） -/
  | material (how : MatFor) (f : CardFilter)
  /-- 场上的这张卡被解放时：为上级召唤、仪式召唤解放，作为代价解放都算；作为同调、连接、融合素材送去墓地不是解放
  （`Gone.released`、`Gone.material`；ygopro 的 `EVENT_RELEASE`，脚本看 `IsPreviousLocation(LOCATION_ONFIELD)`）。
  进化虫·圣诱蛇、念力王牌机师 -/
  | tributed
  /-- 把满足 `f` 的怪兽（至少 1 只）解放，这张卡上级召唤成功时（盖放不诱发；看解放的卡，里侧表示的也算：ygopro 的
  `EFFECT_MATERIAL_CHECK`）。虎龙（龙族）、次世代军队（「次世代」）、战甲机人 铠电合（「机人」） -/
  | raised (f : CardFilter)
  deriving Repr, DecidableEq

/-! ### 接着处理的效果（「然后……」「那之后……」「并且……」） -/

/-- 前面的效果做到了什么，才接着处理后面的（`Follow.did`、`Did.ok`） -/
inductive Did where
  /-- 总是接着处理（前面的效果没有做到也处理）：「直到回合结束时自己不能……」 -/
  | always
  /-- 对象（怪兽）还表侧表示在自己场上，攻击力在 `n` 以上（处理前半句之前看：攻击力正好下降了 `n`）。星彩之龙辉巧 -/
  | drained (n : Nat)
  /-- 对象离开场上了（被破坏、被除外）。最古式念导、因果切断 -/
  | gone
  /-- 特殊召唤成功了。隆隆隆巨人、斩机方程式 -/
  | landed
  /-- 自己的卡组变少了（抽了卡、把卡加入手卡了）。太阳交换、电池人-角型、暗黑回廊 -/
  | drew
  /-- 前半句从卡组选了 1 张满足 `f` 的卡（送去墓地）。龙之灵庙（龙族的通常怪兽）、虚空之龙轮 -/
  | picked (f : CardFilter := { sort := .any })
  /-- 作为对象的怪兽的表示形式改变了。武神器-生 -/
  | turned
  /-- 有卡回到卡组（额外卡组）了（ygopro：`g:FilterCount(Card.IsLocation,nil,LOCATION_DECK+LOCATION_EXTRA)` 大于 0）。
  贪欲之壶、薰风的旋风 -/
  | returned
  /-- 对象送去墓地了（衍生物、灵摆怪兽不去墓地；ygopro 的 `tc:IsLocation(LOCATION_GRAVE)`）。给恶魔的贡物 -/
  | buried
  /-- 发动被无效的那张卡破坏了（除外、回到手卡或者卡组了；`State.crushed`）。神星因子、吸血鬼的支配 -/
  | crushed
  /-- 取除了超量素材：场上的超量素材变少了。超量礼物、电击栗子 -/
  | stripped
  /-- 那次攻击无效了（战斗没有了；ygopro 的 `Duel.NegateAttack` 的返回值）。小子防御、纹理转换蛙 -/
  | halted
  /-- 场上的卡变少了：破坏了 1 张以上（ygopro 的 `Duel.Destroy(g,REASON_EFFECT)~=0`）。朱罗纪陨石兽、连接爆发 -/
  | fewer
  /-- 场上有守备表示的怪兽（处理前半句之前看：那些怪兽变成攻击表示）。混沌无限 -/
  | shifted
  /-- 对象还表侧表示在场上（`More.aim`；ygopro 的 `tc:IsRelateToEffect(e) and tc:IsFaceup()`）。机械复制术 -/
  | still
  /-- 对象回到手卡了（衍生物、额外卡组的怪兽不回到手卡；ygopro 的 `tc:IsLocation(LOCATION_HAND)`）。家畜虐杀 -/
  | handed
  /-- 对方的魔法·陷阱卡变少了（ygopro 的 `Duel.Destroy(g,REASON_EFFECT)~=0`）。假面英雄 酸水 -/
  | swept
  /-- 除外的卡变多了（ygopro 的 `Duel.Remove(tg,POS_FACEUP,REASON_EFFECT)>0`）。暗黑界的傀儡 -/
  | banished
  /-- 自己的手卡变多了（从墓地加入手卡；ygopro 的 `tc:IsLocation(LOCATION_HAND)`）。岩带的美技-磷钇矿吉他手 -/
  | gained
  /-- 自己的手卡里满足 `f` 的卡变多了（等级看卡上写的）。蔷薇占术师（原本等级是 7 星以上的植物族怪兽加入手卡的场合） -/
  | added (f : CardFilter)
  /-- 有一方的基本分变了（给与了伤害、回复了；ygopro 的 `Duel.Damage(...)>0`、`Duel.Recover(...)>0`）。调皮宝贝·火灯娃 -/
  | tallied
  /-- 自己的卡组少了，而且发动的怪兽是反转召唤的（发动时记下，`Cue.flipped`）。伤炎星-狼武松（「用反转召唤反转的场合」；
  前半句从卡组把卡盖放，ygopro 的 `Duel.SSet(tp,g)~=0`） -/
  | flipped
  /-- 场上的攻击表示怪兽变少了（变成守备表示；ygopro 的 `Duel.ChangePosition(...)~=0`）。波动障壁 -/
  | sunk
  /-- 场上的里侧表示怪兽变多了（变成里侧守备表示；ygopro 的 `Duel.ChangePosition(...)` 至少 1）。魔炮战机 达磨羯磨 -/
  | veiled
  /-- 特殊召唤成功了（和 `landed` 一样），而且现在是对方的战斗阶段。廷达魔三角之天使 -/
  | raided
  deriving Repr, DecidableEq

/-- 前半句做到了的话，对象已经不在场上（`Follow.mate`：发动时看空位、看有没有可以选的怪兽的时候，当作它已经离开） -/
def Did.leaves : Did → Bool
  | .gone | .buried | .handed => true
  | _ => false

/-- 后一半的对象（`Marks`）怎么交给后面的效果（`FollowOn.second`、`Marks.pass`） -/
inductive Pass where
  /-- 场上的几张卡（`Ref.cards`），或者墓地的几张卡（`Ref.graves`） -/
  | group
  /-- 场上的 1 只怪兽（`Ref.monster`），或者墓地的 1 张卡（`Ref.grave`） -/
  | one
  /-- 场上的 1 只怪兽和它要放的位置（`Ref.take`） -/
  | take
  deriving Repr, DecidableEq

/-- 后面的效果对哪只怪兽处理（`Next.fx`、`FollowOn.ref`） -/
inductive FollowOn where
  | none
  /-- 发动的怪兽自己（「这张卡变成守备表示」）。隆隆隆巨人、电池人-角型 -/
  | me
  /-- 特殊召唤的那只怪兽。斩机方程式 -/
  | landed
  /-- 前半句的对象。武神器-生 -/
  | same
  /-- 发动（效果）被无效的那只怪兽（连锁上的前一环，`Link.mon`）。健忘 -/
  | prior
  /-- 攻击的怪兽（「把卡组最上面 1 张送去墓地，那次攻击无效」）。自然蝴蝶 -/
  | attacker
  /-- 前半句的对象和特殊召唤的那只怪兽：后面那只按对象变（`SetStat.copy`）。提斯蒂娜之还仔 -/
  | pair
  /-- 后一半的对象（`Duo.snd`），按 `k` 交给后面的效果；`side` 是 `some` 的话只有还在那一方场上的。猛突进、炎王炎环 -/
  | second (k : Pass := .group) (side : Option Side := none)
  deriving Repr, DecidableEq

/-- 特殊召唤的怪兽的等级和基准的怪兽的等级（`n`）的关系（`Tie.lv`） -/
inductive LvTie where
  /-- 高 `k` 星（0：相同） -/
  | up (k : Nat)
  /-- 低 `k` 星 -/
  | down (k : Nat)
  /-- `n - k` 星以下 -/
  | most (k : Nat)
  /-- `n + k` 星以上 -/
  | least (k : Nat)
  deriving Repr, DecidableEq

/-- 最低几星（`n` 是基准的怪兽的等级；没有合适的等级的话是 99） -/
def LvTie.lo : LvTie → Nat → Nat
  | .up k, n | .least k, n => n + k
  | .down k, n => if k < n then n - k else 99
  | .most _, _ => 1

/-- 最高几星（12：没有上限，`levelMax`） -/
def LvTie.hi : LvTie → Nat → Nat
  | .up k, n => n + k
  | .down k, n | .most k, n => n - k
  | .least _, _ => 12

/-- **以某只怪兽为基准**：特殊召唤的怪兽和一只怪兽（作为代价离场的，`Card.tie`；作为对象的，`Kin.tie`）的关系
（`Tie.fit`）。孵化（解放的怪兽的等级 +1）、升级转变（种族、属性相同，高 1 星）、假面变化（属性相同） -/
structure Tie where
  /-- 等级；没有等级的怪兽（超量怪兽、连接怪兽）作为基准的话没有合适的怪兽 -/
  lv : Option LvTie := none
  /-- 看基准的怪兽原本的（卡上写的）等级、卡名，不是在场上的。升级转变、下拍、形态变化 -/
  orig : Bool := false
  /-- 种族：`some true` 相同，`some false` 不同 -/
  race : Option Bool := none
  /-- 属性：`some true` 相同，`some false` 不同 -/
  attr : Option Bool := none
  /-- 卡名：`some true` 相同，`some false` 不同 -/
  name : Option Bool := none
  /-- 攻击力和它现在的攻击力相同。六武众的荒行 -/
  atk : Bool := false
  /-- 卡名是它的卡名后面加上这个。爆裂模式（「/爆裂体」） -/
  suffix : Option String := none
  /-- 攻击力和守备力的合计相同（卡上写的；连接怪兽没有守备力，不行）。魂之造型家 -/
  total : Bool := false
  deriving Repr, DecidableEq

/-- 作为代价付出的卡，看它的什么来算效果的数值（`Meter.of`） -/
inductive Gauge where
  /-- 张数 -/
  | count
  /-- 现在的攻击力（ygopro 的 `GetAttack`；手卡、墓地的怪兽是卡上写的） -/
  | atk
  /-- 原本的攻击力（`GetBaseAttack`） -/
  | base
  /-- 卡上写的攻击力（`GetTextAttack`） -/
  | text
  /-- 等级（场上的怪兽看现在的） -/
  | level
  /-- 连接标记的数量 -/
  | link
  deriving Repr, DecidableEq

/-- **按代价算出来的效果**（「把那只怪兽的攻击力数值……」「每除外 1 张……」「和那只怪兽相同等级……」）：卡片上写的效果是样子，
发动的时候按作为代价付出的卡把数值（`Effect.fill`）或者条件（`tie`，`Effect.fit`）填进去（`Meter.apply`）。
数值是付出的卡的 `of` 加起来，除以 `per`（舍去小数），乘 `times`，加 `plus`：
宝石骑士·红玉（攻击力）、食魂者 巴祖（每除外 1 张 300：`times`）、电磁轨道炮（攻击力每 1000 一张：`per`）、
魔救之救碎（解放的数量 +1：`plus`） -/
structure Meter where
  of : Gauge := .count
  times : Nat := 1
  per : Nat := 1
  plus : Nat := 0
  /-- 不是填数值，是让效果的卡和付出的第一张卡有这样的关系。异虫女王（等级在它以下）、电子人博士（等级、属性相同） -/
  tie : Option Tie := none
  deriving Repr, DecidableEq

/-- 后半句要再选的卡和前半句的卡有什么关系（`Kin.fit`） -/
inductive Kin where
  | free
  /-- 和前半句的对象（被破坏的怪兽）同名。世代交替 -/
  | same
  /-- 和前半句从卡组选的卡不同名。虚空之龙轮 -/
  | other
  /-- 和前半句特殊召唤的怪兽属性不同。木天蓼仙狸 -/
  | otherAttr
  /-- 以前半句的对象（这一环处理之前的样子）为基准。假面变化、机械复制术、新世坏 -/
  | tie (k : Tie)
  deriving Repr, DecidableEq

/-- 「给与对方那只怪兽的攻击力数值的伤害」（`Next.burnAtk`）看哪个攻击力 -/
inductive BurnBy where
  /-- 原本的攻击力（卡上写的） -/
  | printed
  /-- 原本攻击力的一半。古代的机械爆弹 -/
  | half
  /-- 在场上的攻击力：表侧表示的话是被破坏之前的，里侧表示的话是 0。混沌No.105 燃烧拳击手 彗星之指套拳王、
  混沌No.39 希望皇 霍普雷V -/
  | field
  deriving Repr, DecidableEq

/-- 后面处理什么（`State.goNext`） -/
inductive Next where
  /-- 效果 `e`（不用再选卡）。`foe` 为真时由对方来做：灵魂捕获者（对方回复 1000）。会让局面变大的（炎王炎环：把第二个对象从墓地
  特殊召唤）发动时多用掉 `Player.effectsLeft`（`Follow.units`） -/
  | fx (e : Effect) (on : FollowOn := .none) (foe : Bool := false)
  /-- 给与那张卡（对象）的控制者 `n` 伤害。粉碎践踏（500） -/
  | burn (n : Nat)
  /-- 破坏的是怪兽的话，给与对方那只怪兽的原本攻击力数值的伤害（卡上写的）。混沌No.15 机关傀儡-连环杀手。
  `both` 为真的话是双方都受到那个数值一半的伤害。炎灵神 派罗雷克斯。`w`：看哪个攻击力（`BurnBy`） -/
  | burnAtk (both : Bool := false) (w : BurnBy := .printed)
  /-- 发动被无效、破坏的那张卡是怪兽卡的话，自己回复它的原本攻击力数值（卡上写的）。吸血鬼的支配 -/
  | healAtk
  /-- 效果被无效、破坏的那只怪兽的攻击力和守备力里高的那个数值（卡上写的）的伤害，给与对方。我我我突击 -/
  | burnTop
  /-- 特殊召唤的那只怪兽的攻击力上升它的原本攻击力数值。力量结合 -/
  | boost
  /-- 和对象同名的卡从对方墓地全部除外。因果切断 -/
  | twins
  /-- 给与对方对象的攻击力和原本攻击力的差的伤害，给与了伤害的话发动的这只怪兽的攻击力上升那个数值
  （`State.gapOf`、`State.gapBurn`）。No.33 先史遗产-超兵器 气能 -/
  | gapBurn
  /-- 自己场上每有 1 张满足 `k` 的卡（`Player.ctlCount`）抽 1 张。魔装机关车 迪科伊奇（魔货物车辆 博科伊奇） -/
  | drawPer (k : Control)
  /-- **接着再选一次卡**（`State.sequel`）：前半句处理完之后，发动的一方选卡处理效果 `e`：从手卡丢弃、从卡组送去墓地、
  加入手卡、特殊召唤，从墓地加入手卡、特殊召唤（仪式的准备、龙之转生）。`may` 为真是「可以」：选了不做的话什么都不发生。
  `kin` 是选的卡和前半句的卡的关系。没有可以选的卡的话不处理。暗黑界之雷、龙之灵庙、世代交替 -/
  | pick (e : Effect) (may : Bool := false) (kin : Kin := .free)
  deriving Repr, DecidableEq

/-- **接着处理的效果**：一张卡的效果处理了前半句之后，再处理后半句（`State.followed`）。发动只看前半句
（对象、能不能发动），后半句在前半句做到了（`did`）的时候才处理。
`wait` 为真是「然后」「那之后」：两件事不是同时，前半句诱发的「……时，可以……」的效果错过时点
（ygopro 的 `Duel.BreakEffect`）；「并且」「那样做的话」是同时，不错过。后半句什么都没有做的话也不错过 -/
structure Follow where
  did : Did := .always
  wait : Bool := false
  next : Next
  /-- 发动时自己的卡组要有这么多张。太阳交换（抽 2 张，再把 2 张送去墓地：4 张） -/
  deck : Nat := 0
  /-- 场上满足这些条件（`Control.holds`）的话才处理后半句（处理后半句的时候看）。同调贪欲（场上有 3 只以上同调怪兽） -/
  ifs : List Control := []
  /-- 墓地满足这些条件（`GraveCond.holds`）的话才处理后半句（处理后半句的时候看，发动的这张卡还不在墓地：`State.graveNow`）。
  「闪刀」魔法卡（自己墓地有 3 张以上的魔法卡） -/
  piles : List GraveCond := []
  /-- 发动时自己的手卡（不算发动的卡）要有满足它的卡。暗黑界之雷（1 张）、暗黑界的援军（恶魔族怪兽） -/
  hand : Option CardFilter := none
  /-- 发动时自己的卡组要有和对象同名的卡。世代交替 -/
  twin : Bool := false
  /-- 发动时自己的卡组要有满足它的卡。薰风的旋风（守备力 1000 以下的「薰风」怪兽） -/
  seek : Option CardFilter := none
  /-- 后半句从手卡、卡组特殊召唤怪兽：发动时自己的主要怪兽区就要有空位。给恶魔的贡物、薰风的旋风 -/
  room : Bool := false
  /-- 发动时就要有按对象能选的怪兽（`Kin.tie`；`State.mateOk`）：假面变化、机械复制术、新世坏。家畜虐杀、发条回拧不看。
  和对象没有关系的话（`Kin.free`）：对象离开场上之后要有空位、要有能选的卡。弹丸曳光龙、水晶机巧-绿晶龟 -/
  mate : Bool := false
  /-- 「这个效果的发动后，直到回合结束时自己不能……」和另外的后半句写在一起：效果处理的时候记下来，不管前半句、后半句做到了
  没有（`State.vowed`；没有别的后半句的话写成 `Effect.swear`）。水晶机巧-绿晶龟、捕食活动、弹丸曳光龙 -/
  vow : Oath := {}
  deriving Repr, DecidableEq

/-- 后半句是不是要再选一次卡（`Next.pick`） -/
def Follow.picks (f : Follow) : Bool :=
  match f.next with
  | .pick .. => true
  | _ => false

/-- 后半句让这一环的预算多多少（`Link.weight`）：接着处理的效果（`Next.fx`）是它结算时预算最多增加的（`Effect.growth`），
要再选一次卡的（`Next.pick`）是停下来选卡的那一环的（`1 + Effect.growth`，`State.sequel`），别的 0 -/
def Follow.tail (f : Follow) : Nat :=
  match f.next with
  | .fx e .. => e.growth
  | .pick e .. => 1 + e.growth
  | _ => 0

/-- 其中停下来选卡的那一环（`State.sequel`）的预算 -/
def Follow.held (f : Follow) : Nat :=
  match f.next with
  | .pick e .. => 1 + e.growth
  | _ => 0

/-- 后半句多用掉几次「会让局面变大的效果」的次数（`Player.effectsLeft`，和 `Effect.units` 一样算）：要再选一次卡的
至少 1 次；从墓地特殊召唤、加入手卡的（朱罗纪陨石兽、仪式的准备）也是 1、2 次 -/
def Follow.units (f : Follow) : Nat := (f.tail + 85) / 86

/-- 没有后半句的话 0（`Follow.tail`） -/
def Follow.tailOf (f : Option Follow) : Nat := (f.map Follow.tail).getD 0

/-- 没有后半句的话 0（`Follow.held`） -/
def Follow.heldOf (f : Option Follow) : Nat := (f.map Follow.held).getD 0

/-- 没有后半句的话 0（`Follow.units`） -/
def Follow.unitsOf (f : Option Follow) : Nat := (f.map Follow.units).getD 0

/-- 怪兽的诱发效果、起动效果能做的事：`Effect` 的一部分。含义见 `TrigEffect.toEffect`。
结算时会让局面「变大」的（`TrigEffect.safe` 不成立：从墓地特殊召唤、加入手卡，回到手卡……）发动时要用掉
`Player.effectsLeft` -/
inductive TrigEffect where
  | draw (n : Nat)
  | gainLP (n : Nat)
  | damage (toOpp toMe : Nat)
  /-- 以场上满足 `f` 的 1 只怪兽为对象，破坏（`banish` 为真时除外；`Effect.destroyMonster`）。东方龙（除外） -/
  | destroyMonster (f : MonsterFilter) (banish : Bool := false)
  /-- 以场上 1 张魔法陷阱卡为对象，破坏 -/
  | destroySpellTrap
  /-- 以场上最多 `fs.length` 张卡为对象，破坏（`up` 为假时正好这么多张；`Effect.destroyCards`）。
  XX-剑士 迅雷（最多 3 张魔法·陷阱卡） -/
  | destroyCards (fs : List FieldFilter) (up : Bool)
  /-- 这张卡自己的攻击力变化（`Effect.grow`）。炎龙、废品战士、No.17 海恶龙 -/
  | grow (g : Grow)
  /-- 场上满足条件的怪兽全部攻击力变化（`Effect.raise`）。大薰风飞隼、深海大鳗、No.20 蚁岩土 辉蚁 -/
  | raise (r : Raise)
  /-- 攻击力·守备力变成某个数值（`Effect.setStat`）。暗叛逆超量龙、英豪冠军 断钢剑王、元素英雄 大龙卷侠 -/
  | setStat (z : SetStat)
  /-- 以场上 1 只表侧表示怪兽为对象，攻击力变化（`Effect.pump`）。暗黑胶体人、天狼王 苍狼星、哈·迪斯的使魔 -/
  | pump (p : Pump)
  | summonCard (src : SummonFrom) (f : CardFilter) (pos : Option Position)
  /-- 从卡组（`g` 为真时：卡组或墓地）把 1 张满足 `f` 的卡加入手卡（`Effect.search`） -/
  | search (f : CardFilter) (lock : Bool) (g : Bool := false)
  /-- 以场上满足 `f` 的 1 张卡为对象，破坏（`banish` 为真时除外；`Effect.destroyCard`）。墓场蠕动者、魔装战士 水龟、
  邪帝 盖乌斯 -/
  | destroyCard (f : FieldFilter) (banish : Bool := false) (burn : Option (CardFilter × Nat) := none)
  /-- 以对方墓地 1 张满足 `f` 的卡为对象，除外（`Effect.banishGrave`）。卡片除外士 -/
  | banishGrave (f : CardFilter)
  /-- 场上符合条件的卡全部破坏（`Effect.sweep`）。光子翼龙（对方场上盖放的卡）、电子化女主角（场上表侧表示的魔法卡） -/
  | sweep (w : Sweep)
  /-- 盖放的魔法·陷阱卡全部回到手卡（`Effect.bounceSets`）。宝石骑士·紫晶（双方的） -/
  | bounceSets (mine opp : Bool)
  /-- 以墓地的复数的卡为对象，除外、加入手卡或者回到卡组（`Effect.graves`）。夜尽巫师（对方墓地最多 5 张除外） -/
  | graves (g : Graves)
  /-- 以对方场上满足 `f` 的 1 只怪兽为对象，得到控制权（`Effect.control`）。恶魔驯服者、龙骑手、地灵使 奥丝、
  No.11 巨眼、爬虫妖蛇 -/
  | control (f : MonsterFilter) (h : Take := {})
  /-- 得到对方场上满足 `f` 的全部怪兽的控制权（`Effect.controlAll`）。凭依的血魂 -/
  | controlAll (f : MonsterFilter)
  /-- 这张卡的控制权交给对方（`Effect.giveSelf`）。异次元的案内人 -/
  | giveSelf
  /-- 以双方场上各 1 只怪兽为对象，交换控制权（`Effect.swap`）。薰风的疾风 莉兹、念力跳跃者 -/
  | swap (f g : MonsterFilter) (up stuck : Bool := false)
  /-- 以对方场上 1 只怪兽为对象，和这张卡交换控制权（`Effect.swapSelf`）。王座侵略者 -/
  | swapSelf
  /-- 对方选自己场上的 1 只怪兽，和这张卡交换控制权（`Effect.cede`，不取对象，结算时选）。替身石人 -/
  | cede
  /-- 这张卡这回合可以直接攻击（`Effect.direct`）。机动城的齿轮巨人 -/
  | direct
  /-- 怪兽全部改变表示形式（`Effect.positions`）。重力球（反转）、星圣·毕星团 -/
  | positions (mine opp : Bool) (p : PosMap)
  /-- 以 1 只怪兽为对象改变表示形式（`Effect.repos`）。巴尔萨斯异虫、侍刀男爵 -/
  | repos (mine opp : Bool) (p : PosMap)
  /-- 双方丢弃全部手卡，然后各自抽卡（`Effect.handReset`）。变形壶（反转，各自抽 5 张） -/
  | handReset (n : Option Nat)
  /-- 按张数给与伤害或者回复基本分（`Effect.tally`）。死亡树熊（反转，对方的手卡每张 400）、
  新空间侠·天空蜂鸟（起动效果，对方的手卡每张回复 500） -/
  | tally (n : Nat) (t : Tally) (gain : Bool := false)
  /-- 自己抽 `mine` 张，对方抽 `opp` 张（`Effect.draws`）。恶魔烹调师（对方抽 2 张） -/
  | draws (mine opp : Nat)
  /-- 自己抽卡直到手卡变成 `n` 张（`Effect.drawTo`）。八俣大蛇（5 张） -/
  | drawTo (n : Nat) (need : Bool)
  /-- 以自己墓地（除外状态：`pile`）1 张满足 `f` 的卡为对象，加入手卡（`Effect.recover`）。极星灵 暗精灵（怪兽）、
  圣魔术师（魔法卡）、暗之假面（陷阱卡） -/
  | recover (f : CardFilter) (pile : Pile := .grave)
  /-- 以自己墓地 1 只满足 `f` 的怪兽为对象，特殊召唤（`Effect.reborn`；`dfn` 为真时表侧守备表示，
  `neg` 为真时效果无效；`own` 为假时双方的墓地都可以，`pile` 是对象在哪里）。食恶餐刀鬼、天轮之葬送士、遗式兽（守备表示）、废品同调士（守备表示，效果无效）。
  `wake` 为真时二重怪兽变成再度召唤的状态：炎妖蝶 维尔普斯、黑兽龙；`out` 为真时从场上离开的场合除外：刚炎之剑士 -/
  | reborn (f : CardFilter) (dfn : Bool) (neg : Bool := false) (lim : AtkLimit := .free) (own : Bool := true)
      (pile : Pile := .grave) (wake : Bool := false) (down : Bool := false) (out : Bool := false)
  /-- 以场上满足 `f` 的 1 张卡为对象，回到持有者的手卡（`Effect.bounce`）。守墓的番兵、爆风蜥蜴、哈尼哈尼；
  风帝 莱扎（卡组最上面） -/
  | bounce (f : FieldFilter) (to : Home := .hand)
  /-- 以场上最多 `fs.length` 张卡为对象，回到持有者的手卡（`up` 为假时正好这么多张；`Effect.bounceCards`），`to` 是
  `.deck` 时洗回卡组。企鹅士兵；入魔浑沌 阿撒托斯（1 只特殊召唤的怪兽，回到卡组） -/
  | bounceCards (fs : List FieldFilter) (up : Bool) (to : Home := .hand)
  /-- 表侧表示的怪兽变成里侧守备表示（`Effect.toFaceDown`）。沙貘（以 1 只为对象）、法尔科异虫（全部） -/
  | toFaceDown (h : Hide := {})
  /-- 特殊召唤 `n` 只衍生物（`Effect.tokens`；`opp` 为真时在对方场上）。极星兽 坦格里斯尼尔 -/
  | tokens (t : TokenSpec) (n : Nat) (opp : Bool := false)
  /-- 从自己的额外卡组把 1 只满足 `f` 的怪兽特殊召唤（`Effect.fromExtra`） -/
  | fromExtra (f : CardFilter) (m : Call)
  /-- 融合召唤（`Effect.fusion`）：素材见 `Melt`。古代的机械猎犬、幻奏的歌姬 索普拉诺 -/
  | fusion (f : CardFilter) (m : Melt)
  /-- 仪式召唤（`Effect.ritual`）：素材、仪式怪兽在哪里见 `Rite`。巨石遗物·海基思、巨石遗物·奥菲尔 -/
  | ritual (f : CardFilter) (exact : Bool) (m : Rite)
  /-- 破坏自己场上（`mine`）和 / 或对方场上（`opp`）满足 `f` 的全部怪兽（`Effect.destroyMonsters`）。
  狂怒大地（被战斗破坏送去墓地时，双方场上里侧表示的怪兽和地属性以外的怪兽）、电磁蚊（反转，双方场上表侧表示的机械族怪兽）、
  死之四星瓢虫（反转，对方场上表侧表示的 4 星怪兽） -/
  | destroyMonsters (mine opp : Bool) (f : MonsterFilter)
  /-- 破坏和这张卡战斗的对方怪兽（结算时它还在、表示形式在 `pos` 里、满足 `f` 的话；`Effect.destroyFoe`）。
  一刀两断侍、刷拉拉骑士（守备表示）、吸血鬼杀手、月风魔 -/
  | destroyFoe (pos : List Position) (f : MonsterFilter)
  /-- 除外和这张卡战斗的对方怪兽（`self` 为真时：这张卡也除外；`Effect.banishFoe`）。异次元的战士、异次元的女战士 -/
  | banishFoe (self : Bool)
  /-- 对和这张卡战斗的对方怪兽做 `k`（`Effect.foeDo`）。袋鼠冠军、入魔鬼火 -/
  | foeDo (k : FoeDo)
  /-- 从自己卡组把满足 `f` 的 1 张卡送去墓地（`Effect.dump`）。终末之骑士、沙尘之骑士 -/
  | dump (f : CardFilter)
  /-- 对方从自己的卡组选满足 `f` 的 1 张卡送去墓地（`Effect.foeDump`）。黑蝎盗掘团 -/
  | foeDump (f : CardFilter)
  /-- 对方选自己的 1 张手卡丢弃（`Effect.foeDiscard`）。电气金鱼 -/
  | foeDiscard
  /-- 对方选自己场上的 1 只怪兽送去墓地（`Effect.foeKeep` 的 `drop`）。电子化天使-荼吉尼- -/
  | foeSend
  /-- 把这张卡变成里侧守备表示（`Effect.turnSet`）：「1 回合 1 次」的起动效果（`IgnAbility.once`，
  发动它的怪兽记在这一环上：`IgnEffect.selfRef`）。死亡骆驼、圣甲虫群、石像迎击炮 -/
  | turnSet (again : Bool := false)
  /-- 这张卡按 `p` 改变表示形式（`Effect.selfPos`）。暗黑剑龙、机巧忍者 九一九、娱乐伙伴 小艇水黾（`stop`） -/
  | selfPos (p : PosMap) (stop : Bool := false)
  /-- 那次攻击无效（`Effect.negateAttack`；`aim` 为真的话以攻击的怪兽为对象，`over` 为真的话战斗阶段也结束）。发条骑士；
  二重防御者（`aim`）、花札卫-桐-（`over`）、No.39 希望皇 霍普·源望（`reward`） -/
  | negateAttack (aim : Bool := false) (over : Bool := false) (reward : Reward := .none)
  /-- 战斗阶段结束（`Effect.noAttacks`）。消战者、帮一把骑士 -/
  | endBattle
  /-- 改变攻击对象（`Effect.redirect`）。死体守卫者、星光体障壁 -/
  | redirect (r : Redirect)
  /-- 把自己卡组最上面 `mine` 张、对方卡组最上面 `opp` 张卡送去墓地（`Effect.mill`；`need` 为假时卡组不够也能发动）。
  针虫（反转，对方 5 张）、吸血者（给与对方战斗伤害时，对方 1 张）、巡死神 收割者（双方各 5 张，`need`） -/
  | mill (mine opp : Nat) (need : Bool := false)
  /-- 从自己卡组（手卡）特殊召唤任意数量的同名卡（`Effect.swarm`）。鬣狗、英雄小子、首领龟、D少年组、巨型病毒 -/
  | swarm (w : Swarm)
  /-- 给与对方战斗破坏的怪兽的数值（`FoeStat`）的伤害（`gain` 为真时：自己回复这个数值的基本分）。只和
  「战斗破坏对方怪兽时」（`TrigWhen.destroysByBattle`）一起用：诱发时就按被破坏的怪兽算好，变成 `damage`、`gainLP`
  （`Pend.withFoe`；ygopro 的 `SetTargetParam`）。守护天使 贞德、王家骑士、元素英雄 火焰翼侠、炎狱龙人（等级 × 200）、
  强劲战士（一半）、KA-2 死亡钳（等级 × 500）。没有按被破坏的怪兽算好的（不会出现）什么也不做。
  元素英雄 火焰翼侠、闪光火焰翼侠、异色眼龙的脚本以被破坏的怪兽为对象，结算时按它重新算（它已经离开墓地的话
  什么也不做）；模型在诱发时算好（见 `Basic.lean` 开头的「简化」） -/
  | foe (st : FoeStat) (gain : Bool)
  /-- 这张卡这回合可以攻击 2 次（`Strikes.twice`）：起动效果，发动它的怪兽记在这一环上（`IgnEffect.selfRef`）。
  灰翼龙（丢弃 1 张手卡） -/
  | twice
  /-- 「只再 1 次可以继续攻击」（`Strikes.encore`）：只和「战斗破坏对方怪兽时」（`TrigWhen.destroysByBattle`）一起用，
  那时攻击的怪兽是这张卡、还只攻击过 1 次、本来不能攻击 2 次、有可以攻击的对象才诱发（`State.canEncore`）。
  核成双刀手、破灭之女神 露茵、混沌战士 -开辟的使者-、元素龙；冥界浊龙 龙叹（`foes`：只看怪兽） -/
  | encore (foes : Bool := false)
  /-- 回复给与的战斗伤害的数值的基本分。只和「给与对方战斗伤害时」（`TrigWhen.battleDamage`）一起用：诱发时就按那次的
  伤害算好，变成 `gainLP`（`Pend.withHurt`；ygopro 的 `ev`）。没有算好的（不会出现）什么也不做。
  不死之炎鸟、吸血树熊 -/
  | hurtGain
  /-- 给与对方自己受到的战斗伤害的数值的伤害：和 `hurtGain` 一样诱发时就算好，变成 `damage`。只和「自己受到战斗伤害时」
  （`FieldWhen.hurt`）一起用。No.54 反骨斗士 狮心 -/
  | hurtBurn
  /-- 只影响之后的回合的效果（「跳过对方下次的抽卡阶段」）：照样诱发、发动，不过在模型算的这一个回合里什么也不改变。
  八汰乌、伟大天狗、火之迦具土、磨破罗魏 -/
  | later
  /-- 以场上 1 只怪兽为对象，送去墓地（`Effect.sendMonster`）。暗黑终结龙、堕天使 迪赛尔 -/
  | sendMonster (h : Send)
  /-- 这回合不能发动……（`Effect.gag`）。真空鼬鼠、声波干扰虫（反转）、电气长颈鹿（直接攻击给与战斗伤害时） -/
  | gag (mine opp : Bool) (g : Gag)
  /-- 这回合自己不受伤害（`Effect.relief`）。羽翼栗子球（被破坏送去墓地）、甲化铠骨骼（同调召唤成功时） -/
  | relief (r : Relief)
  /-- 以盖放的魔法·陷阱卡为对象，它们不能发动（`Effect.jam`）。电力军曹（起动效果） -/
  | jam (fs : List FieldFilter) (hold : Bool := false)
  /-- 以场上 1 只满足 `f` 的怪兽为对象，给与对方它原本攻击力一半（`whole` 为真时：全部）的伤害；`heal` 为真时：
  自己回复它现在的攻击力那么多的基本分（`Effect.halfHurt`）。急袭猛禽-恶魔雕（起动效果）、红莲共鸣者（`heal`） -/
  | halfHurt (f : MonsterFilter) (whole : Bool := false) (heal : Bool := false)
  /-- 这回合的保护（`Effect.ward`）。背护卫（从墓地特殊召唤的场合） -/
  | ward (to : WardFor) (ws : List Ward)
  /-- 把卡变成超量素材、取除超量素材（`Effect.more`）。电子龙·无限、电击栗子、叠光猫头鹰（起动效果）、
  扫兴书呆魔术师（伤害计算后） -/
  | more (m : More)
  deriving Repr, DecidableEq

/-- 选了这种处理的话是什么效果（`Link.steer`） -/
def Way.trig (w : Way) : TrigEffect :=
  match w.to with
  | .add g => .search w.f false g
  | .send => .dump w.f
  | .top => .more (.load { f := w.f })
  | .call src pos => .summonCard src w.f pos

def TrigEffect.toEffect : TrigEffect → Effect
  | .draw n => .draw n
  | .gainLP n => .gainLP n
  | .damage a b => .damage a b
  | .destroyMonster f b => .destroyMonster f b
  | .destroySpellTrap => .removeSpellTrap false
  | .destroyCards fs up => .destroyCards fs up
  | .grow g => .grow g
  | .raise r => .raise r
  | .setStat z => .setStat z
  | .pump p => .pump p
  | .summonCard d f p => .summonCard d f p
  | .search f l g => .search f l g
  | .destroyCard f b q => .destroyCard f b 0 q
  | .banishGrave f => .banishGrave f
  | .graves g => .graves g
  | .sweep w => .sweep w
  | .bounceSets a b => .bounceSets a b
  | .control f h => .control f h
  | .controlAll f => .controlAll f
  | .giveSelf => .giveSelf
  | .swap f g u k => .swap f g u k
  | .swapSelf => .swapSelf
  | .cede => .cede none
  | .direct => .direct
  | .positions a b p => .positions a b p
  | .repos a b p => .repos a b p
  | .handReset n => .handReset n
  | .tally n t g => .tally n t g
  | .draws a b => .draws a b 0
  | .drawTo n b => .drawTo n b
  | .recover f p => .recover f p
  | .reborn f d n l o p w x b => .reborn o f d n p l w x b
  | .bounce f to => .bounce f to
  | .bounceCards fs up to => .bounceCards fs up to
  | .toFaceDown h => .toFaceDown h
  | .tokens t n o => .tokens t n o
  | .fromExtra f m => .fromExtra f m
  | .fusion f m => .fusion f m
  | .ritual f e m => .ritual f e m
  | .destroyMonsters a b f => .destroyMonsters a b f
  | .destroyFoe p f => .destroyFoe p f
  | .banishFoe b => .banishFoe b
  | .foeDo k => .foeDo k
  | .dump f => .dump f
  | .foeDump f => .foeDump f
  | .foeDiscard => .foeDiscard
  | .foeSend => .foeKeep 0 true
  | .turnSet a => .turnSet a
  | .selfPos p s => .selfPos p s
  | .negateAttack aim over reward => .negateAttack over reward aim
  | .endBattle => .noAttacks true
  | .redirect r => .redirect r
  | .mill a b n => .mill a b n
  | .swarm w => .swarm w
  | .foe _ _ => .damage 0 0
  | .twice => .strikes .twice
  | .encore f => .strikes (.encore f)
  | .hurtGain => .gainLP 0
  | .hurtBurn => .damage 0 0
  | .later => .nothing
  | .sendMonster h => .sendMonster h
  | .gag a b g => .gag a b g
  | .relief r => .relief r
  | .jam fs h => .jam fs h
  | .halfHurt f w h => .halfHurt f w h
  | .ward to ws => .ward to ws
  | .more m => .more m

/-- 结算时不会让局面「变大」的诱发效果（`Effect.safe`） -/
def TrigEffect.safe (e : TrigEffect) : Bool := e.toEffect.safe

/-- 发动一次用掉多少「会让局面变大的效果」的次数（`Effect.units`） -/
def TrigEffect.units (e : TrigEffect) : Nat := e.toEffect.units

/-- 选了这种处理的话是什么效果 -/
def Way.effect (w : Way) : Effect := w.trig.toEffect

/-- 诱发效果的发动条件（ygopro 脚本的 `SetCondition`）：发动的时候成立才能发动（`State.trigCond`）。
自己、对方场上怪兽的只数都包括里侧表示的（ygopro 的 `GetFieldGroupCount`）；「有……怪兽」只看表侧表示的 -/
inductive TrigCond where
  /-- 没有条件 -/
  | free
  /-- 自己场上没有别的怪兽（自己场上的怪兽只有这张卡 1 只）。机甲士兵 -/
  | alone
  /-- 对方场上有怪兽。自然南瓜 -/
  | oppHas
  /-- 自己场上有满足 `f` 的表侧表示怪兽（看卡上原本的数值，`Monster.toCard`）。国王骑士（「王后骑士」） -/
  | control (f : CardFilter)
  /-- 自己场上有 2 只以上满足 `f` 的表侧表示怪兽：这张卡自己也满足 `f`，「自己场上有「幻奏」怪兽存在」说的是另外一只
  （ygopro 的 `IsExistingMatchingCard(...,e:GetHandler())`）。幻奏的音女 唐唐 -/
  | mates (f : CardFilter)
  /-- 双方场上有表侧表示的同调怪兽。锁链共鸣者 -/
  | synchro
  /-- 和这张卡战斗的对方怪兽（`State.foe`）还在场上，表示形式在 `pos` 里、满足 `f`。一刀两断侍（里侧守备表示）、
  忍者头领 佐助（表侧守备表示）、燃烧拳击手 击后脑勺拳手（守备表示）、纳米破坏者（表侧表示的 3 星以下）、
  吸血鬼杀手（表侧表示的暗属性）、龙骨鬼（战士族、魔法师族） -/
  | foe (pos : List Position) (f : MonsterFilter)
  /-- 和这张卡战斗的对方怪兽是效果怪兽（ygopro 的 `IsType(TYPE_EFFECT)`；还没有再度召唤的二重怪兽不是）。入魔鬼火、电气红松鼠 -/
  | foeFx
  /-- 伤害计算后：和这张卡战斗的对方怪兽（`foe` 为假时：和对方怪兽战斗的这张卡）要被战斗破坏
  （`Monster.doomed`；ygopro 的 `STATUS_BATTLE_DESTROYED`）。圣导骑士 伊什扎克、D.D.暗杀者（这张卡） -/
  | felled (foe : Bool)
  /-- 伤害计算后：这张卡在伤害步骤开始时是里侧表示（`Attack.hidden`；ygopro 的 `GetBattlePosition`）。棉花糖 -/
  | hidden
  /-- 这张卡（在战斗的怪兽）还在场上。亚马逊贤者 -/
  | standing
  /-- 这张卡守备表示、还在场上，攻击的怪兽的攻击力比这张卡的守备力低。千根针、两千根针、三千根针 -/
  | outlasts
  /-- 和这张卡战斗的对方怪兽表侧表示，守备力在这张卡的攻击力以下（连接怪兽没有守备力，不算）。黑羽-空风之精 -/
  | overpowers
  /-- 两个条件都成立。剃刀蜥蜴（攻击对象是里侧守备表示，自己场上有别的爬虫类族怪兽） -/
  | and (a b : TrigCond)
  /-- 自己场上有别的（不是这张卡的）满足 `f` 的表侧表示怪兽。剃刀蜥蜴 -/
  | ally (f : CardFilter)
  /-- 对方的怪兽攻击、这张卡被战斗破坏（ygopro 的 `Duel.GetAttacker():IsControler(1-tp)`）：模型里只有回合玩家攻击，
  所以就是发动的一方（这张卡的持有者）不是回合玩家。魔装战士 火鸟、朱雀召唤士 -/
  | attacked
  /-- 不在战斗阶段（「战斗阶段以外」）。王座侵略者（被攻击翻开的话不发动） -/
  | noBattle
  /-- 不在伤害步骤（`State.inDamage`）：「伤害步骤以外」。阿不思的落胤 -/
  | noDamage
  /-- 场上（哪一方的都可以）有满足 `f` 的表侧表示怪兽，这张卡也算。元素龙（风属性） -/
  | field (f : MonsterFilter)
  /-- 这张卡向怪兽攻击了（ygopro 的 `Duel.GetAttacker()==c and Duel.GetAttackTarget()`；那只怪兽不在场上了也成立）。
  月光舞狮子姬 -/
  | hunted
  /-- 伤害计算后：和这张卡战斗的对方怪兽还在场上，没有要被战斗破坏（`felled` 反过来）。幻影壁、极星兽 加尔姆 -/
  | spared
  /-- 「战斗破坏……表示怪兽」：这张卡战斗破坏的怪兽在伤害步骤开始时的表示形式在 `pos` 里（ygopro 的
  `GetBattlePosition`）。只在诱发时看（`TrigCond.posed`）。有翼贤者 法尔科斯（攻击表示）、间谍蜘蛛（守备表示） -/
  | beat (pos : List Position)
  /-- 「守备表示的这张卡战斗过」：这张卡在这次战斗里是守备表示。只在诱发时看（`TrigCond.posed`）。传说的柔术家 -/
  | braced
  /-- 场上（哪一方的都可以）有表侧表示的卡名是 `n` 的魔法·陷阱卡（`State.environment`）。守墓的暗杀者（「王家长眠之谷」） -/
  | place (n : String)
  /-- 和这张卡战斗的对方怪兽表侧表示，攻击力比这张卡高。漆黑之朱姆沃尔特 -/
  | outgunned
  /-- 在战斗的这张卡没有超量素材。No.39 希望皇 霍普（被选择为攻击对象时） -/
  | bare
  /-- 在战斗的这张卡还在场上，现在是攻击表示。潜艇机人（伤害步骤结束时「变成守备表示」） -/
  | upright
  deriving Repr, DecidableEq

/-- 诱发条件里要看这次战斗的表示形式的（`TrigCond.beat`、`TrigCond.braced`）成立吗：`me` 是这张卡、`foe` 是战斗破坏的
怪兽在这次战斗里的表示形式（没有战斗破坏的话是 `none`）。别的条件不看这个（`State.trigCond`） -/
def TrigCond.posed (me : Position) (foe : Option Position) : TrigCond → Bool
  | .beat pos => foe.any pos.contains
  | .braced => me != .attack
  | .and a b => a.posed me foe && b.posed me foe
  | _ => true

/-- 作为代价一起选的几张卡之间的条件（`Cost.banishGY`、`Among.ok`） -/
inductive Among where
  | any
  /-- 每个条件各 1 张（张数和条件一样多，`CardFilter.cover`）。混沌叛徒（光属性怪兽和暗属性怪兽各 1 只） -/
  | each (fs : List CardFilter)
  /-- 都是同名卡（墓地里的卡名，`Card.lying`）。重整龙 -/
  | same
  deriving Repr, DecidableEq

/-- 作为代价选的卡怎么处理（`PickCost.how`） -/
inductive PickHow where
  /-- 送去墓地（不算丢弃）：去不了墓地的怪兽不可以（`Monster.payable`） -/
  | send
  /-- 丢弃（只用于手卡）：「被丢弃时」的效果诱发（`Cost.discarded`）。冰结界之龙 天枪龙（丢弃最多 2 张） -/
  | discard
  /-- 解放 -/
  | tribute
  /-- 表侧表示除外 -/
  | banish
  /-- 给对方观看（只用于手卡），卡留在原来的地方 -/
  | reveal
  /-- 回到手卡（只用于场上）：衍生物、额外卡组的怪兽、「从场上离开的场合除外」的怪兽不可以（`Monster.homely`）。不是送去
  墓地，「从场上离开的场合」的效果诱发（`State.payBack`）。盟军·次世代鸟人兵、霞之谷的祈祷师 -/
  | hand
  /-- 回到卡组（只用于场上；额外卡组的怪兽回到额外卡组）：衍生物、「从场上离开的场合除外」的怪兽不可以
  （ygopro 的 `card::is_capable_cost_to_deck`、`is_capable_cost_to_extra`）。别的和回到手卡一样。
  大地新宇侠（接触融合） -/
  | deck
  deriving Repr, DecidableEq

/-- 作为代价回到持有者的手卡或者卡组（`State.payBack`），不是送去墓地、除外、解放 -/
def PickHow.goes : PickHow → Bool
  | .hand | .deck => true
  | _ => false

/-- 回到哪里（`PickHow.goes` 的时候才看） -/
def PickHow.home : PickHow → Home
  | .deck => .deck
  | _ => .hand

/-- 代价：从自己的手卡、场上、卡组里选 `n` 张满足 `f` 的卡（`Cost.pick`；`more` 为真时 `n` 张以上都可以）。选的卡写在动作里，编号是「区域里的第几张 × 4 + 区域」
（`pickMonster`、`pickSpellTrap`、`pickHand`、`pickDeck`），从小到大。
七星宝刀（手卡、场上的 1 只 7 星怪兽除外）、九字切咒符（1 只 9 星怪兽送去墓地）、自奏圣乐的主音、
DD 拉弥亚（「DD」卡或「契约书」卡：场上的魔法·陷阱卡也可以）、真红眼看破（手卡·卡组）、投石攻击（卡组）、
书灵师·极客少年（手卡的 1 只仪式怪兽给对方观看） -/
structure PickCost where
  n : Nat := 1
  f : CardFilter
  hand : Bool := false
  field : Bool := false
  deck : Bool := false
  /-- 场上的里侧表示的卡也可以。暗之增产工厂 -/
  down : Bool := false
  how : PickHow := .send
  /-- 选 `n` 张以上。机甲大炮（手卡的机械族怪兽 1 只以上） -/
  more : Bool := false
  /-- `more` 的话最多这么多张。冰结界之龙 天枪龙（1 张或者 2 张） -/
  most : Option Nat := none
  /-- 自己的墓地也可以（`deck` 是假的时候用：墓地的第 `i` 张的编号和卡组的一样，`pickDeck i`），除外的代价。
  食魂者 巴祖（最多 3 只怪兽）、龙咬虫（手卡、场上、墓地） -/
  grave : Bool := false
  /-- 自己场上的怪兽要全部选上。真魔兽 加泽特（自己场上的怪兽全部解放） -/
  all : Bool := false
  /-- 起动效果的代价（`IgnCost.pick`）：不能选发动的怪兽自己（「这张卡以外的」）。霞之谷的祈祷师 -/
  others : Bool := false
  /-- 满足条件的卡要全部选上，至少 1 张（`more` 也是真的）。电子天龙头（自己场上·墓地的光属性机械族怪兽全部除外） -/
  whole : Bool := false
  deriving Repr, DecidableEq

/-- 起动效果的代价 -/
inductive IgnCost where
  | none
  /-- 解放自己场上 `n` 只满足 `f` 的怪兽（可以是这张卡自己，`MonsterFilter.others` 为真时不能；`n` 最多是 2）。
  加农炮兵（1 只）、亚马逊射手（2 只）、圣音女祭司（1 只表侧表示的暗属性怪兽）。
  `send` 为真时不是解放，是送去墓地（和 `Cost.tribute` 的 `send` 一样）：链·射击手（1 只「链」怪兽）、
  盟军·次世代冷冻兵（1 只表侧表示的水属性「次世代」怪兽）、超热血球儿（这张卡以外的 1 只表侧表示的炎属性怪兽） -/
  | tribute (n : Nat) (f : MonsterFilter) (send : Bool := false)
  /-- 解放这张卡，`send` 为真时把这张卡送去墓地，`ban` 为真时把这张卡除外（星际仙踪-稻草人）。流氓佣兵部队、正义的同伴 海马侠；黑龙之雏（送去墓地） -/
  | self (send : Bool := false) (ban : Bool := false)
  /-- 把这张卡和自己场上另外 1 只满足 `f` 的怪兽解放。自然叶脉、自然向日葵（「自然」怪兽）、小蜜蜂（昆虫族）、
  奈芙提斯之引导者（哪一只都可以）。`ban` 为真时不是解放，是除外：劫持翼龙（机械族）、宝石骑士·翠玉（通常怪兽） -/
  | pair (f : MonsterFilter) (ban : Bool := false)
  /-- 取除这张卡的 `n` 个超量素材（取除哪几个由发动的一方选，见 `Action.ignite`）。手甲射手、超重型炮塔列车 古斯塔夫最大炮 -/
  | detach (n : Nat)
  /-- 丢弃 `n` 张满足 `f` 的手卡（丢弃哪几张由发动的一方选，见 `Action.ignite`；送去墓地，丢弃的卡的「被丢弃时」的效果诱发，
  「从手卡送去墓地」的代价（`IgnAbility.send`）不诱发）。
  贤者 喀戎（1 张魔法卡）、命运英雄 扣杀人（送去墓地 1 张「命运英雄」卡）、冰结界的军师（送去墓地 1 张「冰结界」怪兽） -/
  | discard (n : Nat) (f : CardFilter)
  /-- 支付 `n` 基本分（和 `Cost.payLP` 一样）。基本分之外没有东西减少，所以没有「1 回合 1 次」的话
  发动也用掉 `Player.effectsLeft`（`IgnAbility.units`）。念力跳跃者（1000）、力量注射师（600）、机动城的齿轮巨人（800） -/
  | payLP (n : Nat)
  /-- 把 `n` 张满足 `f` 的手卡放回卡组最下面（和 `Cost.bottom` 一样；不是丢弃；`top` 为真的话放回最上面）。和支付基本分一样。
  薰风的疾风 莉兹（1 张）、核成风神（1 张「核成兽的钢核」，最上面） -/
  | bottom (n : Nat) (f : CardFilter) (top : Bool := false)
  /-- 从自己墓地把 `n` 张满足 `f` 的卡除外（和 `Cost.banishGY` 一样，选哪几张见 `Action.ignite`）。和支付基本分一样。
  未来侍（1 只怪兽）、宝石骑士·堇青（1 只「宝石」怪兽） -/
  | banish (n : Nat) (f : CardFilter)
  /-- 从手卡、场上、卡组里选（`PickCost`，和 `Cost.pick` 一样；动作里的编号见 `pickMonster` 这些）。场上的魔法·陷阱卡、
  给对方观看的手卡都可以是代价，所以没有「1 回合 1 次」的话发动也用掉 `Player.effectsLeft`。
  巨刃斩龙、重力击龙（自己场上表侧表示的 1 张永续魔法卡送去墓地）、海龙-泰达路斯（表侧表示的「海」）、
  魔导弓士 拉穆尔（手卡 1 张「魔导书」魔法卡给对方观看） -/
  | pick (k : PickCost)
  deriving Repr, DecidableEq

/-- 没有代价（诱发效果大多是这样） -/
def IgnCost.free : IgnCost → Bool
  | .none => true
  | _ => false

/-- 怪兽的诱发效果 -/
structure TrigAbility where
  when : TrigWhen
  effect : TrigEffect
  /-- 发动条件。「自己场上有「王后骑士」存在的场合，这张卡召唤成功时，可以……」（国王骑士） -/
  cond : TrigCond := .free
  /-- 「可以」发动（选发效果）；否则是必发效果，能发动就一定要发动 -/
  optional : Bool := false
  /-- 「这个卡名的效果 1 回合只能使用 1 次」：发动过一次之后，这回合同名卡的这个效果不能再发动 -/
  once : Bool := false
  /-- 「……时，可以……」：诱发之后又发生了别的事，就**错过时点**，不能发动（见 `Pend.misses`）。
  只对选发效果有意义；必发效果和「……的场合，可以……」的效果不会错过时点 -/
  canMiss : Bool := false
  /-- 接着处理的效果（`Follow`）。隆隆隆巨人、超重武者 磁石-Q -/
  follow : Option Follow := none
  /-- 「1 回合 1 次」（没有写「这个卡名的」）：和 `once` 一起用，按这只怪兽的编号记，不按卡名（`Pend.each`）。月光舞狮子姬 -/
  each : Bool := false
  /-- 发动的代价（`Pend.cost`）。魔轰神兽 寇克特（丢弃 1 张「魔轰神」手卡）、红莲恐龙（取除 1 个超量素材） -/
  cost : IgnCost := .none
  /-- 「这个效果发动的回合，自己不能……」：和 `IgnAbility.oath` 一样，这回合已经做过那件事的话不能发动，发动的时候
  记下来（`Pend.oath`）。燃烧拳击手 左右开弓拳手（「燃烧拳击手」以外不能特殊召唤） -/
  oath : Oath := {}
  /-- 「这张卡有……在作为超量素材的场合，得到以下效果」：有满足它的超量素材的时候才诱发（`Monster.hasMat`）。
  混沌超量 机装魔人 引擎天将（「机装天使 引擎天兵」） -/
  mat : Option CardFilter := none
  deriving Repr, DecidableEq

/-- 发动一次用掉多少 `Player.effectsLeft`（`Pend.units`） -/
def TrigAbility.units (t : TrigAbility) : Nat :=
  t.effect.units + Follow.unitsOf t.follow + (!t.cost.free).toNat

/-- 起动效果的效果 -/
inductive IgnEffect where
  | trig (e : TrigEffect)
  /-- 给与对方解放的怪兽在场上的攻击力一半的伤害。弹射龟 -/
  | halfTributeAtk
  /-- 以对方场上 1 只攻击力在这张卡的攻击力以下的表侧表示怪兽为对象，送去墓地，给与对方 `burn` 伤害（`Send.maxAtk`，
  发动时定下来：`IgnEffect.eval`）。No.50 黑玉米号 -/
  | sendBelow (burn : Nat)
  /-- 以场上 1 只怪兽为对象，要和这张卡的攻击力比较（`Send.than`；发动时这张卡的攻击力由 `IgnEffect.eval` 填上，
  结算时再比较一次）。元素英雄 雷霆巨人、流浪勇者 弗里德、魔轰神 加尔巴斯（都是破坏：`Send.kill`） -/
  | vs (h : Send)
  deriving Repr, DecidableEq

/-- 结算时不会让局面「变大」的起动效果（`TrigEffect.safe`） -/
def IgnEffect.safe : IgnEffect → Bool
  | .trig e => e.safe
  | .halfTributeAtk | .sendBelow _ | .vs _ => true

/-- 发动一次用掉多少「会让局面变大的效果」的次数（`Effect.units`） -/
def IgnEffect.units : IgnEffect → Nat
  | .trig e => e.units
  | .halfTributeAtk | .sendBelow _ | .vs _ => 0

/-- 怪兽的起动效果：回合玩家在自己的主要阶段、开放状态（没有连锁）时，从自己场上表侧表示的怪兽发动，
速度 1（见 `State.ignite`） -/
structure IgnAbility where
  effect : IgnEffect
  cost : IgnCost := .none
  /-- 「1 回合 1 次」：这只怪兽表侧表示在场上的期间，这回合只能发动一次
  （离场、变成里侧表示之后再回来，就是一张新的卡，又可以发动了；把自己变成里侧表示的效果例外：`MonsterSpec.keepsOnce`） -/
  once : Bool := false
  /-- 「这个卡名的效果 1 回合只能使用 1 次」：发动过一次之后，这回合同名卡的这个效果都不能再发动了
  （同名的另一只怪兽、离场之后再回来的这只怪兽都不行；见 `State.used`）。光子蜥蜴 -/
  nameOnce : Bool := false
  /-- 「发动的回合，这张卡不能宣言攻击」：这回合已经宣言过攻击的话不能发动，发动之后这回合不能攻击（`Monster.limit`；
  可以改变表示形式）。钢铁指猴、超传导恐兽 -/
  noAttack : Bool := false
  /-- 「这个效果发动的回合，自己不能……」：和魔法陷阱卡的 `Card.oath` 一样，支付代价时记下来。
  幻奏的音姬 天才之莫扎特 -/
  oath : Oath := {}
  /-- 代价 `IgnCost.discard` 是「从手卡送去墓地」，不是「丢弃」：送去墓地的卡的「被丢弃时」的效果不诱发
  （和 `Card.sendCost` 一样）。命运英雄 扣杀人、冰结界的军师、树熊海獭树熊 -/
  send : Bool := false
  /-- 「对方不能对应这个效果的发动把……发动」（`ChainLimit`）。超次元机器人 银河破坏王 -/
  limit : ChainLimit := {}
  /-- 接着处理的效果（`Follow`）。混沌No.15 机关傀儡-连环杀手、飞溅闪屏法师 -/
  follow : Option Follow := none
  /-- 「自己场上有……的场合」才能发动（`Control`，都要满足；只在发动时看）：六武众的先导（这张卡以外的「六武众」怪兽，
  这张卡也算进去，所以是 2 只）、女武神五女、灰灭都的先驱（对方场上有攻击力 2800 以上的怪兽）、落单佣兵部队（没有别的怪兽） -/
  ifs : List Control := []
  /-- 「自己墓地的怪兽只有……的场合」才能发动（`GraveCond`，都要满足；只在发动时、支付代价之前看）。
  森之圣兽 绿叶独角兽（兽族） -/
  piles : List GraveCond := []
  /-- 「自己手卡是 0 张的场合」。滑动触控王冠人 -/
  noHand : Bool := false
  /-- 「这张卡召唤·特殊召唤的回合」。急袭猛禽-驱逐伯劳 -/
  risen : Bool := false
  /-- 「这张卡有……在作为超量素材的场合，得到以下效果」（`Monster.hasMat`；发动时看，支付代价之前）。
  诱发效果的是 `TrigAbility.mat`（混沌超量 机装魔人 引擎天将） -/
  mat : Option CardFilter := none
  /-- 效果的数值按代价算（`Meter`，`IgnAbility.eval`）。宝石骑士·红玉 -/
  meter : Option Meter := none
  /-- 只能在主要阶段 1 发动。暗黑俯冲轰炸机 -/
  main1 : Bool := false
  /-- 「这张卡攻击表示存在的场合」（只在发动时看）。城堡之门 -/
  stand : Bool := false
  deriving Repr, DecidableEq

/-- 代价里有解放 -/
def IgnCost.tributes : IgnCost → Bool
  | .none => false
  | .tribute n .. => decide (0 < n)
  | .self .. | .pair .. => true
  | .detach _ | .discard .. | .payLP _ | .bottom .. | .banish .. | .pick _ => false

/-- 代价里有取除超量素材（至少 1 个） -/
def IgnCost.detaches : IgnCost → Bool
  | .detach n => decide (0 < n)
  | _ => false

/-- 代价里有丢弃手卡（至少 1 张） -/
def IgnCost.discards : IgnCost → Bool
  | .discard n _ => decide (0 < n)
  | _ => false

/-- 这只怪兽的这个起动效果这回合只能发动一次：「1 回合 1 次」，或者「这个卡名的效果 1 回合只能使用 1 次」
（同一只怪兽当然也只能发动一次），记在怪兽上（`Monster.onceUsed`） -/
def IgnAbility.perCopy (g : IgnAbility) : Bool := g.once || g.nameOnce

/-- 一回合里能发动的次数本来就有限：代价里有解放、取除超量素材或者丢弃手卡，或者一回合只能发动一次。
不是这样的话（只支付基本分……），发动也要用掉 `Player.effectsLeft`（`IgnAbility.units`） -/
def IgnAbility.bounded (g : IgnAbility) : Bool := g.perCopy || g.cost.tributes || g.cost.detaches || g.cost.discards

/-- 发动一次起动效果用掉多少 `Player.effectsLeft`：效果的（`IgnEffect.units`），次数没有限制的再加 1，
后半句要再选一次卡、会让局面变大的再加上它的（`Follow.units`） -/
def IgnAbility.units (g : IgnAbility) : Nat :=
  g.effect.units + (!g.bounded).toNat + Follow.unitsOf g.follow

/-- 怪兽的诱发即时效果：满足时点 `trigger` 时，有优先权的一方（哪一方的回合都可以）从自己场上表侧表示的怪兽发动，
速度 2（见 `State.quickEffect`）。「对方」是相对于这只怪兽的控制者 -/
structure QuickAbility where
  trigger : Trigger
  effect : Effect
  /-- 代价：和起动效果的一样（`IgnCost`）。解放这张卡（零点守卫士、陷阱处理班 A组、魔力吸收球体），取除超量素材
  （取除哪几个由发动的一方选，见 `Action.quick`；龙卷龙、风纪宫司 祝词），解放别的怪兽（椿姬 提泰妮娅），
  丢弃手卡（魔女术工匠·服装女巫），支付基本分（精神界恶魔），除外墓地的卡（炎热刀 日珥）…… -/
  cost : IgnCost := .none
  /-- 「1 回合 1 次」（「表侧表示在场上只能使用 1 次」也一样：一回合之内没有区别）。雷魔神-桑迦 -/
  once : Bool := false
  /-- 「这个卡名的效果 1 回合只能使用 1 次」：和起动效果的 `IgnAbility.nameOnce` 一样按卡名记 -/
  nameOnce : Bool := false
  /-- 只在对方回合才能发动：这一回合只有对手能发动。魔力吸收球体、雷魔神-桑迦 -/
  oppTurn : Bool := false
  /-- 只在自己回合才能发动：这一回合只有回合玩家能发动。鲜花骑士 -/
  myTurn : Bool := false
  /-- 只在这张卡被攻击时才能发动。雷魔神-桑迦 -/
  attacked : Bool := false
  /-- 只在以这张卡为对象的卡的发动、效果的发动时才能发动（连锁上最后一环的对象里有这张卡，`State.aimedAt`）。
  内向尼特魔术师 -/
  aimed : Bool := false
  /-- 只对别的怪兽的效果的发动才能发动：不能连锁到这只怪兽自己的效果上。进化帝·蛙颌翼龙 -/
  others : Bool := false
  /-- 自己手卡 0 张的时候才能发动。炼狱龙 食人魔龙鬼 -/
  noHand : Bool := false
  /-- 只在主要阶段才能发动（哪一方的回合都可以；ygopro：`ph==PHASE_MAIN1 or ph==PHASE_MAIN2`）；对方要进入战斗阶段的时候
  也可以（`State.mainEnd`）。娱乐伙伴 鞭子蛇、失乐之魔女 -/
  mainOnly : Bool := false
  /-- 必发（卡的文本是「发动」，没有「可以」）：能发动的时候必须发动，不能放弃，也不能做别的事
  （`State.mustQuick`）。死灵骑士 -/
  forced : Bool := false
  /-- 代价 `IgnCost.discard` 是「从手卡送去墓地」，不是「丢弃」（和 `IgnAbility.send` 一样）。自然地星狮 -/
  send : Bool := false
  /-- 接着处理的效果（`Follow`）。英豪冠军 草薙剑王、No.65 裁断魔人 -/
  follow : Option Follow := none
  /-- 场上有……的时候才能发动（和 `IgnAbility.ifs` 一样，只在发动时看）。恶魔根源 -/
  ifs : List Control := []
  /-- 这张卡是特殊召唤的（`Monster.sp`）才能发动。封狼雷坊 -/
  special : Bool := false
  /-- 只在战斗步骤、没有连锁的时候才能发动（ygopro：`GetCurrentPhase()==PHASE_BATTLE_STEP and GetCurrentChain()==0`）：
  战斗阶段开始的窗口（`Event.battleStart`）里也不行。高速战士 -/
  step : Bool := false
  /-- 这张卡通常召唤的回合才能发动（`Monster.normalUp`）。高速战士 -/
  normal : Bool := false
  /-- `some true`：战斗的自己的怪兽是这张卡（注射天使 莉莉、熔岩谷炎人）；`some false`：是另外的怪兽（幻想之见习魔导师） -/
  fight : Option Bool := none
  /-- 「1 次战斗只能使用 1 次」：同一条连锁上只能发动一次（伤害步骤里的一个窗口只有一条连锁）。注射天使 莉莉 -/
  perBattle : Bool := false
  /-- 「这张卡有……在作为超量素材的场合，得到以下效果」（和 `IgnAbility.mat` 一样） -/
  mat : Option CardFilter := none
  /-- 效果的数值按代价算（`Meter`，`QuickAbility.eval`）。假面英雄 光牙 -/
  meter : Option Meter := none
  /-- 从手卡也能发动的同一个效果（从手卡发动的写在 `MonsterSpec.handTrap`）：「1 回合只能使用 1 次」两边合起来算
  （`Player.handSpent`、`State.fieldSpent`）。六花精 铁筷子 -/
  hand : Bool := false
  /-- 自己的满足条件的怪兽（要表侧表示）和对方的怪兽进行战斗的战斗步骤才能发动，1 次战斗 1 次（`State.boxing`）。
  No.105 燃烧拳击手 流星之指套拳士 -/
  boxing : Option MonsterFilter := none
  deriving Repr, DecidableEq

/-- 这只怪兽的这个诱发即时效果这回合只能发动一次：「1 回合 1 次」或者「这个卡名的效果 1 回合只能使用 1 次」，
记在怪兽上（`Monster.quickUsed`：和起动效果的分开，鲜花女男爵两个效果这回合都能用） -/
def QuickAbility.perCopy (q : QuickAbility) : Bool := q.once || q.nameOnce

/-- 代价里有解放、取除超量素材或者丢弃手卡：能发动的次数本来就有限。不是这样的话发动要用掉 `Player.effectsLeft`
（`QuickAbility.units`；「1 回合 1 次」的也是） -/
def QuickAbility.bounded (q : QuickAbility) : Bool := q.cost.tributes || q.cost.detaches || q.cost.discards

/-- 发动一次诱发即时效果用掉多少 `Player.effectsLeft`：效果的、没有那样的代价的再加 1、后半句要再选一次卡的再加 1 -/
def QuickAbility.units (q : QuickAbility) : Nat :=
  q.effect.units + (!q.bounded).toNat + Follow.unitsOf q.follow

/-- 自己场上的第 `i` 只怪兽作为代价（`Cost.pick`）的编号 -/
def pickMonster (i : Nat) : Nat := 4 * i

/-- 自己魔法与陷阱区的第 `i` 张卡作为代价的编号 -/
def pickSpellTrap (i : Nat) : Nat := 4 * i + 1

/-- 第 `i` 张手卡（发动的卡已经离开手卡）作为代价的编号 -/
def pickHand (i : Nat) : Nat := 4 * i + 2

/-- 自己卡组的第 `i` 张卡作为代价的编号 -/
def pickDeck (i : Nat) : Nat := 4 * i + 3

/-- 选的编号 `d` 里区域 `z` 的那些，在那个区域里是第几张（0 是怪兽区，1 是魔法与陷阱区，2 是手卡，3 是卡组，
`PickCost.grave` 的话是墓地） -/
def picksIn (z : Nat) (d : List Nat) : List Nat := (d.filter (· % 4 == z)).map (· / 4)

/-- 发动的代价 -/
inductive Cost where
  | none
  /-- 支付 `n` 基本分。盗贼的七道具 -/
  | payLP (n : Nat)
  /-- 支付基本分的一半（小数舍去）。神之宣告 -/
  | halfLP
  /-- 丢弃 `n` 张满足 `f` 的手卡（丢弃哪几张由发动的一方选，见 `Action.activate`）。天罚、魔法干扰阵（1 张）、
  魔法石采掘（2 张）、魔法再生（从手卡送去墓地 2 张魔法卡：除了「被丢弃时」的效果不诱发（`Card.sendCost`）以外和丢弃一样） -/
  | discard (n : Nat) (f : CardFilter := { sort := .any })
  /-- 把 `n` 张满足 `f` 的手卡除外（除外哪几张由发动的一方选，和丢弃一样）。黑羽之宝札 -/
  | banish (n : Nat) (f : CardFilter)
  /-- 解放自己场上 `n` 只满足 `f` 的怪兽（解放哪几只由发动的一方选，和丢弃一样写在 `Action.activate` 里，
  编号是自己场上的怪兽的编号）。解放的怪兽送去墓地，它们诱发的效果等这张卡结算之后再发动（和起动效果的代价一样，
  见 `State.payCost`）。`atkDamage` 为真时，效果给与的伤害是解放的怪兽原本的攻击力（`Cost.effectOf`）。
  高等抽卡（1 只表侧表示的 8 星以上的怪兽）、超进化药（1 只爬虫类族怪兽）、火灵术-「红」（1 只炎属性怪兽）。
  `send` 为真时不是解放，是送去墓地：「不能解放」的怪兽也可以，衍生物、灵摆怪兽不可以（`Monster.payable`），
  「被解放时」的效果不诱发（`Gone.sent`）。马骨的对价（1 只表侧表示的效果怪兽以外的怪兽）、六武众之理、
  彼岸的沉溺（2 只表侧表示的「彼岸」怪兽）；继承之力（`atkDamage`：攻击力上升送去墓地的怪兽原本的攻击力） -/
  | tribute (n : Nat) (f : MonsterFilter) (atkDamage : Bool := false) (send : Bool := false)
  /-- 把自己场上 `n` 张满足 `f` 的魔法·陷阱卡送去墓地（不算发动的这张卡；`up` 为真时只能是表侧表示的，`more` 为真时
  `n` 张以上都可以；编号是这张卡离开之后自己魔法与陷阱区的编号；灵摆区的卡不可以）。`more` 的话效果回复的基本分是
  每张这么多（`Cost.effectOf`）。平行龙卷（1 张）、魔法花盆（1 张表侧表示的永续陷阱卡）、
  深渊激流（1 张表侧表示的「海」）、非常食（1 张以上，每张 1000） -/
  | sendST (n : Nat) (f : CardFilter) (up : Bool := false) (more : Bool := false)
  /-- 把自己卡组最上面的 `n` 张卡里侧表示除外（不用选）；自己卡组至少有 `need` 张卡才能支付。
  强欲而贪欲之壶（10 张，卡组至少 12 张：ygopro 的代价是 `GetFieldGroupCount(tp,LOCATION_DECK,0)>=12`） -/
  | banishTop (n need : Nat)
  /-- 把自己墓地 `n` 张满足 `f` 的卡除外（除外哪几张由发动的一方选，和丢弃一样写在 `Action.activate` 里，
  编号是自己墓地的卡的编号）；自己墓地里满足 `f` 的卡至少有 `need` 张才能支付（终结之始：「自己墓地有暗属性怪兽
  7 只以上的场合」，除外 5 只）。我我我抽卡（3 只「我我我」怪兽）、偷偷靠近的黑暗（2 只暗属性怪兽）、
  深海咏叹调（1 只水属性怪兽）。
  这些都是咒文速度 1 的卡（只能作为连锁 1 发动），所以发动时连锁上没有以墓地的卡为对象的环，
  墓地的卡离开不用换算对象的位置（`State.graveOut` 只记结算中离开墓地的卡）。`w` 是选的几张卡之间的条件（`Among`）：
  混沌叛徒（光属性、暗属性各 1 只）、重整龙（3 只同名怪兽） -/
  | banishGY (n : Nat) (f : CardFilter) (need : Nat := n) (w : Among := .any)
  /-- 把自己卡组最上面的 `n` 张卡送去墓地（不用选）；自己卡组至少有 `n` 张卡才能支付
  （ygopro 的 `IsPlayerCanDiscardDeckAsCost`）。光之援军（3 张）。和 `banishTop` 一样，代价之前就要满足效果的发动条件
  （检索的卡在支付代价之前就要在卡组里：ygopro 先检查 `chk==0`，再支付代价） -/
  | mill (n : Nat)
  /-- 把 `n` 张满足 `f` 的手卡放回卡组最下面（放哪几张由发动的一方选，和丢弃一样；ygopro 的 `SEQ_DECKBOTTOM`）；
  `top` 为真时放回卡组最上面（`SEQ_DECKTOP`）。薰风的疾风 莉兹（`IgnCost.bottom`）；僵尸带菌者（最上面） -/
  | bottom (n : Nat) (f : CardFilter) (top : Bool := false)
  /-- 从手卡、场上、卡组里选（`PickCost`） -/
  | pick (k : PickCost)
  /-- 取除自己场上的怪兽的超量素材一共 `n` 个（可以是几只怪兽的；编号见 `matIdx`）。超量能量、皇之波动、超量阻挡、
  时间潜行者·表冠操作员（1 个） -/
  | detach (n : Nat)
  deriving Repr, DecidableEq

/-- 一方场上第 `i` 只怪兽（最多 7 只）的第 `k` 个超量素材的编号：选几只怪兽的超量素材时用（`Cost.detach`、`Target.mats`） -/
def matIdx (i k : Nat) : Nat := 7 * k + i

/-- 选的编号 `d`（`matIdx`）里第 `i` 只怪兽的那些，是它的第几个超量素材 -/
def matsOf (i : Nat) (d : List Nat) : List Nat := (d.filter (· % 7 == i)).map (· / 7)

/-- 代价是解放怪兽，或者把自己场上的怪兽、魔法·陷阱卡送去墓地，或者从手卡、场上、卡组里选，或者取除超量素材
（支付之后场上的卡就变了：`State.targetState`） -/
def Cost.tributes : Cost → Bool
  | .tribute .. | .sendST .. | .pick _ | .detach _ => true
  | _ => false

/-- 代价是除外自己墓地的卡（选的编号是墓地的编号） -/
def Cost.exiles : Cost → Bool
  | .banishGY .. => true
  | _ => false

/-- 代价是把手卡放回卡组（选的编号是手卡的编号，但是不算丢弃） -/
def Cost.sinks : Cost → Bool
  | .bottom .. => true
  | _ => false

/-- 作为代价丢弃（或者除外）的手卡的张数 -/
def Cost.cards : Cost → Nat
  | .discard n _ | .banish n _ => n
  | _ => 0

/-- 连接怪兽的连接标记指的方向（从这只怪兽的控制者看：上是对方那一边） -/
inductive Arrow where
  | topLeft
  | top
  | topRight
  | left
  | right
  | bottomLeft
  | bottom
  | bottomRight
  deriving Repr, DecidableEq

/-- 额外卡组的怪兽的种类和召唤条件（素材）。素材的条件 `CardFilter` 对场上的怪兽看的是卡上原本的数值
（`Monster.toCard`）；超量怪兽、连接怪兽没有等级（`MonsterSpec.level` 是 0，见 `MonsterSpec.hasLevel`） -/
inductive ExtraKind where
  /-- 融合怪兽：素材是一张对一个条件的 `mats`（「「青眼白龙」+「青眼白龙」+「青眼白龙」」
  「1 只「宝石骑士」怪兽 + 1 只岩石族怪兽」）。只能用融合魔法（`Effect.fusion`）融合召唤 -/
  | fusion (mats : List CardFilter)
  /-- 同调怪兽：1 只满足 `tuner` 的调整 + 满足 `nonTuner` 的调整以外的怪兽（`more` 为真时 `least` 只以上，否则正好 1 只），
  素材的等级合计等于这只怪兽的等级。极神圣帝 奥丁、不死之魔王 骸骨恶魔（2 只以上） -/
  | synchro (tuner nonTuner : CardFilter) (more : Bool) (least : Nat := 1)
  /-- 超量怪兽：阶级 `rank`；素材是 `n` 只（`more` 为真时 `n` 只以上）等级 `level`、满足 `f` 的怪兽。
  素材不送去墓地，放在这只怪兽下面（`Monster.xyzMats`） -/
  | xyz (rank level n : Nat) (more : Bool) (f : CardFilter)
  /-- 连接怪兽：连接标记的方向 `arrows`（连接标记的数量 `MonsterSpec.linkRating` 就是方向的个数）；
  素材是 `n` 只（`more` 为真时 `n` 只以上）满足 `f` 的怪兽，每只算 1 个素材，
  连接怪兽也可以算作和它的连接标记一样多的素材，合计等于连接标记 -/
  | link (arrows : List Arrow) (n : Nat) (more : Bool) (f : CardFilter)
  deriving Repr, DecidableEq

/-- 场上的怪兽的哪种数值加起来（`StatPer.sum`）。没有等级的超量怪兽、连接怪兽的等级，超量怪兽以外的阶级，
连接怪兽以外的连接标记的数量都是 0；`dfn` 是原本的守备力（`Monster.origDfn`；娱乐伙伴 纸牌守卫者）。
`mats f` 是满足 `f` 的超量素材的数量，`matAtk f`、`matDfn f` 是满足 `f` 的超量素材的攻击力、守备力的合计
（和 `StatPer.me` 一起，看这张卡自己的素材：发条机甲 发条大师；十二兽。守备力看 `StatSum.forDfn`） -/
inductive StatSum where
  | level
  | rank
  | link
  | dfn
  /-- 原本的攻击力（`Monster.origAtk`）。最强之盾 -/
  | atk
  /-- 等级，超量怪兽是阶级。狱火机·亚得米勒（自己场上的效果怪兽的等级·阶级的合计是 8 以下） -/
  | stars
  | mats (f : CardFilter)
  | matAtk (f : CardFilter)
  | matDfn (f : CardFilter)
  deriving Repr, DecidableEq

/-- 「每有 1 张……，这张卡的攻击力上升 `n`」（`MonsterSpec.atkPer`，`State.atkPerBonus`）：数满足 `f` 的卡，
场上的只数表侧表示的怪兽和魔法与陷阱区的表侧表示的卡（`faceDown` 为真时里侧表示的也数：朱罗纪原角龙、新空间侠·火焰甲虫）。
数哪里：自己场上（`myField`）、对方场上（`oppField`）的怪兽，自己墓地（`myGrave`）、对方墓地（`oppGrave`）、
自己除外的卡（`myBanished`），自己的手卡（`myHand`），自己（`mySpellTraps`）、对方（`oppSpellTraps`）的魔法与陷阱区的卡
（场地魔法、灵摆区的卡也在这里：ygopro 的灵摆区的卡是 `TYPE_PENDULUM + TYPE_SPELL`；连锁上发动的卡也在场上，
`State.chainCards`）；`other` 为真时不算这张卡自己，`dfn` 为真时守备力也上升，`down` 为真时是下降（秒杀之暗杀者）。
破坏之剑士（对方场上和墓地的龙族怪兽，500）、机械王（双方场上的机械族怪兽，100）、
元素英雄 炽热侠（自己场上的「元素英雄」怪兽，200）、深海之怒（自己墓地的鱼族·海龙族·水族怪兽，攻击力·守备力 500）、
姆卡姆卡（自己的手卡，攻击力·守备力 300）、龙脉栖息者（自己的魔法与陷阱区的表侧表示的永续魔法，300）。
卡上的攻击力是「？」（`MonsterSpec.atk` 记作 0）、「这张卡的攻击力变成……的数量 × `n`」的怪兽也这样算：ygopro 的
`EFFECT_SET_ATTACK` 比所有的上升下降先适用，别的变化加在上面，原本的攻击力还是 0。红莲魔兽 塔·伊沙（自己除外的卡，400）、
原始太阳 赫利俄斯（双方除外的怪兽，100）、寄生体 壁虱（场上的衍生物，500）、计算器人（自己场上的怪兽的等级合计，300） -/
structure StatPer where
  f : CardFilter
  n : Nat := 1
  myField : Bool := false
  oppField : Bool := false
  myGrave : Bool := false
  oppGrave : Bool := false
  myBanished : Bool := false
  myHand : Bool := false
  mySpellTraps : Bool := false
  oppSpellTraps : Bool := false
  other : Bool := false
  dfn : Bool := false
  faceDown : Bool := false
  down : Bool := false
  /-- 对方除外的卡也数。原始太阳 赫利俄斯 -/
  oppBanished : Bool := false
  /-- 场上的只数衍生物。寄生体 壁虱 -/
  tokens : Bool := false
  /-- 场上的不是数张数，是把这些数值加起来。计算器人（等级）、测量器人（阶级）、累加器人（连接标记） -/
  sum : Option StatSum := none
  /-- 数的就是这张卡自己（和 `sum` 一起：「变成这张卡的等级 × `n`」）。命运女郎·沃特莉 -/
  me : Bool := false
  /-- 只有守备力变化（和 `dfn` 一起）。失落守护者 -/
  noAtk : Bool := false
  /-- 「这张卡**原本**的攻击力（守备力）变成……的数量 × `n`」（ygopro 的 `EFFECT_SET_BASE_ATTACK`）：算原本的数值时也算
  （`State.origAtkOf`、`State.origDfnOf`：收缩、右手持盾左手持剑按它变化），原本的数值变成别的（`Monster.batk`）之后就不再数。
  无限恐龙、失落守护者 -/
  base : Bool := false
  /-- 对方的基本分比自己多多少（「自己的基本分比对方低的场合，……上升那个数值」；不少于对方的话是 0）。念力剑 -/
  gap : Bool := false
  /-- 只数和被影响的这只怪兽同名的卡。地狱联盟（场上的其他怪兽）、守护神之矛（双方墓地）、水之合唱（条件） -/
  sameName : Bool := false
  /-- 墓地里的同名卡只数 1 张（「卡名不同的……」，ygopro 的 `GetClassCount(Card.GetCode)`）。光道龙 格拉古尼斯 -/
  distinct : Bool := false
  /-- 场上的怪兽只数守备表示（`some true`）或者攻击表示（`some false`）的。电池人-单三型、携手魔人 -/
  stance : Option Bool := none
  /-- 魔法与陷阱区里不数场地区域的卡（ygopro 的 `c:GetSequence()<5`）。小丑王 -/
  noField : Bool := false
  deriving Repr, DecidableEq

/-- 召唤规则的特殊召唤（「可以把这张卡从手卡特殊召唤」）的条件。自己、对方场上怪兽的只数都包括里侧表示的
（ygopro 的 `GetFieldGroupCount`）；「自己场上有……怪兽」只看表侧表示的 -/
inductive ProcCond where
  /-- 没有条件（只有代价）。诡术师、触腕鲨 -/
  | free
  /-- 自己场上没有怪兽；`oppHas` 为真时对方场上还要有怪兽（「只有对方场上有怪兽」）。废品前锋；电子龙 -/
  | noMonsters (oppHas : Bool)
  /-- 自己场上有至少 `n` 只满足 `f` 的表侧表示怪兽；`oppHas` 为真时对方场上还要有怪兽。
  废品从者（「废品」怪兽）、纹章兽 野迩（2 只「纹章兽」怪兽）、似耳怪（对方有怪兽、自己有 3 星怪兽） -/
  | control (f : CardFilter) (n : Nat) (oppHas : Bool)
  /-- 自己场上有至少 `n` 只表侧表示的怪兽是同一个种族（ygopro：`Card.IsRace` 和另一只的 `GetRace()`）。
  电子界白帽客（2） -/
  | sameRace (n : Nat)
  /-- 对方场上的怪兽比自己场上的至少多 `n` 只。入魔曼德拉草（1）、魔导电子巨人（2） -/
  | oppMore (n : Nat)
  /-- 对方场上没有怪兽。入侵蠕虫 -/
  | oppNone
  /-- 对方场上有攻击力 `n` 以上的表侧表示怪兽。限界龙 施瓦西龙 -/
  | oppAtk (n : Nat)
  /-- 对方场上有至少 `n` 只怪兽（里侧表示的也算）。强力侵略者（2 只，可以不用解放作召唤） -/
  | oppAtLeast (n : Nat)
  /-- 这张卡是自己唯一的手卡。疾风之暗黑骑士 盖亚（可以不用解放作召唤） -/
  | handOnly
  /-- 自己墓地有至少 `n` 种卡名不同的满足 `f` 的卡（ygopro 的 `GetClassCount(Card.GetCode)`）。
  熔岩焚烧者、熔岩风神翼龙（3 种「熔岩」怪兽） -/
  | grave (f : CardFilter) (n : Nat)
  /-- 自己墓地有怪兽，而且全部是满足 `f` 的怪兽（魔法陷阱卡不看）。上弦式神（机械族） -/
  | graveOnly (f : CardFilter)
  /-- 自己的基本分在 `n` 以下。茫漠的死者（2000） -/
  | lpAtMost (n : Nat)
  /-- 自己的基本分比对方少。恐龙底座、黄金荣耀-滚球手 -/
  | behind
  /-- 数出来的张数（`State.perCount`，自己看来；`StatPer.n` 不用）至少 `least` 张，`most` 不是 `none` 的话最多那么多张。
  暗黑武装龙（自己墓地的暗属性怪兽正好 3 只）、地灵神 格兰索尔（地属性怪兽正好 5 只）、暗黑创世神（5 只以上）、
  极星兽 古尔法克西（对方场上的同调怪兽）、机炎星-吴郊狼（自己场上的「炎舞」魔法·陷阱卡）、
  新炎狱火源（对方的墓地 3 张以下）、光芒使者 魔道士（除外的光属性怪兽 3 只以上） -/
  | count (p : StatPer) (least : Nat) (most : Option Nat := none)
  /-- 自己场上的怪兽全部是满足 `f` 的表侧表示怪兽（没有怪兽也成立）。刚鬼 闪光斧踢蝎（「刚鬼」怪兽，可以不用解放作召唤） -/
  | onlyMine (f : CardFilter)
  /-- 两个条件都成立。暗黑创世神（而且自己场上没有怪兽） -/
  | both (a b : ProcCond)
  /-- 至少有一个条件成立。日珥手（三个卡名的任意一个） -/
  | either (a b : ProcCond)
  /-- 自己场上满足 `f` 的表侧表示怪兽有至少 `n` 种卡名。不知火的师范（2 只以上卡名不同的「不知火」怪兽） -/
  | names (f : CardFilter) (n : Nat)
  /-- 自己的额外卡组（连同表侧表示的）比对方的少 `n` 张以上。再生圣经（5 张） -/
  | extraLess (n : Nat)
  /-- 场上的这些条件（`Control.holds`，自己看来）都成立。光波双颚机（对方场上有从额外卡组特殊召唤的怪兽，自己场上没有
  怪兽）、绚岚之达维（对方场上没有魔法·陷阱卡） -/
  | fields (ks : List Control)
  deriving Repr, DecidableEq

/-- 召唤规则的特殊召唤的代价（不是发动，不能被连锁） -/
inductive ProcCost where
  | none
  /-- 丢弃这张卡以外的 1 张手卡。诡术师 -/
  | discard
  /-- 解放自己场上 1 只满足 `f` 的怪兽（里侧表示的也行）。触腕鲨（水属性怪兽） -/
  | tribute (f : CardFilter)
  /-- 从自己墓地除外卡：`fs` 的每个条件各 1 张，不能同一张算两次（`CardFilter.cover`）。除外的卡不在墓地了，
  别的效果不能再选它们。因菲尔诺（1 只炎属性怪兽）、恶魔铲土虫（2 只昆虫族怪兽）、混沌巫师（光属性和暗属性
  怪兽各 1 只）、冰炎之双龙（炎属性 1 只、水属性 2 只）、魔法攻击士（1 张魔法卡） -/
  | banish (fs : List CardFilter)
  /-- 把对方场上 1 张满足 `f` 的表侧表示的魔法·陷阱卡送去墓地（编号是对方魔法与陷阱区的编号；灵摆区的卡不可以）。
  陷阱吞噬者（陷阱卡） -/
  | send (f : CardFilter)
  /-- 和发动的代价一样支付（`Cost`；编号是这张卡离开手卡之后的）。`fs` 不是空的话，选的卡（`Cost.chosen`）还要和这些条件
  一一对上（`CardFilter.cover`）。暗黑战士 格雷法（丢弃 1 只 5 星以上的暗属性怪兽）、垃圾王（支付 2000 基本分）、
  炮塔战士（解放 1 只战士族怪兽）、异次元的精灵（自己场上 1 只怪兽除外）、内燃雷火沸动机（手卡·场上 1 张卡送去墓地）、
  门之守护神（解放三个卡名的怪兽各 1 只） -/
  | pay (c : Cost) (fs : List CardFilter := [])
  deriving Repr, DecidableEq

/-- 按作为代价选的卡 `cs` 算的数值（`ProcMade`） -/
inductive ProcVal where
  /-- 每张 `n`。机甲大炮（800） -/
  | each (n : Nat)
  /-- 原本的攻击力的合计（「?」当作 0）。炮塔战士、真魔兽 加泽特 -/
  | atk
  /-- 原本的等级的合计 × `n`。合成龙（300） -/
  | level (n : Nat)
  /-- 原本的攻击力的合计的 2 倍。伟大魔兽 加泽特 -/
  | twice
  deriving Repr, DecidableEq

/-- 用召唤规则特殊召唤的这张卡变成什么样（`Proc.made`）。是这张卡自己的效果：效果被无效、变成里侧表示的话消失 -/
inductive ProcMade where
  | none
  /-- 攻击力上升。炮塔战士（解放的怪兽原本的攻击力）、机甲大炮（每只送去墓地的怪兽 800） -/
  | atkUp (v : ProcVal)
  /-- 攻击力变成。合成龙（送去墓地的怪兽的等级合计 × 300）、真魔兽 加泽特（解放的怪兽原本的攻击力合计） -/
  | atkTo (v : ProcVal)
  /-- 等级变成 `n` 星。半月龙 半径龙（8 星）、怒怒怒破坏者（4 星） -/
  | level (n : Nat)
  /-- 攻击力·守备力变成。电子天龙头、邪龙 阿难陀（除外的数量 × 500、× 600）、朱罗纪伶盗龙（同调素材原本攻击力的合计） -/
  | both (v : ProcVal)
  /-- **原本的**攻击力·守备力变成（不是 0 的话；`Monster.made`）。巨岩龙（除外的数量 × 700）、
  飞碟机人战士（融合素材原本攻击力的合计） -/
  | base (v : ProcVal)
  /-- **原本的**攻击力变成（守备力不变）。邪心英雄 暗黑地魔（融合素材原本攻击力的合计） -/
  | baseAtk (v : ProcVal)
  deriving Repr, DecidableEq

/-- 「把……怪兽 1 只解放，这张卡可以上级召唤」（`MonsterSpec.oneTribute`）：条件 `cond` 成立的话，7 星以上的这张卡
解放 1 只满足 `f` 的自己场上的怪兽（里侧表示的也可以）就能上级召唤（`State.oneTributeOk`）。只是召唤，
`set` 为真时盖放也可以（ygopro 的 `EFFECT_SUMMON_PROC`、`EFFECT_SET_PROC`；脚本的条件是
`c:IsLevelAbove(7) and minc<=1 and Duel.CheckTribute(c,1,1,mg)`） -/
structure OneTribute where
  f : CardFilter := {}
  cond : ProcCond := .free
  set : Bool := false
  /-- 「这个方法召唤的这张卡的原本攻击力·守备力变成……」（`State.madeBy`）。来自地狱的使者（1300/900） -/
  made : Option (Nat × Nat) := none
  /-- 「这个方法召唤的这张卡变成 `n` 星」。来自地狱的使者（5 星） -/
  level : Option Nat := none
  deriving Repr, DecidableEq

/-- 召唤规则的特殊召唤：条件、代价、表示形式（`pos = some .attack` 只能表侧攻击表示，`some .defense` 只能表侧守备表示，
`none` 自己选），`once` 为真时「这个方法的特殊召唤 1 回合只能有 1 次」（按卡名记，`State.used`） -/
structure Proc where
  cond : ProcCond := .free
  cost : ProcCost := .none
  pos : Option Position := none
  once : Bool := false
  /-- 「这个方法特殊召唤之后，这回合自己不能……」：只限制之后的（之前已经特殊召唤过别的怪兽也可以用；`Player.swearOath`）。
  超重武者 大草鞋-G（不是「超重武者」怪兽不能特殊召唤）、剑式阴极雷火沸动机（从额外卡组只能特殊召唤 4 阶超量怪兽）、
  燃烧拳击手 练习拳手（不能进行战斗阶段） -/
  oath : Oath := {}
  /-- 这样特殊召唤的这张卡的攻击力、等级怎么变 -/
  made : ProcMade := .none
  deriving Repr, DecidableEq

/-- 不从手卡的召唤规则的特殊召唤（`MonsterSpec.far`，`State.procFrom`）：从 `src`（`deck` 卡组、`grave` 墓地、
`extra` 额外卡组）按 `proc` 特殊召唤，条件、代价这些和从手卡的一样看。从额外卡组的是接触融合（`SpHow.contact`）。
从卡组的凭依装着-奥丝、从墓地的狱火机·亚得米勒的 `proc` 和从手卡的（`MonsterSpec.proc`）一样，光脉冲星龙的代价不一样。
简化：接触融合的怪兽总是放在主要怪兽区（素材离场之后总有空位），真的对局里也可以放在额外怪兽区 -/
structure Far where
  src : Birth
  proc : Proc
  deriving Repr, DecidableEq

/-- 召唤规则的特殊召唤的代价让几张卡回到手卡、卡组（`State.payBack`，每张用掉 1 次 `Player.effectsLeft`） -/
def ProcCost.units : ProcCost → Nat
  | .pay (.pick k) _ => if k.how.goes then k.n else 0
  | _ => 0

/-- 这样特殊召唤 1 次用掉多少 `Player.effectsLeft`：从墓地的 1 次（墓地的卡不计入一回合的长度，`TurnBound.lean`），
加上代价的 -/
def Far.units (f : Far) : Nat := (if f.src == .grave then 1 else 0) + f.proc.cost.units

/-- 怪兽的持续效果：这只怪兽表侧表示在场上时，场上满足 `f` 的表侧表示怪兽攻击力上升 `atkUp`、下降 `atkDown`
（`f.side` 相对于这只怪兽的控制者；满足条件的话也包括这只怪兽自己）。
总剑司令 加特姆士（自己的「剑士」怪兽 +400）、超级流星（光属性 +500，暗属性 −400：两个 `Boost`） -/
structure Boost where
  f : MonsterFilter
  atkUp : Nat := 0
  atkDown : Nat := 0
  deriving Repr, DecidableEq

/-- 持续的攻击力·守备力变化（`Flux`）的条件（`FluxWhen.holds`）。「自己」是有这个效果的卡的控制者 -/
inductive FluxWhen where
  /-- 数出来的张数（`State.perCount`，`StatPer.n` 不用）至少 `least` 张，`most` 不是 `none` 的话最多那么多张。
  正义盟军怪兽在自己场上（炎狱魔术师：1 以上）、自己没有手卡（电控独眼巨人：`some 0`）、对方墓地 4 张以下（新炎狱剑士）、
  场上没有别的怪兽（小丑王）、场上有场地魔法（亲子玉米） -/
  | count (p : StatPer) (least : Nat) (most : Option Nat := none)
  /-- 这只怪兽是这个表示形式。妖精王 奥布朗（守备表示） -/
  | pos (p : Position)
  /-- 自己的回合（`mine`）或者对方的回合。破邪之魔法壁 -/
  | turn (mine : Bool)
  /-- 自己的（`mine`）或者对方的战斗阶段。炎之精灵 伊夫里特、岩之精灵 泰坦、勇气的旗印 -/
  | battle (mine : Bool)
  /-- 自己墓地里有怪兽，而且原本的种族都和被影响的这只怪兽的种族一样。一族的团结 -/
  | kin
  /-- 被影响的这只怪兽正在攻击（从攻击宣言到伤害步骤结束）。怒怒怒机器人 -/
  | attacks
  /-- 有这个效果的这只怪兽是特殊召唤的（「只要特殊召唤的这张卡在怪兽区域存在」）。鲜花之女王 索娜塔（幻奏） -/
  | special
  /-- 有这个效果的这只怪兽是从这里特殊召唤的（ygopro 的 `IsSummonLocation`）。九尾狐、堕天使 埃地·阿拉耶（墓地） -/
  | born (b : Birth)
  /-- 被影响的这只怪兽是攻击表示（`atk`）或者守备表示。最强之盾 -/
  | stance (atk : Bool)
  /-- 有这个效果的这只怪兽是用它自己的召唤规则特殊召唤的（`Monster.byProc`；「这个方法特殊召唤的这张卡」，ygopro 的
  `SUMMON_VALUE_SELF`）。凭依装着-奥丝（贯穿） -/
  | proc
  deriving Repr, DecidableEq

/-- 按条件、按张数的持续的攻击力·守备力变化（`State.flux`）：怪兽的（`MonsterSpec.fluxes`，表侧表示在场上时）和
魔法陷阱卡的（`Aura.flux`；装备卡只对装备的怪兽）。`whens` 的条件都满足时，场上满足 `f` 的表侧表示怪兽
（`f.side` 相对于有这个效果的卡的控制者；`me` 为真时只有这只怪兽自己，`other` 为真时不包括它自己，
`sameAttr` 为真时只有和它同属性的）攻击力上升 `atkUp`、下降 `atkDown`，守备力上升 `defUp`、下降 `defDown`；
`per` 是 `some p` 的话这些数值 × 张数（`State.perCount`，这张卡的控制者看来；`StatPer.other`、`StatPer.me`、
`StatPer.sameName` 说的是被影响的那只怪兽），`equips` 为真时 × 这只怪兽装备着的装备卡的数量。
`fixed` 为真的话，条件满足不满足都算「已经在适用」（`State.upIds`）：ygopro 里条件写在数值或者对象里（`SetValue`、
`SetTarget`，不是 `SetCondition`），或者这回合里不会变。
黑魔术少女（`me`，双方墓地的「黑魔术师」和「黑混沌之魔术师」，300）、联合军（自己场上的战士族·魔法师族怪兽，200）、
强者的苦痛（对方的怪兽，自己的等级 × 100）、大日充能者（`equips`，300）、一族的团结（`fixed`） -/
structure Flux where
  f : MonsterFilter := {}
  me : Bool := false
  other : Bool := false
  sameAttr : Bool := false
  atkUp : Nat := 0
  atkDown : Nat := 0
  defUp : Nat := 0
  defDown : Nat := 0
  per : Option StatPer := none
  equips : Bool := false
  whens : List FluxWhen := []
  fixed : Bool := false
  /-- 最多变化这么多（「最多 2000」）。念力剑 -/
  cap : Option Nat := none
  /-- 装备卡的效果，但是不只对装备的怪兽：场上满足 `f` 的怪兽都有。闪电之剑（场上的全部水属性怪兽） -/
  area : Bool := false
  deriving Repr, DecidableEq

/-- 「不受……的效果影响」的持续效果：怪兽的（`MonsterSpec.exempts`，表侧表示在场上时）和魔法陷阱卡的（`Aura.exempt`；
装备卡只对装备的怪兽）。`whens` 的条件都满足时，场上满足 `f` 的表侧表示怪兽（`f.side` 相对于有这个效果的卡的控制者；
`me` 为真时只有这只怪兽自己，`others` 为真时不包括这只怪兽的同名怪兽；`normal` 为真时只有通常怪兽，`plain` 为真时只有
效果怪兽以外的怪兽，`owned` 为真时只有这张卡的控制者持有的怪兽）不受 `immune` 这些效果影响（`State.immunities`）。
天下人 紫炎（`me`，陷阱卡）、深海战士（`me`，场上有「海」存在的场合，魔法卡）、白骨夫人（3 星以下的不死族怪兽，
魔法·陷阱卡）、绝对魔法禁止区域（`plain`，魔法卡）、沙尘之结界（`normal`，对方的魔法卡）、
暴君的威压（`owned`，陷阱卡） -/
structure Exempt where
  f : MonsterFilter := {}
  me : Bool := false
  others : Bool := false
  normal : Bool := false
  plain : Bool := false
  owned : Bool := false
  immune : Immune := {}
  whens : List FluxWhen := []
  deriving Repr, DecidableEq

/-- 怪兽自己的「不会被战斗破坏」（`MonsterSpec.battleProof`，`State.battleGuard`），这张卡表侧表示时才有：
`minAtk` 是只在和攻击力 `minAtk` 以上的怪兽战斗时（翻弄敌人的精灵剑士、小走鹃：1900）；
`maxAtk` 是只在和攻击力 `maxAtk` 以下的怪兽战斗时（异次元龙：1900）；
`times` 是每回合只有 `times` 次（`Monster.proofUsed` 记着这回合已经用了几次；旋翼机人、暗黑共鸣者 1 次，盾翼怪鸟 2 次）；
`pos` 是只在这个表示形式时（隆隆隆石人只在守备表示）；`noHand` 是只在自己没有手卡时（再生僵尸）；
`matAttr` 是只在有这个属性的怪兽作为超量素材时（猫鲨：水属性）；`mats` 是只在有超量素材时（神骑 矢车菊圣人马） -/
structure BattleProof where
  minAtk : Option Nat := none
  maxAtk : Option Nat := none
  times : Option Nat := none
  pos : Option Position := none
  noHand : Bool := false
  matAttr : Option Attribute := none
  mats : Bool := false
  deriving Repr, DecidableEq

/-- 怪兽的持续效果：这只怪兽表侧表示在场上时，满足 `f` 的表侧表示怪兽有保护 `ward`（不写的话是不会被战斗破坏；
`f.side`、`ward.foe` 相对于这只怪兽的控制者；`other` 为真时不包括这只怪兽自己，`others` 为真时不包括同名怪兽，
`me` 为真时只有这只怪兽自己）。`pos`、`noHand`、`notMain2` 是这只怪兽自己的条件（`Shield.on`）：只在这个表示形式时，
只在自己没有手卡时，自己的主要阶段 2 以外，`special` 是只在这只怪兽是特殊召唤的时候（幻奏的音女 阿莉娅）；
`maxAtk` 是现在的攻击力最多是多少的怪兽。
亚马逊女王（自己场上的「亚马逊」怪兽，也包括自己）、武神器-足（自己场上的其他兽族·兽战士族·鸟兽族怪兽）；
威风妖怪·狸（`me`，对方的效果）、永火守护者（`me`、`noHand`）、神树的守护兽-牙王（`me`、`notMain2`）、
森之圣兽 羊驼驯鹿（`pos`）、暗之侯爵 彼列（`others`）、翡翠骑士（`pos`、`maxAtk`） -/
structure Shield where
  f : MonsterFilter := {}
  other : Bool := false
  ward : Ward := { battle := true }
  me : Bool := false
  others : Bool := false
  pos : Option Position := none
  noHand : Bool := false
  notMain2 : Bool := false
  maxAtk : Option Nat := none
  special : Bool := false
  /-- 这些条件都满足的时候才有（`FluxWhen.holds`；「被影响的怪兽」是有这个效果的怪兽自己）。十字剑猎手（自己场上还有
  别的昆虫族怪兽）、永火矮人（自己没有手卡）、九尾狐（这张卡是从墓地特殊召唤的） -/
  whens : List FluxWhen := []
  deriving Repr, DecidableEq

/-- 「对方不能选择……作为攻击对象」（`MonsterSpec.screen`，`State.screened`）：这只怪兽表侧表示在场上时，它的控制者的
对方宣言攻击时不能选择这些怪兽作为攻击对象（`f` 的一方不看，都是这只怪兽的控制者自己场上的怪兽；只有机甲狙击兵双方场上的
都管）。它们还是算场上的怪兽：
对方场上有怪兽的话，不能直接攻击的怪兽还是不能直接攻击，所有怪兽都不能被选择的话就不能攻击。
只在宣言攻击时看：之后条件变了，攻击照样继续（ygopro 的 `EFFECT_CANNOT_SELECT_BATTLE_TARGET`、
`EFFECT_CANNOT_BE_BATTLE_TARGET` 只在 `field::get_attack_target` 选攻击对象时看，`confirm_attack_target` 不看） -/
inductive Screen where
  /-- 「对方不能选择这张卡以外的满足 `f` 的怪兽作为攻击对象」（`atk`：只在这张卡攻击表示的时候。文色龙）。石龙（表侧表示的龙族）、魔术女武神（魔法师族）、
  冲锋陷阵的队长、伤痕战士（战士族）、水精鳞-深渊肺鱼兵（水属性）、积木蜘蛛（昆虫族）、夜蔷薇之骑士（植物族；它自己是
  战士族，有没有「这张卡以外的」一样）。只写「怪兽」的是 `{ faceDown := true }`（里侧表示的也算） -/
  | others (f : MonsterFilter) (atk : Bool := false)
  /-- 「自己场上有这张卡以外的满足 `f` 的怪兽存在的场合，对方不能选择这张卡作为攻击对象」。指挥骑士
  （`{ faceDown := true }`：任何怪兽，里侧表示的也算，ygopro `Duel.GetFieldGroupCount`） -/
  | self (f : MonsterFilter)
  /-- 「对方不能选择这张卡的同名怪兽以外的满足 `f` 的怪兽作为攻击对象」：有 2 只的话都能被选择。暗之侯爵 彼列、
  幻变骚灵·延迟菲芬尼拉（「幻变骚灵」怪兽）。
  `both`：双方场上的都不能选择（ygopro 的 `SetTargetRange(LOCATION_MZONE,LOCATION_MZONE)`）：机甲狙击兵 -/
  | unlike (f : MonsterFilter) (both : Bool := false)
  /-- 「自己场上有里侧守备表示的怪兽存在的场合，不能选择这张卡作为攻击对象」。墓穴食人魔 -/
  | hidden
  /-- 「只要场上有……（`k`），对方不能选择这张卡作为攻击对象」：真文色龙（对方场上有魔法·陷阱卡）；没有条件的是
  `{ count := 0 }`：真次世代风筝 -/
  | cond (k : Control)
  /-- 「对方不能选择满足 `f` 的怪兽作为攻击对象」，这张卡自己也满足的话也算；`down`：只管里侧守备表示的怪兽。女王亲卫队
  （「魅惑的女王」怪兽）、斯芬克斯 海尔拉克（里侧守备表示的怪兽） -/
  | group (f : MonsterFilter) (down : Bool := false)
  deriving Repr, DecidableEq

/-- 「……的场合，这张卡可以直接攻击」的条件（`MonsterSpec.directIf`，`State.directCond`）。ygopro 的脚本都是这张卡自己的
`EFFECT_DIRECT_ATTACK`，`SetCondition` 是下面的条件；宣言攻击时看，战斗步骤里条件不满足了的话要
重新选择攻击对象（`State.replay`；ygopro 的 `confirm_attack_target` 重新算 `direct_attackable`） -/
inductive DirectCond where
  /-- 对方场上的怪兽都是守备表示（里侧守备表示也算）。暗影杀手（`not IsExistingMatchingCard(Card.IsAttackPos,…)`）。
  `only` 的话对方的魔法与陷阱区也要没有卡（「对方场上只有守备表示的怪兽」）：火箭弹跳手
  （`GetFieldGroupCount(tp,0,LOCATION_SZONE)==0`）。暗黑恐兽的文本一样，ygopro 的脚本却不看魔法与陷阱区，没有收录 -/
  | foeDefense (only : Bool)
  /-- 对方场上只有表侧表示、攻击力 `n` 以上的怪兽，魔法与陷阱区没有卡（场地区域、灵摆区也算）。钢钻龙 -/
  | foeStrong (n : Nat)
  /-- 对方场上的怪兽都是表侧表示、攻击力比这张卡高。电子化芭蕾裙 -/
  | foeHigher
  /-- 自己场上表侧表示的怪兽都是 `n` 星以下（没有等级的超量怪兽、连接怪兽不算；里侧表示的怪兽不看）。冰结界的水影 -/
  | ownLevel (n : Nat)
  /-- 自己没有手卡。永火弓手 -/
  | noHand
  /-- 自己的魔法与陷阱区有盖放的卡（场地区域的不算，ygopro `c:GetSequence()~=5`）。元素英雄 水手侠 -/
  | ownSet
  /-- 自己场上没有别的怪兽（里侧表示的也算）。No.28 巨神蛾 -/
  | alone
  /-- 对方的魔法与陷阱区没有卡（场地区域的不算，ygopro `c:GetSequence()<5`）。音速射手 -/
  | foeBare
  deriving Repr, DecidableEq

/-- 「这张卡不能直接攻击」（`MonsterSpec.noDirect`，`Monster.directBarred`）。ygopro 的脚本都是这张卡自己的
`EFFECT_CANNOT_DIRECT_ATTACK`：对方场上没有怪兽、写着可以直接攻击也不行 -/
inductive NoDirect where
  /-- 总是。暗黑英雄 尸魔侠 -/
  | always
  /-- 没有超量素材的时候（`e:GetHandler():GetOverlayCount()==0`）。No.17 海恶龙 -/
  | bare
  deriving Repr, DecidableEq

/-- 「只在伤害步骤内」攻击力变化的场合（`BattleMod.when`，见 `State.battleMod`）。ygopro 的脚本都是这张卡自己的
`EFFECT_UPDATE_ATTACK`，条件是 `ph==PHASE_DAMAGE or ph==PHASE_DAMAGE_CAL` 再加上下面的条件 -/
inductive BattleWhen where
  /-- 这张卡攻击的场合，直接攻击也算（`Duel.GetAttacker()==e:GetHandler()`）。冲刺战士 -/
  | attacks
  /-- 这张卡攻击对方怪兽的场合（再加上 `Duel.GetAttackTarget()~=nil`）。凤王兽 铠楼罗、蒸汽机人、暗黑迅猛龙 -/
  | attacksMonster
  /-- 这张卡直接攻击的场合（`Duel.GetAttackTarget()==nil`）。电子化明星 -/
  | direct
  /-- 这张卡被对方怪兽攻击的场合（`e:GetHandler()==Duel.GetAttackTarget()`）。蒸汽机人、暗黑迅猛龙（攻击力下降） -/
  | attacked
  /-- 这张卡和这些属性的表侧表示怪兽战斗的场合（攻击和被攻击都算；`bc:IsFaceup() and bc:IsAttribute(...)`）。
  月之女战士、太阳之战士、正义盟军 雷剑兵 -/
  | battlesAttr (attrs : List Attribute)
  /-- 这张卡和通常怪兽以外的怪兽战斗的场合（`not bc:IsType(TYPE_NORMAL)`，里侧表示的也看；衍生物是通常怪兽）。人狮兽 -/
  | battlesNonNormal
  /-- 这张卡和额外怪兽区的怪兽战斗的场合（`bc:GetSequence()>=5`）。复王龙EX -/
  | battlesEmz
  /-- 这张卡攻击这些属性的表侧表示怪兽的场合。空中的昆虫兵（风属性） -/
  | attacksAttr (attrs : List Attribute)
  /-- 这张卡攻击守备表示怪兽的场合（`Duel.GetAttackTarget():IsDefensePos()`，里侧守备表示的也算）。黑羽-兵翼鸦 -/
  | attacksDefense
  /-- 这张卡和对方怪兽战斗的伤害计算时（`Duel.GetCurrentPhase()==PHASE_DAMAGE_CAL and c:GetBattleTarget()`）。幻影之骑士 -/
  | calc
  deriving Repr, DecidableEq

/-- 怪兽自己的「只在伤害步骤内」的攻击力变化（`MonsterSpec.inBattle`）：`when` 的场合攻击力上升 `atkUp`、
下降 `atkDown`，守备力上升 `defUp`（复王龙EX「攻击力·守备力上升 800」） -/
structure BattleMod where
  when : BattleWhen
  atkUp : Nat := 0
  atkDown : Nat := 0
  defUp : Nat := 0
  /-- 攻击力再上升和它战斗的对方怪兽的原本攻击力数值（`State.origAtkOf`）。幻影之骑士 -/
  foe : Bool := false
  deriving Repr, DecidableEq

/-- 魔法陷阱卡从场上送去墓地时诱发的效果（`Card.leaveFx`；除外不算，见 `Card.leaveFires`）。
在墓地里由送去墓地时控制它的一方发动，和怪兽的诱发效果一样排队（`State.pending`）；是魔法陷阱卡的效果
（`Pend.spellFx`、`Link.spellFx`），不是怪兽的效果，也不是卡的发动。只收录「……时：」的必发效果和
「……场合：可以……」的选发效果（都不会错过时点）。
连锁上的卡也算场上的卡（ygopro 里发动的魔法陷阱卡在魔法与陷阱区）：结算完送去墓地（装备魔法结算时对象不在了，
`State.finishLink`）也诱发；发动被无效的卡不当作在场上的卡，被破坏也不诱发（`State.skipLink`；ygopro 里
`STATUS_ACTIVATE_DISABLED` 的卡移动时 `previous.location` 是 0）。
`destroyed`：只有被破坏时（ygopro 的 `IsReason(REASON_DESTROY)`；装备的怪兽离场、变成里侧表示时装备卡被规则破坏
也算，结算完送去墓地、场地魔法被新的场地魔法替换不算）。古代的机械战车。
`faceUp`：只有表侧表示的这张卡（ygopro 的 `IsPreviousPosition(POS_FACEUP)`：盖放着被破坏的不算）。大日素材。
`byFx`：只有被效果破坏时（ygopro 的 `bit.band(r,0x41)==0x41`；装备的怪兽离场时被规则破坏的不算）。极星宝 德罗普尼尔。
`worn`：只有装备着怪兽、不是因为装备的怪兽离场而被破坏时（ygopro 的 `GetPreviousEquipTarget()`、
`not c:IsReason(REASON_LOST_TARGET)`；连锁上的卡还没有装备，不算）。蝶之短剑-回音。
「把这张卡加入手卡（放回卡组最上面）」是 `Graves.own`。
都没有的：黑项链（给与 500 伤害）、风魔手里剑、魔术咒文书（ygopro 的 `IsPreviousLocation(LOCATION_ONFIELD)`） -/
structure LeaveFx where
  effect : TrigEffect
  /-- 「可以」发动（选发效果） -/
  optional : Bool := false
  destroyed : Bool := false
  faceUp : Bool := false
  /-- 接着处理的效果（`Follow`）。水舞台装置 -/
  follow : Option Follow := none
  byFx : Bool := false
  worn : Bool := false
  /-- 「……时：可以……」，会错过时点（`Pend.canMiss`；ygopro 里没有 `EFFECT_FLAG_DELAY` 的选发效果）。恶魔之吻、光之角 -/
  canMiss : Bool := false
  /-- 「这个卡名的这个效果 1 回合只能使用 1 次」（`Pend.mark`）。星际仙踪-光线剑 -/
  nameOnce : Bool := false
  /-- 发动的代价（`Pend.cost`）。恶魔之吻（支付 500 基本分）、恶魔之斧（解放 1 只怪兽） -/
  cost : IgnCost := .none
  deriving Repr, DecidableEq

/-- 发动一次用掉多少 `Player.effectsLeft`（`Pend.units`） -/
def LeaveFx.units (f : LeaveFx) : Nat := f.effect.units + Follow.unitsOf f.follow + (!f.cost.free).toNat

/-- 特殊召唤怪兽、和它同生共死的卡（`SetCard.binds`：活死人的呼声这样的永续陷阱、过早的埋葬这样的装备魔法）
和那只怪兽怎么连着（`Card.bond`；发动时装备的装备魔法也可以有：`Bond.banish`，爆炎穿击。默认是活死人的呼声：这张卡以任何方式离场，那只怪兽被破坏，
效果被无效的话不破坏；那只怪兽被破坏时这张卡破坏，以别的方式离场的话这张卡不连着怪兽留在场上）。
ygopro 里都是这张卡的 `EVENT_LEAVE_FIELD` 永续效果（这张卡离场）和 `EVENT_LEAVE_FIELD` 的场上永续效果
（那只怪兽离场） -/
structure Bond where
  /-- 只在这张卡被破坏时（被除外、回到手卡不算）那只怪兽才离场（ygopro 的 `c:IsReason(REASON_DESTROY)`；
  装备的怪兽变成里侧表示时装备卡被规则破坏也算）。过早的埋葬、再融合、契约履行 -/
  destroyed : Bool := false
  /-- 那只怪兽被除外，不是被破坏。再融合、契约履行；暗次元之解放（「破坏并除外」：ygopro 的
  `Duel.Destroy(tc, REASON_EFFECT, LOCATION_REMOVED)`，模型里没有「被效果破坏时」的区别，一样直接除外） -/
  banish : Bool := false
  /-- 效果被无效的这张卡离场时，那只怪兽也离场（ygopro：脚本没有活死人的呼声那样在 `EVENT_LEAVE_FIELD_P`
  记下离场之前是不是无效，离场之后这张卡已经不是无效的了）。苏生之魂、正统的血统、天使升降术；
  以除外的怪兽为对象的奇迹之光临、化石岩之解放、暗次元之解放、异次元复活 -/
  always : Bool := false
  /-- 「那只怪兽离场时，这张卡破坏」：那只怪兽以任何方式离场（被除外、回到手卡、被解放、作为素材也算），
  这张卡都破坏（ygopro 的条件没有 `IsReason(REASON_DESTROY)`；效果被无效的话照样不破坏）。正统的血统、天使升降术 -/
  strict : Bool := false
  /-- 只是装备给特殊召唤的那只怪兽，这张卡离场时怪兽留在场上（没有写「这张卡离场时……」）。秘旋谍装备-大红跑车 -/
  loose : Bool := false
  deriving Repr, DecidableEq

/-- 怪兽的持续效果「对方不能发动……」（`MonsterSpec.hold`，`State.monGag`）：这张卡表侧表示在场上（召唤之际的还不算）、
写着的条件都成立的时候，它的控制者的对方不能发动 `what` 里的卡和效果 -/
structure Hold where
  what : Gag
  /-- 「这张卡攻击的场合」：这张卡是最后宣言攻击的怪兽（`State.lastAttacker`；和古代的机械巨人的
  `MonsterSpec.noSTOnAttack` 一样，伤害步骤之后、下一次攻击宣言之前也算）。永火兽 -/
  attacks : Bool := false
  /-- 「这张卡进行战斗的场合」：这张卡是最后宣言的那次攻击里攻击的怪兽或者攻击对象（`State.fought`）。
  宝石骑士·橙黄晶、幻层守护者 阿玛迪斯 -/
  battles : Bool := false
  /-- 「自己手卡是 0 张的场合」。机械猎犬、永火兽 -/
  noHand : Bool := false
  /-- 「战斗阶段中」。古代的机械混沌巨人 -/
  inBattle : Bool := false
  /-- 「把……怪兽解放作上级召唤的这张卡」：解放的怪兽里有满足条件的（`Monster.proven`）。自然竹笋（「自然」怪兽） -/
  raised : Option CardFilter := none
  deriving Repr, DecidableEq

/-- 怪兽从场上送去墓地的原因（`TrigEvent.toGrave`，ygopro 的 `REASON_*`） -/
inductive Gone where
  /-- 被战斗破坏（`REASON_BATTLE`） -/
  | battle
  /-- 被卡的效果破坏（`REASON_EFFECT`） -/
  | effect
  /-- 被规则破坏：得到控制权的怪兽放不下（`REASON_RULE`；`Monster.byRule`） -/
  | rule
  /-- 被解放（`REASON_RELEASE`）：为上级召唤、仪式召唤，作为代价 -/
  | released
  /-- 作为同调、连接、融合素材（`REASON_MATERIAL`） -/
  | material
  /-- 作为代价除外（星际仙踪-稻草人）：不送去墓地，什么「送去墓地时」的效果都不诱发 -/
  | exiled
  /-- 被送去墓地：不是破坏，也不是解放（只有 `REASON_COST`、`REASON_EFFECT`、`REASON_RULE`、`REASON_SPSUMMON`）。
  作为代价（马骨的对价）、因为效果（即神佛）、按规则（地磅计量） -/
  | sent
  deriving Repr, DecidableEq

/-- 送去墓地（离场、除外）的卡原来在哪里（`Fell`、`Burial`；ygopro 的 `IsPreviousLocation`） -/
inductive Origin where
  /-- 怪兽区（`LOCATION_MZONE`） -/
  | field
  | hand
  | deck
  /-- 超量素材（`LOCATION_OVERLAY`）：为发动效果取除的，超量怪兽离场时下面的 -/
  | mats
  /-- 墓地（从墓地除外的卡） -/
  | grave
  /-- 魔法与陷阱区（从那里除外的卡） -/
  | zone
  /-- 额外卡组（从那里除外的卡） -/
  | extra
  deriving Repr, DecidableEq

/-- 「这张卡被……送去墓地的场合」（`Burial.how`，`BuryHow.ok`）：因为什么 -/
inductive BuryHow where
  /-- 怎么送去的都算：代价、素材、效果、战斗破坏……。传说的白石、守墓的召唤师 -/
  | any
  /-- 因为卡的效果（ygopro 的 `REASON_EFFECT`）：被效果破坏、送去墓地、丢弃、作为融合素材、为仪式召唤解放。影依兽。
  `battle` 的话被战斗破坏也算（诡计恶魔） -/
  | effect (battle : Bool := false)
  /-- 因为对方的卡的效果。灾厄之像、走溜溜天狗。`battle` 的话被对方怪兽战斗破坏也算（ygopro 的 `rp==1-tp`：红姬 知流姬） -/
  | foe (battle : Bool := false)
  /-- 被破坏。暖虫、科技属 强力角斗士 -/
  | broken
  /-- 被战斗破坏（`battle`）、被卡的效果破坏（`effect`）；`foe` 的话效果要是对方的。娱乐伙伴 返回狸（战斗），
  银色零件（战斗、效果），电气半黄赤蜻（对方的卡：战斗、对方的效果），阴魔罗鬼（对方的效果） -/
  | broke (battle effect : Bool) (foe : Bool := false)
  /-- 「战斗破坏以外」：不是被战斗破坏送去的（ygopro 的 `REASON_BATTLE`）；代价、素材、解放都算。薰风隼 -/
  | offBattle
  /-- 被解放（`REASON_RELEASE`）。电子化天使-弁天-、九蛇孔雀。`byEffect` 的话要被效果解放（为仪式召唤解放、「把……解放」的
  效果；作为代价、为上级召唤解放的不算）：影灵衣大魔道士 -/
  | released (byEffect : Bool := false)
  /-- 作为召唤的素材（`hows` 里的方法：融合、同调、连接），召唤的怪兽满足 `f`：召唤成功时诱发，不是送去墓地的时候（ygopro 的
  `EVENT_BE_MATERIAL`；`Fell.cause` 是 `Cause.made`）。`TrigWhen.material` 只看场上的素材，这个手卡、卡组的素材也算。
  毛绒动物·猫（融合）、调皮宝贝·火灯娃（「调皮宝贝」怪兽的融合、连接）、郁郁妖@火灵天星（电子界族的连接） -/
  | used (hows : List MatFor) (f : CardFilter)
  /-- 为发动满足 `f` 的怪兽的效果送去墓地：作为代价丢弃、解放、取除、从卡组送去（ygopro：`IsReason(REASON_COST)`、
  `re:IsActivated()`、`re:IsActiveType(TYPE_MONSTER)`；`Fell.cause` 是 `Cause.fee`）。海皇的龙骑队（水属性） -/
  | fee (f : CardFilter)
  /-- 为发动超量怪兽的效果取除。三段腹骑士 -/
  | detached
  /-- 从手卡丢弃去墓地（和 `TrigWhen.discarded` 一样，不看 `Burial.from`，`Card.discardFires`）：`byEffect` 的话要被效果丢弃，
  `byOpp` 的话要被对方的效果丢弃。暗黑界的尖兵 贝基（效果），魔轰神 路里、水精鳞-深渊昆德 -/
  | discarded (byEffect byOpp : Bool)
  deriving Repr, DecidableEq

/-- 场上的卡看的「怪兽召唤时」（`FieldWhen.summon`、`SumWatch.sees`）：什么样的召唤、召唤的怪兽里有没有满足 `f` 的 -/
structure SumWatch where
  /-- 通常召唤（再度召唤也算） -/
  normal : Bool := false
  /-- 反转召唤 -/
  flip : Bool := false
  /-- 特殊召唤 -/
  special : Bool := true
  /-- 召唤的怪兽里有满足 `f` 的（`MonsterFilter.side` 从这张卡的控制者看是谁场上的）。电子召唤爆破器（机械族）、
  不死式冥界炮（自己场上的不死族）、盟军·次世代轰击兵（自己场上的同属性怪兽） -/
  f : MonsterFilter := {}
  /-- 只算这几种特殊召唤（空的话哪一种都算）。共有精神世界（同调召唤）、银河波动（超量召唤） -/
  hows : List SpHow := []
  /-- 从手卡特殊召唤的。一点着地 -/
  fromHand : Bool := false
  /-- 从这张卡的控制者的墓地特殊召唤的。生还的宝札 -/
  fromGrave : Bool := false
  /-- 从卡组特殊召唤的（哪一方的卡组都可以）。斯巴达咒术师 -/
  fromDeck : Bool := false
  /-- 只召唤了 1 只。一点着地、科技属 超图书馆员 -/
  single : Bool := false
  /-- 场上还有别的表侧表示的同种类（仪式、融合、同调、超量）的怪兽。光之继承 -/
  twin : Bool := false
  /-- 至少解放这么多只怪兽的上级召唤（不是 0 的话上级召唤的盖放也算）。冥界的宝札（2 只） -/
  tributes : Nat := 0
  /-- 对方进行的召唤（看是谁召唤的，不看召唤到谁的场上；ygopro 的 `IsSummonPlayer(1-tp)`）。垃圾睡眠、
  自然守护者 -/
  foe : Bool := false
  /-- 自己进行的召唤（ygopro 的 `ep==tp`、`IsSummonPlayer(tp)`）。娱乐伙伴 帮助公主 -/
  own : Bool := false
  /-- 盖放怪兽也算（和 `normal` 一起：「通常召唤·盖放」；`f.faceDown` 要是真）。自然甜菜菊 -/
  set : Bool := false
  /-- 从这里特殊召唤的（`Monster.sp`；哪一方的都可以）。暗黑烈焰龙（墓地） -/
  born : Option Birth := none
  /-- 满足 `f` 的至少同时有这么多只。文具电子人001（2 只以上的机械族怪兽同时特殊召唤） -/
  least : Nat := 1
  deriving Repr, DecidableEq

/-- 「怪兽被破坏时」「怪兽送去墓地时」看的是哪一种离场（`LossWatch.how`、`LossHow.ok`） -/
inductive LossHow where
  /-- 怎么离场的都算。巨大土瓶草、次世代太阳能人（和 `LossWatch.grave` 一起：「从场上送去墓地」） -/
  | any
  /-- 被破坏。动真格的熊猫、补给部队 -/
  | destroyed
  /-- 被战斗破坏。X-剑士 阿克塞尔、追缉巡逻机、生化猎鹰 -/
  | battle
  /-- 被卡的效果破坏（谁的卡都可以）。炎王兽 麒麟、森之番人 绿狒狒 -/
  | effect
  /-- 被对方的卡的效果破坏（`battle` 为真的话，被战斗破坏也算）。连锁诱爆、电脑网恢复（战斗也算） -/
  | byFoe (battle : Bool)
  /-- 被对方的卡的效果破坏，或者作为对方怪兽的攻击对象被战斗破坏（自己的怪兽攻击而被破坏的不算）。鬼计亡灵 -/
  | struck
  deriving Repr, DecidableEq

/-- 场上的卡看的「怪兽被破坏时」「怪兽从场上送去墓地时」（`FieldWhen.lost`、`LossWatch.sees`） -/
structure LossWatch where
  /-- 离场的怪兽里有满足 `f` 的：离场之前的样子（`MonsterFilter.side` 从这张卡的控制者看是谁场上的，
  `faceDown` 为真的话里侧表示的也算） -/
  f : MonsterFilter := {}
  how : LossHow := .destroyed
  /-- 送去了墓地（衍生物、灵摆怪兽、除外的不算；等级看卡上写的）。X-剑士 阿克塞尔 -/
  grave : Bool := false
  /-- 送去的是这张卡的控制者的墓地（得到了控制权的对方的怪兽不算）。逆火 -/
  home : Bool := false
  deriving Repr, DecidableEq

/-- **别的卡看的「卡被送去墓地时」「卡被除外时」**（`FieldWhen.sent`、`SentWatch.sees`）：怪兽从哪里送去墓地的都算，
魔法陷阱卡只有从手卡、卡组送去的算（从场上送去墓地、处理完之后送去墓地的不在 `Happening.fell` 里，导入器不收这样的卡） -/
structure SentWatch where
  /-- 那些卡里有满足 `f` 的（卡上写的样子，`CardFilter.sort`）。守护龙 加尔米德（通常怪兽）、转生炎兽 羚羊（「转生炎兽」怪兽） -/
  f : CardFilter := {}
  /-- 从这些地方来的（空的话哪里都算）。圣座天嗣 坐天使（手卡、场上）、麻痹链（卡组）、幻影骑士团 破洞鳞甲（墓地） -/
  «from» : List Origin := []
  /-- 因为什么。麻痹链（卡的效果）、尼罗河的恩惠（对方的效果） -/
  how : BuryHow := .any
  /-- 是被除外，不是送去墓地。魊影之兆 伊克西普、魂吸收 -/
  ban : Bool := false
  /-- 除外的话要是表侧表示（强欲而贪欲之壶从卡组里侧表示除外的不算）。魊影之兆 伊克西普 -/
  shown : Bool := false
  /-- 是谁的墓地（谁的卡，持有者）：`some .mine` 是看的这张卡的控制者。守护龙 加尔米德（自己）、卖棺者（对方） -/
  whose : Option Side := none
  /-- 之前由谁控制（从谁的场上、手卡）。圣座天嗣 坐天使（自己） -/
  held : Option Side := none
  /-- 从手卡丢弃的（效果把手卡送去墓地的话不算：手札断杀）。尼罗河的恩惠 -/
  toss : Bool := false
  /-- 每有 1 张满足的卡：回复的数值乘以张数（`TrigEffect.times`）。魂吸收 -/
  each : Bool := false
  deriving Repr, DecidableEq

/-- 装备卡看装备的怪兽的战斗（`FieldWhen.worn`、`WornWhen.sees`） -/
inductive WornWhen where
  /-- 装备的怪兽（在自己场上）给与对方战斗伤害。达古拉之剑、灵灭独钴杵 -/
  | hits
  /-- 装备的怪兽（`own` 为真的话要在自己场上）战斗破坏怪兽送去墓地，它自己还在场上。
  破坏抽卡（`own`：「战斗破坏对方怪兽」）、废品坠击、新宇之力 -/
  | slays (own : Bool := false)
  deriving Repr, DecidableEq

/-- 场上的卡的诱发效果的时点：魔法陷阱卡的（`FieldTrig.when`）、怪兽的（`Watch.when`；`FieldWhen.sees`） -/
inductive FieldWhen where
  /-- 怪兽召唤成功（`SumWatch`） -/
  | summon (w : SumWatch)
  /-- 自己的满足 `f` 的怪兽给与对方战斗伤害。猛毒之牙（兽族）、电气治疗（雷族）、僵尸拦路贼 -/
  | damage (f : MonsterFilter)
  /-- 自己的满足 `f` 的怪兽战斗破坏对方怪兽送去墓地（自己的怪兽还在场上）。野生的咆哮、弱者的意志（2 星以下） -/
  | kill (f : MonsterFilter)
  /-- 自己的满足 `f` 的怪兽进行战斗的伤害计算后。魔偶甜点圆舞（「魔偶甜点」怪兽） -/
  | fought (f : MonsterFilter)
  /-- 自己的满足 `f` 的怪兽攻击宣言，或者被选为攻击对象（`both` 为真的话，直接攻击不算：「自己的怪兽和对方怪兽之间的
  攻击宣言时」）。增援部队（战士族）；V形蛇T301（`both`） -/
  | attack (f : MonsterFilter) (both : Bool := false)
  /-- 对方怪兽攻击宣言（`direct` 为真的话只看直接攻击；`any` 为真的话自己的怪兽攻击也算；`came`：攻击的怪兽是怎么出场的；
  `f`：攻击的怪兽要满足的条件）。拦截恶魔、美西螈绅士；No.39 希望皇 霍普（`any`）；幻变骚灵·拖拽山妪（特殊召唤的怪兽）；
  幻想之黑魔导师（`any`，魔法师族通常怪兽）。`aim`：`direct` 为真的话，攻击对象满足它的攻击也算（鬼计南瓜灯：自己场上的
  「鬼计」怪兽被选择为攻击对象） -/
  | foeAttack (direct : Bool := false) (any : Bool := false) (came : Came := .any) (f : Option MonsterFilter := none)
    (aim : Option MonsterFilter := none)
  /-- 自己的满足 `f` 的怪兽攻击宣言（被攻击的不算）。`down` 为真的话，要是向守备表示怪兽（里侧的也算）的攻击宣言；
  `other` 为真的话，不看这张卡自己的攻击宣言（`FieldWhen.own`）。驱动勇士（电子界族）、枪兵恶魔（`down`）、
  机皇兵 神智一型（「机皇」怪兽，`down`、`other`） -/
  | declares (f : MonsterFilter) (down : Bool := false) (other : Bool := false)
  /-- 「这张卡攻击宣言时」（`direct`：`some true` 只看直接攻击，`some false` 只看对怪兽的攻击）：只看这只怪兽自己
  （`FieldWhen.own`）。勇气机关车 勇敢噗噗 -/
  | attacks (direct : Option Bool := none)
  /-- 自己的满足 `f` 的怪兽被对方怪兽选择为攻击对象时（攻击宣言时，重新选择了攻击对象时；`FieldWhen.own`）。`self`：
  `some true` 是「这张卡被选择为攻击对象时」（暗黑剑龙、恶忍），`some false` 是这张卡以外的怪兽（死体守卫者），
  `none` 是哪只都可以，包括这张卡自己（发条骑士） -/
  | targeted (f : MonsterFilter := {}) (self : Option Bool := some true)
  /-- 自己受到战斗伤害（攻击的、被攻击的是谁的怪兽都可以）。燃烧拳击手 脱险拳手。`self` 不是 `none` 的话只看这张卡进行的
  战斗（`FieldWhen.fights`）：No.54 反骨斗士 狮心；`some true` 时这张卡还不能被那次战斗破坏：拒绝棉羊 -/
  | hurt (self : Option Bool := none)
  /-- 怪兽被破坏、从场上送去墓地（`LossWatch`） -/
  | lost (w : LossWatch)
  /-- 自己场上的表侧表示怪兽变成了里侧表示；`alone`：「自己场上没有表侧表示怪兽存在的场合」，诱发的时候、发动的时候都要
  （`FieldWhen.now`）。地中族邪界兽 -/
  | hid (alone : Bool := false)
  /-- 卡被送去墓地、被除外（`SentWatch`）：从手卡、卡组、超量素材来的也算 -/
  | sent (w : SentWatch)
  /-- 装备卡装备的怪兽的战斗（`WornWhen`；`SetCard.sees`） -/
  | worn (w : WornWhen)
  deriving Repr, DecidableEq

/-- 看「卡被送去墓地时」「卡被除外时」的时点（`FieldWhen.sent`）吗 -/
def FieldWhen.isSent : FieldWhen → Bool
  | .sent _ => true
  | _ => false

/-- 怪兽在场上看别的卡的诱发效果（`MonsterSpec.watch`）：表侧表示在场上的时候发生了满足 `when` 的事（`State.notice`）的话诱发。
「这张卡攻击宣言时」「这张卡被选择为攻击对象时」的效果也是（`FieldWhen.attacks`、`FieldWhen.targeted`）；
这张卡自己的召唤、离场时诱发的效果是 `MonsterSpec.trigger`；一只怪兽有两个这样的效果的话（忍者头领 半藏），另一个写在这里（`me`）。
发动的时候这张卡还要表侧表示在场上（`State.watchGone`）；结算时不看，除非 `stays`、`attack` -/
structure Watch where
  «when» : FieldWhen
  effect : TrigEffect
  /-- 「可以……」。不是 `damage` 的话伤害步骤里不诱发 -/
  optional : Bool := false
  /-- 「……时，可以……」，会错过时点（`Pend.canMiss`；ygopro 里没有 `EFFECT_FLAG_DELAY` 的选发效果）。自然蚂蚁颚 -/
  canMiss : Bool := false
  /-- 这张卡的这个效果 1 回合 1 次。盟军·次世代轰击兵 -/
  once : Bool := false
  /-- 「这个卡名的这个效果 1 回合只能使用 1 次」 -/
  nameOnce : Bool := false
  /-- 「这个效果在这张卡在场上表侧表示存在的场合进行发动和处理」：结算时也要表侧表示在场上。科技属 超图书馆员 -/
  stays : Bool := false
  /-- 诱发的时候、结算的时候这张卡都要是攻击表示。拦截恶魔 -/
  attack : Bool := false
  /-- 诱发的时候这张卡要是攻击表示（结算的时候不看）。恶忍 -/
  ready : Bool := false
  /-- 选发效果在伤害步骤里也能发动（ygopro 的 `EFFECT_FLAG_DAMAGE_STEP`，或者是战斗的时点）。生化猎鹰 -/
  damage : Bool := false
  /-- 「那之后，攻击对象转移为（特殊召唤的）那只怪兽」（`Lure`）。诱饵龙、巧克力魔术少女、工作列车 红色信号 -/
  lure : Option Lure := none
  /-- 只看这张卡自己的召唤、战斗（`Happening.about`）；不是的话看不到自己的召唤（「这张卡以外的怪兽」，`Happening.fresh`）。
  忍者头领 半藏（「这张卡反转召唤·特殊召唤成功时」）、红莲共鸣者、神影依·拿非利 -/
  me : Bool := false
  /-- 发动的代价（`Pend.cost`）。天眼通（支付 800 基本分）、驱动勇士（丢弃 1 只怪兽）、连接栗子球（解放这张卡）、
  No.39 希望皇 霍普·源望（取除 1 个超量素材） -/
  cost : IgnCost := .none
  /-- 接着处理的效果（`Pend.follow`）。自然蝴蝶、花札卫-桐- -/
  follow : Option Follow := none
  /-- 诱发的时候、发动的时候要成立的条件（`State.trigCond`、`Pend.cond`）。守墓的暗杀者（「王家长眠之谷」在场上）、
  漆黑之朱姆沃尔特（攻击对象的攻击力比这张卡高） -/
  cond : TrigCond := .free
  /-- 「这个卡名的效果 1 回合只能有 1 次使用其中任意 1 个」（要有 `nameOnce`）：和另一个诱发效果记在一起（`Pend.mark`）。
  锋利小鬼·链子 -/
  share : Bool := false
  deriving Repr, DecidableEq

/-- 诱发、发动一次用掉多少 `Player.effectsLeft`：诱发 1 次（`State.noticeOne`），发动和 `Pend.units` 一样：`TrigEffect.units` 次，
后半句要再选一次卡的、有代价的各再加 1 次 -/
def Watch.units (w : Watch) : Nat := 1 + (w.effect.units + Follow.unitsOf w.follow + (!w.cost.free).toNat)

/-- 墓地发动的效果：「把墓地的这张卡除外才能发动」（`Action.activateGrave`，`State.activateGrave`）。
时点 `trigger` 是 `Trigger.main` 的是起动效果：自己的主要阶段、开放状态下发动，咒文速度 1（马头鬼、银河旋风、月华香）；
`Trigger.free` 的是诱发即时效果：咒文速度 2，和速攻魔法一样的时点（技能继承）。
`cost` 是把这张卡除外以外的代价（月华香：丢弃 1 张手卡；星杯的妖精 莉丝：从手卡、场上选 1 只怪兽送去墓地；`Cost.graveOk`）；
除外墓地别的卡的（熔岩炎湖畔的淑女）只在没有连锁的时候能发动（`State.graveCond`：都是起动效果）。
`notFresh`：「这张卡送去墓地的回合不能发动」（只有这回合开始时就在墓地里的卡能发动，`Card.old`；ygopro 的 `aux.exccon`）；
`once`：「这个卡名的这个效果 1 回合只能使用 1 次」（按发动的一方和卡名记，`State.used`）；
`myTurn`：「自己回合」才能发动（技能继承）；`oppTurn`：「对方回合」才能发动（阻碍番茄）；
`ifGrave`：自己墓地有这张卡以外满足条件的怪兽的场合才能发动（急袭猛禽-战备；支付代价之前看）；
`send`：代价 `cost` 是「从手卡送去墓地」，不是「丢弃」（和 `Card.sendCost` 一样；武神器-冲津）；
`cond`：发动的条件（发动的一方看来，`State.graveCond`；支付代价之前看，效果处理时不看）。武神器-丛云（自己场上有兽战士族
「武神」怪兽）、英豪使者（自己基本分 500 以下）、休眠龙（自己场上没有连接怪兽）；
`stay`：这张卡不除外，留在墓地，代价是别的（`cost`）。纹章兽 阿伯康韦龙（除外另一张同名卡）；
`home`：代价是这张卡回到卡组（最下面，和别的「回到卡组洗切」一样），不是除外。遗式的仪水镜；
`me`：效果处理的就是这张卡自己，不用选对象（和 `stay` 一起，`State.graveRef`；把这张卡特殊召唤的话动作里写放到哪一格：
连接栗子球）。神剑-凤凰剑、宝石骑士融合、
魔轰神 库沙诺（把这张卡加入手卡：`Effect.recover`）、炼装融合（洗回卡组，那之后抽 1 张：`Effect.graves`）；
`share`：「这个卡名的效果 1 回合只能有 1 次使用其中任意 1 个」：用了以后这回合这个卡名的卡也不能发动
（`Player.locked`，和 `Card.once` 一起）。妖怪筑巢的祠堂；
`apart`：「这个卡名的各效果 1 回合各能使用 1 次」的魔法·陷阱卡：卡的发动（`Card.once`）和墓地的效果分开数，发动过这张卡
也能发动墓地的效果（不看 `Player.locked`）。怪兽从手卡发动的效果和它别的效果总是分开数（`Card.lockKey`）。英豪使者、食光之龙辉巧、魔救之合缘；
`each`：「1 回合 1 次」是每张卡各 1 次，不是这个卡名 1 次（ygopro 的 `SetCountLimit(1)`，没有卡名）。火山弹；
`follow`：接着处理的效果（`Follow`）。自奏圣乐·嬉游曲恶魔（这回合不是暗属性怪兽不能特殊召唤）。
`fresh`：和 `notFresh` 反过来，只有这回合送去墓地的能发动。急袭猛禽-模拟伯劳；
`on` 不是 `none` 的是**在墓地诱发的效果**：发生了 `on.when` 的事时，墓地的这张卡诱发（`State.graveNotice`、`GraveFx.pend`），
可以发动（`Action.trigger`），不能自己发动（`Card.graveAbility`）。效果、后半句是 `on.effect`、`on.follow`；把这张卡除外的代价写在
`on.cost` 里（`IgnCost.banish`，条件是这张卡的卡名：选哪一张同名卡都一样；付完以后这张卡不在墓地里，`Pend.leaves`）；
`on.canMiss`、`on.damage` 和 `Watch` 的一样（别的几栏不用，都是选发效果）；这里的 `trigger`、`effect`、`cost`、`stay`、`me`、`send`、
`apart`、`each`、`follow` 不用，条件（`notFresh`、`myTurn`、`oppTurn`、`ifGrave`、`cond`）诱发的时候看。废品插座龙、电子灯塔。
发动的是效果，不是卡的发动：魔法陷阱卡的墓地的效果不能被「魔法·陷阱卡的发动」的反击陷阱无效，也不算陷阱卡的发动
（`Link.spellFx`）；怪兽卡的是怪兽的效果 -/
structure GraveFx where
  trigger : Trigger := .main
  effect : Effect := .gainLP 0
  cost : Cost := .none
  notFresh : Bool := false
  once : Bool := false
  myTurn : Bool := false
  oppTurn : Bool := false
  /-- 双方的战斗阶段才能发动。暗黑骑士 盖亚本源 -/
  battle : Bool := false
  ifGrave : Option CardFilter := none
  send : Bool := false
  cond : ProcCond := .free
  stay : Bool := false
  home : Bool := false
  me : Bool := false
  share : Bool := false
  apart : Bool := false
  each : Bool := false
  follow : Option Follow := none
  fresh : Bool := false
  on : Option Watch := none
  deriving Repr, DecidableEq

/-- 发动一次用掉多少 `Player.effectsLeft`：至少 1；效果让局面「变大」（`Effect.growth`）得多的话更多（摇海鱼 枯叶海龙：
3 只怪兽回到卡组），加上后半句的（`Follow.tail`） -/
def GraveFx.units (g : GraveFx) : Nat :=
  max 1 ((g.effect.growth + Follow.tailOf g.follow + 86 * g.home.toNat + 85) / 86)

/-- 墓地的卡（`old`：这回合开始时就在墓地里，`Card.old`）在这回合能用效果 `g` 吗：「送去墓地的回合不能发动」
（`GraveFx.notFresh`），「只有送去墓地的这回合能发动」（`GraveFx.fresh`） -/
def GraveFx.timely (g : GraveFx) (old : Bool) : Bool := (!g.notFresh || old) && !(g.fresh && old)

/-- 把自己特殊召唤之后接着处理的效果怎么看作为代价的卡（`Rise.fee`，`Rise.after`） -/
inductive RiseFee where
  | none
  /-- 等级上升作为代价的怪兽的等级。孢子 -/
  | level
  /-- 作为代价的卡满足 `f` 的话才处理。盟军·次世代鸟人兵（风属性怪兽回到手卡的话攻击力上升 500） -/
  | only (f : CardFilter)
  deriving Repr, DecidableEq

/-- 用效果把自己特殊召唤的这张卡原本的攻击力·守备力变成什么（`Rise.made`，`Riser.monster`） -/
inductive RiseMade where
  | none
  /-- 原本的攻击力和守备力交换。沙沼怪 -/
  | swap
  /-- 原本的攻击力·守备力变成一半（小数进位）。重机货列车 起重货车 -/
  | half
  deriving Repr, DecidableEq

/-- 卡上写着 `x`（攻击力、守备力）的怪兽原本的攻击力·守备力变成多少 -/
def RiseMade.on : RiseMade → Nat × Nat → Option (Nat × Nat)
  | .none, _ => Option.none
  | .swap, x => some (x.2, x.1)
  | .half, x => some ((x.1 + 1) / 2, (x.2 + 1) / 2)

/-- **把自己特殊召唤的效果**：回合玩家在自己的主要阶段、开放状态下发动手卡（`hand`）或者墓地（`grave`）的这张卡，
速度 1（`Action.rise`、`State.rise`）。是怪兽的效果的发动，不是召唤规则的特殊召唤（`Proc`）：组成连锁，可以被响应、
被无效。发动之后这张卡留在原来的地方，结算时还在那里的话才特殊召唤（`Riser`、`State.riseBody`）。
`cond`：发动条件（只在发动时看）；
`cost`：代价（不能让场上的卡离场；选哪几张时不算这张卡），`send` 为真时是「从手卡送去墓地」，不是「丢弃」；
`effect`：另外的效果，对象在发动时选；没有的话是 `.gainLP 0`（什么都不做）；
`first` 为真时是「把……，那样做的话特殊召唤」：先处理 `effect`，它什么都没做的话不特殊召唤；为假时先特殊召唤，
不能特殊召唤的话 `effect` 也不处理；
`dfn`：守备表示（`down` 也为真的话是里侧守备表示：魔神童）；`atk`：只能攻击表示（只有诱发效果看：没有写哪种表示形式的
诱发效果可以选，`Pend.lies`）；`ban`：「从场上离开的场合除外」（`Monster.outcast`）；`lim`：「这回合不能攻击」；
`oath`：「这回合自己不能……」，结算时记下来（没有特殊召唤成功也记，和 ygopro 的脚本一样；所以发动之前做过也可以）；
`once`：「这个卡名的这个效果 1 回合只能使用 1 次」，「决斗中只能使用 1 次」也是这样（只看这一回合）。
银河战士（手卡，1 只光属性怪兽送去墓地）、科技属 齿轮僵尸（手卡，对象的攻击力下降 1000）、
缓存猫娃L2（手卡，先把对象的等级下降 2 星）、魔力猎犬（手卡、墓地，先把对方的 1 张表侧表示的魔法·陷阱卡弹回手卡）、
僵尸带菌者（墓地，1 张手卡放回卡组最上面，离场的场合除外）。
`old`：「这张卡送去墓地的回合不能发动」（`Card.old`）；
`did`：`first` 的「那样做的话」是什么（`Did.ok`：弹回手卡的卡真的回到了手卡）；`follow`：特殊召唤（和 `effect`）之后接着处理的
（`Follow`：等级、攻击力上升，当作调整使用，再选 1 张卡……），`fee` 是它怎么看作为代价的卡（`RiseFee`、`Rise.after`）。
`on` 不是 `none` 的是诱发效果：场上发生了 `on.when` 的事时，手卡（`hand`）、墓地（`grave`）的这张卡诱发（`State.riseNotices`），
可以发动（`Action.trigger`），不能在主要阶段自己发动。另外的效果是 `on.effect`（特殊召唤之后处理；没有的话是 `.gainLP 0`），
`on.canMiss`、`on.damage`、`on.cost`（发动的代价：森之狩人 黄狒狒除外墓地 2 只兽族怪兽，龙冰丢弃 1 张手卡；付完以后
这张卡还要在原来的地方、放得下，`State.riseStays`）和 `Watch` 的一样（别的几栏不用，都是选发效果）；`cost` 只能是没有选择的
（支付基本分）；
`cond` 诱发的时候、发动的时候都要成立（帮一把骑士：自己手卡 0 张）；`effect`、`first` 不用。「这张卡不能通常召唤，用自己的效果才能特殊召唤」的怪兽（影蜥蜴，`MonsterSpec.nomi`）
也可以，这样特殊召唤过就算正规召唤过。电子恐龙（对方从手卡特殊召唤怪兽时）、异界的棘紫龙（自己的怪兽被破坏送去墓地时） -/
structure Rise where
  hand : Bool := false
  grave : Bool := false
  cond : ProcCond := .free
  cost : Cost := .none
  send : Bool := false
  effect : Effect := .gainLP 0
  first : Bool := false
  dfn : Bool := false
  down : Bool := false
  atk : Bool := false
  ban : Bool := false
  lim : AtkLimit := .free
  oath : Oath := {}
  once : Bool := false
  /-- 诱发效果的时点和另外的效果 -/
  on : Option Watch := none
  /-- 只有这回合开始时就在墓地里的这张卡能发动（`Card.old`）。冰结界的随身 -/
  old : Bool := false
  /-- `first` 的效果做到了什么才特殊召唤（什么都没有做的话总是不特殊召唤）。时间潜行者摆轮救生艇、月光黄鼬 -/
  did : Did := .always
  /-- 接着处理的效果。真红眼黑星龙（等级上升 1 星）、水晶机巧-柠晶龙（那之后，自己场上 1 张卡破坏） -/
  follow : Option Follow := none
  fee : RiseFee := .none
  /-- 「这个效果发动的回合，自己不能……」（诱发效果）：发动的时候看这回合做过没有（`State.oathOk`）、记下来
  （发动被无效的话去掉，`Link.oath`）。毒之魔妖-束胫、丽之魔妖-妲姬（「魔妖」以外不能从额外卡组特殊召唤）、
  隆隆隆巨灵（不能进行战斗阶段） -/
  vow : Oath := {}
  /-- 「这个卡名的效果 1 回合只能有 1 次使用其中任意 1 个」（诱发效果，要有 `once`）：和别的效果记在一起（`Pend.mark`）。
  光龙星-螭吻、蔷薇少女 -/
  shared : Bool := false
  /-- 这样特殊召唤的这张卡原本的攻击力·守备力变化（`RiseMade`） -/
  made : RiseMade := .none
  deriving Repr, DecidableEq

/-- 发动一次用掉多少 `Player.effectsLeft`：特殊召唤 1 次，另外的效果让局面变大的话再加上它的（`Effect.units`）；
诱发效果（`Rise.on`）的话诱发也算 1 次（`Watch.units`）；接着处理的效果要再选卡的话也算 1 次 -/
def Rise.units (r : Rise) : Nat :=
  1 + r.effect.units + ((r.on.map Watch.units).getD 0) + Follow.unitsOf r.follow

/-- 后半句是改变数值的效果的话，等级上升 `n` 星（`RiseFee.level`） -/
def Follow.raise (f : Follow) (n : Nat) : Follow :=
  match f.next with
  | .fx (.setStat z) on foe => { f with next := .fx (.setStat { z with lv := some (.op (.up n)) }) on foe }
  | _ => f

/-- **「这张卡被送去墓地的场合」的诱发效果**（`MonsterSpec.burial`，`State.burialNotices`）：和 `MonsterSpec.trigger` 分开的一栏，
从手卡、卡组、超量素材送去墓地的也算，一只怪兽可以两个都有。在墓地发动，由持有者发动。
「这张卡被除外的场合」（`Burial.ban`）、「从场上离开的场合」（`Burial.away`）的效果也是这样的，写在 `MonsterSpec.exile`、
`Card.exileFx` 里，在现在的地方（除外状态、墓地、手卡）发动 -/
structure Burial where
  /-- 从哪里送去的算 -/
  «from» : List Origin := [.field, .hand, .deck, .mats, .grave, .zone, .extra]
  how : BuryHow := .any
  /-- 要送去了墓地。为假的话「被破坏的场合」：被破坏后除外、灵摆怪兽表侧表示加入额外卡组也算。电气半黄赤蜻 -/
  grave : Bool := true
  /-- 「被除外的场合」：要表侧表示除外（ygopro 的 `EVENT_REMOVE`；被破坏后除外、「离场的场合除外」的也算；`grave` 是假的）。
  共振虫、不知火的宫司 -/
  ban : Bool := false
  /-- 「从场上离开的场合」：怪兽区的这张卡离场，去墓地、除外、回到手卡都算（`grave` 是假的；ygopro 的 `EVENT_LEAVE_FIELD`）。
  回到卡组、里侧表示回到额外卡组的不诱发：诱发的效果要能在卡现在的地方发动（ygopro 的 `effect::is_activateable`：自己的诱发
  效果在主卡组、额外卡组里侧表示的话不能发动）。变成超量素材、控制权转移不算离场。轮回天狗、元素英雄 绝对零度侠 -/
  away : Bool := false
  /-- 「这张卡因为效果从卡组加入手卡的场合」（`grave` 是假的；抽到的也算）：在手卡发动。棉花球、蔷薇妖精 -/
  hand : Bool := false
  /-- 是这样的卡的效果送去的（`Fell.src`）。松果小矮人（「小矮人橡子」）、莫忘阁楼怪（「莫忘」怪兽） -/
  src : Option CardFilter := none
  /-- 「表侧表示的这张卡」：离场之前是表侧表示（ygopro 的 `IsPreviousPosition(POS_FACEUP)`）。轮回天狗 -/
  up : Bool := false
  /-- 「里侧守备表示的这张卡」（ygopro 的 `IsPreviousPosition(POS_FACEDOWN_DEFENSE)`）。沙沼怪 -/
  down : Bool := false
  /-- 「反转过的这张卡」：在场上从里侧表示变成过表侧表示，之后没有再变成里侧表示（`Fell.sprung`）。电池人-纽扣型、子型企鹅 -/
  sprung : Bool := false
  /-- 和「送去墓地的场合」的效果（`MonsterSpec.burial`）是同一个效果，「1 回合 1 次」记在一起（`Burial.key`）：
  「这张卡被除外的场合，或者从场上送去墓地的场合」 -/
  twin : Bool := false
  /-- 之前由持有者自己控制（ygopro 的 `IsPreviousControler(tp)`）。走溜溜天狗 -/
  home : Bool := false
  /-- 只有这样特殊召唤的这张卡：「同调召唤的这张卡」「超量召唤的这张卡」是 `.extra`（同调、超量怪兽从额外卡组出来都是那样
  召唤的）。瑚之龙、旋坏之贯破黄蜂巢 -/
  born : Option Birth := none
  effect : TrigEffect := .gainLP 0
  /-- 「可以」发动（选发效果） -/
  optional : Bool := false
  /-- 「……时，可以……」，会错过时点（`Pend.canMiss`；ygopro 里没有 `EFFECT_FLAG_DELAY` 的选发效果） -/
  canMiss : Bool := false
  /-- 「这个卡名的这个效果 1 回合只能使用 1 次」 -/
  once : Bool := false
  /-- 「这个卡名的效果 1 回合只能有 1 次使用其中任意 1 个」：和 `MonsterSpec.trigger` 记在一起。影依兽、银色零件 -/
  shared : Bool := false
  /-- 发动条件 -/
  cond : TrigCond := .free
  /-- 「这张卡特殊召唤」：从墓地把自己特殊召唤（`grave`、`cond`、`cost`、`effect`、`first`、`oath`、`once`、`on` 不用；
  从手卡（`Burial.hand`）的话 `hand` 是真的，每条连锁每个玩家只能用一个，`State.riseGone`）。
  霞之谷的幼怪鸟、光蛇、暗黑界的尖兵 贝基 -/
  rise : Option Rise := none
  /-- 接着处理的效果（`Follow`） -/
  follow : Option Follow := none
  /-- 发动的代价（`Pend.cost`）。永火骑士（丢弃 2 张手卡） -/
  cost : IgnCost := .none
  /-- 「这个效果发动的回合，自己不能……」（`Pend.oath`；把自己特殊召唤的写在 `Rise.vow`）。科多莫小龙（龙族以外不能特殊
  召唤，不能进行战斗阶段） -/
  oath : Oath := {}
  deriving Repr, DecidableEq

/-- 诱发、发动一次用掉多少 `Player.effectsLeft`：诱发 1 次（`State.noticeOne`），发动看 `Pend.units` -/
def Burial.units (b : Burial) : Nat :=
  1 + b.effect.units + b.rise.isSome.toNat + Follow.unitsOf b.follow + (!b.cost.free).toNat

/-- **「……的场合才能把这个效果发动和处理」**（`MonsterSpec.need`、`Card.need`，`Need.ok`）：发动时要满足（支付代价之前看），
轮到这一环结算时再看一次，这时不满足的话效果不处理（`State.needOff`；发动没有被无效，代价照样付了）。
只写在只有一个要发动的效果的卡上（怪兽看别的卡的持续效果不管） -/
structure Need where
  /-- 这只怪兽在场上表侧表示存在（ygopro 只看它还在场上、没有变成里侧表示，控制权换了也行）。僵尸之主、自然木鳞龙 -/
  here : Bool := false
  /-- 这只怪兽还要是攻击表示、在发动的玩家场上（现在收录的卡里没有） -/
  attack : Bool := false
  /-- 这张卡在墓地存在。火山弹 -/
  grave : Bool := false
  /-- 场上有（没有）……：每个条件都要成立。血风燕（3 只以上的鸟兽族怪兽）、D-精神（没有「命运英雄」怪兽） -/
  ifs : List Control := []
  /-- `ifs` 不数这只怪兽自己（「这张卡以外的」）。树熊海獭 -/
  other : Bool := false
  /-- 自己没有手卡。永火破坏王；有 `other` 的话是「没有其他卡」，回到手卡的它自己不算（`Need.bare`）。元素英雄 水泡侠 -/
  noHand : Bool := false
  /-- 对方手卡至少有几张（现在收录的卡里没有：「对方手卡 5 张以上」的忍者怪兽还没有收录） -/
  oppHand : Nat := 0
  /-- 自己的基本分最多是多少（现在收录的卡里没有：「基本分 1000 以下」的超量怪兽还没有收录） -/
  lp : Option Nat := none
  /-- 墓地有（没有）……：每个条件都要成立。冰之女王（自己墓地 3 只以上的魔法师族怪兽） -/
  piles : List GraveCond := []
  deriving Repr, DecidableEq

/-- **「战斗破坏的怪兽的效果无效化」**（`MonsterSpec.hush`，`State.hushes`）：这张卡（`by` 是 `some f` 的话，自己场上满足 `f` 的怪兽，
这张卡也算）和对方怪兽战斗、那只怪兽要被战斗破坏的话，伤害计算后那只怪兽的效果无效，去了墓地也还是无效（`Monster.dulled`）。
不是发动的效果：ygopro 的 `EVENT_BATTLED`，`EFFECT_TYPE_CONTINUOUS`。
冥界的魔王 哈·迪斯（恶魔族怪兽）、苏生的魔王 哈·迪斯（不死族怪兽）、古代的机械兽、异虫战神 -/
structure Hush where
  «by» : Option MonsterFilter := none
  /-- 只有反转怪兽（有「反转：」的效果的怪兽，`MonsterSpec.isFlip`）。刀锋骑士、双头地狱犬、鹰身女郎2 -/
  flip : Bool := false
  /-- 这张卡自己没有要被战斗破坏的时候（同归于尽的话没有）。古代的机械兽、元素恐龙、元素恶魔、漆黑之魔王 LV4 -/
  alive : Bool := false
  /-- 条件（伤害计算后看）。刀锋骑士（自己场上没有别的怪兽）、双头地狱犬（自己场上有别的恶魔族怪兽）、
  元素恐龙、元素恶魔（场上有地属性怪兽） -/
  cond : TrigCond := .free
  deriving Repr, DecidableEq

/-- 「这张卡不能作为……素材」（`MonsterSpec.matBans`，`Monster.lends`）：`synchro`、`xyz`、`link` 是哪一种召唤的素材。
`but`、`mates` 都没有的话总是不行；`but`：「除了……的同调召唤以外」（召唤的怪兽满足它的话可以）；
`mates`：「其他的素材必须全部是……怪兽」；`sp`：只在这张卡是特殊召唤的场合（黑羽-东云之东风）。
效果被无效了也一样（ygopro 的脚本都有 `EFFECT_FLAG_CANNOT_DISABLE`）。
救世龙（「救世」怪兽）、废铁奇美拉（「废铁」怪兽，其他的素材也要是）、英豪挑战者 双长枪兵（同调；超量只能是战士族怪兽）、
垃圾王（超量：暗属性怪兽） -/
structure MatBan where
  synchro : Bool := false
  xyz : Bool := false
  link : Bool := false
  but : Option CardFilter := none
  mates : Option CardFilter := none
  sp : Bool := false
  /-- 只在这张卡特殊召唤的回合。旋坏之贯破黄蜂巢（超量召唤的回合） -/
  fresh : Bool := false
  deriving Repr, DecidableEq

/-- **叠放的超量召唤**（`MonsterSpec.over`，`MonsterSpec.overlays`）：「也可以把自己场上的 1 只……在这张卡下面重叠
来超量召唤」，1 只满足 `f` 的自己场上的表侧表示怪兽作为素材，它的超量素材也变成这张卡的超量素材。
`once`：这样的召唤 1 回合只能有 1 次（同名卡也算；和 `Proc.once` 一样记在 `State.used`）；`main2`：只在主要阶段 2。
迅雷之骑士 盖亚龙骑士（5 阶或 6 阶的超量怪兽）、十二兽 牛犄（卡名不同的「十二兽」怪兽）、扫兴书呆魔术师（3 阶以下的超量怪兽，`main2`） -/
structure Over where
  f : MonsterFilter
  once : Bool := false
  main2 : Bool := false
  deriving Repr, DecidableEq

/-- 「……的怪兽不能攻击」（`MonsterSpec.lockAttack`，`State.lockHits`）：满足 `f` 的怪兽（`MonsterFilter.side` 从有这个效果的怪兽的
控制者看；`f.minAtk` 看现在的攻击力，`f.fresh` 是这回合出场的）不能宣言攻击。
`overDef`：攻击力是这张卡的守备力以上的；`risen`：这回合召唤·特殊召唤的（盖放、反转召唤的不算）；
`mate`：自己场上有这张卡以外的满足它的表侧表示怪兽的话才有；
`hard`：不只是不能「宣言」，已经宣言的攻击也停下来（ygopro 的 `EFFECT_CANNOT_ATTACK`，不是
`EFFECT_CANNOT_ATTACK_ANNOUNCE`；`State.attackable`）。
巨角猛犸（对方这回合出场的怪兽，`hard`）、筮龟（攻击力 1900 以上）、冰结界的术者（4 星以上，自己场上有别的「冰结界」怪兽）、
冰结界的守护阵、浮鵺城（8 星以下，这回合召唤·特殊召唤的，`hard`） -/
structure AtkLock where
  f : MonsterFilter := {}
  overDef : Bool := false
  risen : Bool := false
  mate : Option MonsterFilter := none
  hard : Bool := false
  deriving Repr, DecidableEq

/-- 「……的场合才能攻击」（`MonsterSpec.atkNeed`，`State.atkNeedOk`；ygopro 都是 `EFFECT_CANNOT_ATTACK`：条件不成立了的话，
已经宣言的攻击也停下来） -/
inductive AtkNeed where
  /-- 自己场上的卡只有这张卡、自己没有手卡的场合。绝对服从魔人 -/
  | lone
  /-- 自己场上没有别的怪兽的场合（里侧表示的也算）。光子斩击者 -/
  | alone
  /-- 自己场上有这张卡以外的满足 `f` 的表侧表示怪兽的场合。巨龙（龙族怪兽） -/
  | mate (f : MonsterFilter)
  /-- 自己场上有这些卡的场合（`Control.holds`；这张卡自己也算进去）。娱乐伙伴 槌子巨象（别的「娱乐伙伴」卡：连这张卡 2 张） -/
  | hold (k : Control)
  deriving Repr, DecidableEq

/-- 「……在场上只能有 1 张表侧表示存在」（`MonsterSpec.sole`，`State.soleBars`；ygopro 的 `SetUniqueOnField`） -/
inductive Sole where
  /-- 没有这样的限制 -/
  | any
  /-- 自己场上只能有 1 张。六武众的师范、亚马逊宠物虎 -/
  | own
  /-- 场上（双方合起来）只能有 1 张。雷-神、太阳风帆船 -/
  | field
  deriving Repr, DecidableEq

/-- 这样的限制管不管一方的场上（`same`：是不是想让卡出场的一方） -/
def Sole.on (k : Sole) (same : Bool) : Bool := k == .field || k == .own && same

/-- 从手卡发动的效果（`MonsterSpec.handTrap`）的「1 回合 1 次」、代价、发动条件、后半句：怪兽卡写在 `Card` 的同名栏目里，这里再记
一份（`MonsterSpec.handUse`），怪兽从场上回到手卡时照这个恢复原样（`Monster.toCard`）。两份一样（`Card.handUse`；收录的卡见
`Puzzles/Common.lean` 的 `monsters_ok`） -/
structure HandUse where
  once : Bool := false
  sendCost : Bool := false
  ifControl : List Control := []
  follow : Option Follow := none
  share : Bool := false
  deriving Repr, DecidableEq

/-- 怪兽卡的数值和能力 -/
structure MonsterSpec where
  /-- 等级 -/
  level : Nat
  /-- 攻击力（原本攻击力） -/
  atk : Nat
  /-- 守备力 -/
  dfn : Nat
  race : Race
  attr : Attribute
  /-- 攻击力写着「?」（`atk` 写 0：ygopro 的 `card::get_base_atk_def`，在怪兽区里原本的攻击力是 0）：按攻击力选卡的条件不满足
  （`CardFilter.orAny`）。红莲魔兽 塔·伊沙、命运女郎·厄希 -/
  anyAtk : Bool := false
  /-- 守备力写着「?」（`dfn` 写 0）。命运女郎·厄希、失落守护者 -/
  anyDfn : Bool := false
  /-- 贯穿：攻击守备表示怪兽时，攻击力超过守备力的数值给与对方战斗伤害 -/
  piercing : Bool := false
  /-- 可以直接攻击（即使对方场上有怪兽） -/
  directAttack : Bool := false
  /-- 每次战斗阶段可以攻击两次 -/
  doubleAttack : Bool := false
  /-- 「自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合的战斗阶段这张卡可以攻击 2 次」：这张卡表侧表示在
  自己场上时 2 环以上的连锁开始结算的话记下（`Monster.comboed`，`State.markCombo`）。连击战士、连击大师 -/
  combo : Bool := false
  /-- 「每有 1 张……，这张卡的攻击力上升」（`StatPer`；这张卡表侧表示时，`State.atkOf`）。破坏之剑士、机械王 -/
  atkPer : Option StatPer := none
  /-- 怪兽的持续效果：场上满足条件的怪兽攻击力上升·下降（`Boost`，`State.boost`）。总剑司令 加特姆士、超级流星 -/
  boosts : List Boost := []
  /-- 怪兽的持续效果：按条件、按张数的攻击力·守备力变化（`Flux`，`State.flux`）。黑魔术少女、电池人-单三型 -/
  fluxes : List Flux := []
  /-- 「这张卡不会被战斗破坏」（`BattleProof`，`State.battleGuard`）。翻弄敌人的精灵剑士、旋翼机人、盾翼怪鸟、再生僵尸 -/
  battleProof : Option BattleProof := none
  /-- 怪兽的持续效果：场上满足条件的怪兽不会被战斗破坏（`Shield`，`State.shielded`）。亚马逊女王 -/
  shields : List Shield := []
  /-- 怪兽的持续效果：场上满足条件的怪兽不受一些效果影响（`Exempt`，`State.immuneTo`）。天下人 紫炎、深海战士 -/
  exempts : List Exempt := []
  /-- 「这张卡进行的战斗中自己不受战斗伤害」：这只怪兽进行战斗的伤害计算时，它的控制者受到的战斗伤害是 0
  （`Monster.battleDamage`）。重型战士、亚马逊格斗战士 -/
  noBattleDamage : Bool := false
  /-- 「自己受到的效果伤害变成 0」：这张卡表侧表示在自己场上的时候（`State.unhurt`）。死亡袋熊 -/
  noEffectDamage : Bool := false
  /-- 手坑：在手卡里、满足时点时，丢弃这张卡发动的效果（速度 2）。栗子球、速攻稻草人、D.D.乌鸦（`Trigger.free`）。
  时点是 `Trigger.main` 的是从手卡发动的起动效果（速度 1）：自己的主要阶段、开放状态下，把这张卡丢弃
  （或者从手卡送去墓地）发动。守墓的司令官、电虫 -/
  handTrap : Option (Trigger × Effect) := none
  /-- 手坑另外的代价（`CardKind.cost`）：「把这张卡和这张卡以外的 1 只天使族怪兽从手卡送去墓地」。
  紫光之宣告者、绿光之宣告者、朱光之宣告者 -/
  handCost : Cost := .none
  /-- 从手卡发动的效果在 `Card` 里的那些栏目（`Card.handUse`）。雷源龙-雷龙、灰流丽这样的「1 回合只能使用 1 次」 -/
  handUse : HandUse := {}
  /-- 墓地发动的效果（`GraveFx`）：把墓地的这张卡除外发动。马头鬼、幻影骑士团 无声靴、疾行机人 竹马高跷 -/
  graveFx : Option GraveFx := none
  /-- 从手卡、墓地把自己特殊召唤的效果（`Rise`）。银河战士、僵尸带菌者 -/
  rise : Option Rise := none
  /-- 在场上看别的卡的诱发效果（`Watch`，`State.watchOk`）：「怪兽召唤成功时」「怪兽被破坏时」…… -/
  watch : Option Watch := none
  /-- 另一个看别的卡的诱发效果：和 `watch` 一样，各诱发各的（`MonsterSpec.watches`）。No.39 希望皇 霍普（被攻击的时候没有
  超量素材的话破坏）。两个不能都是「这张卡的这个效果 1 回合 1 次」（`Watch.once`：按怪兽的编号记，分不开） -/
  also : Option Watch := none
  /-- 在手卡诱发的效果（`State.palmNotice`、`Watch.palmPend`）：发生了 `when` 的事时，手卡的这张卡诱发，可以发动
  （`Action.trigger`）。代价（`Watch.cost`）是把这张卡丢弃（`IgnCost.discard`）或者送去墓地（`IgnCost.pick`），条件是这张卡的
  卡名：选哪一张同名卡都一样。都是选发效果；有几张的话每张都诱发。栗子圆、武神器-五百箇、武神器-真经津 -/
  palm : Option Watch := none
  /-- 「这张卡被送去墓地的场合」的诱发效果（`Burial`）。传说的白石、影依兽 -/
  burial : Option Burial := none
  /-- 「这张卡被除外的场合」（`Burial.ban`）、「这张卡从场上离开的场合」的诱发效果，和 `burial` 分开的一栏：两个都有的怪兽有
  共振虫、点阵图跳离士 -/
  exile : Option Burial := none
  /-- 诱发效果。杀人番茄、食人虫、三眼怪 -/
  trigger : Option TrigAbility := none
  /-- 起动效果。加农炮兵、弹射龟、流氓佣兵部队 -/
  ignition : Option IgnAbility := none
  /-- 诱发即时效果。零点守卫士、陷阱处理班 A组、雷魔神-桑迦 -/
  quick : Option QuickAbility := none
  /-- 「这张卡不能特殊召唤」。死灵骑士。召唤规则的特殊召唤（`proc`）不受影响：「必须用……的方法特殊召唤」的怪兽
  （恶魔铲土虫、辉白龙 暴源翼龙；ygopro 的 `EFFECT_SPSUMMON_CONDITION`）是 `nomi` 加上这个 -/
  noSpecial : Bool := false
  /-- 「这张卡不能通常召唤。用……的方法才能特殊召唤」：不能通常召唤、盖放，也不能作为可以通常召唤的怪兽被选
  （洗脑，`MonsterSpec.summonable`）；和仪式怪兽一样，正规召唤过（`Card.proper`）才能用别的效果特殊召唤
  （ygopro 的 `EnableReviveLimit`）。因菲尔诺、混沌巫师、灵魂护送船 -/
  nomi : Bool := false
  /-- 「必须用「……」特殊召唤」：只有用这个卡名的卡的效果（`SummonFrom.calls`、`Call.calls`、`Melt.calls`）才能特殊召唤。
  「必须用「龙辉巧」卡的效果特殊召唤」写系列的名字，那个系列的卡的 `calls` 也写它（极超之龙辉巧）。
  「不能用别的方法特殊召唤」的还有 `noSpecial`（假面英雄、邪心英雄、狂暴死龙）；「首先必须用……特殊召唤」的没有：
  那样特殊召唤过一次之后，可以用别的效果特殊召唤（鹰身女郎三姐妹、墙壁之影，`nomi`、`Card.proper`） -/
  only : Option String := none
  /-- 「自己对「这个卡名」1 回合只能有 1 次特殊召唤」：这回合已经特殊召唤过同名怪兽（`Player.specials`；召唤被无效的不算）的话
  不能特殊召唤（`Player.spSpent`；ygopro 的 `SetSPSummonOnce`）。闪刀姬-燎里 -/
  spOnce : Bool := false
  /-- 仪式怪兽：不能通常召唤、盖放；只能用仪式魔法的效果仪式召唤（`Effect.ritual`）。正规仪式召唤过、之后送去墓地或者
  除外的话（`Card.proper`）可以用别的效果特殊召唤。混沌战士、黑混沌之魔术师、假面魔兽 鬼面修道士 -/
  ritual : Bool := false
  /-- 仪式召唤这只仪式怪兽不能用这样的怪兽作为素材（ygopro 的 `mat_filter`）。天枪龙之影灵衣（7 星）、
  光枪龙之影灵衣（同名卡） -/
  riteNot : Option CardFilter := none
  /-- 通常怪兽（没有效果的怪兽；卡的种类，由导入器按卡上写的种类填） -/
  normal : Bool := false
  /-- 通常怪兽以外的没有效果的怪兽：没有效果的融合、仪式、同调怪兽（由导入器按卡上写的种类填；`SpecCond.plain`）。
  千年龙、黑魔导骑士 -/
  plain : Bool := false
  /-- 灵魂怪兽（由导入器按卡上写的种类填；`SpecCond.spirit`）。「召唤·反转的回合的结束阶段回到手卡」在建模的回合之外 -/
  spirit : Bool := false
  /-- 调整（同调召唤的素材里要有 1 只） -/
  tuner : Bool := false
  /-- 「这张卡不能作为同调素材」（`ExtraKind.matsOk`；效果被无效了也一样，`EFFECT_FLAG_CANNOT_DISABLE`）。
  影蜥蜴、影无茶骑士 -/
  noSynchro : Bool := false
  /-- 「这张卡不能作为……素材」，有例外的、别的召唤方法的（`MatBan`，`Monster.lends`）。救世龙、废铁奇美拉 -/
  matBans : List MatBan := []
  /-- 也可以叠放在 1 只怪兽上面超量召唤（`Over`）。迅雷之骑士 盖亚龙骑士、十二兽 牛犄 -/
  over : Option Over := none
  /-- 二重怪兽：「这张卡在场上·墓地存在时当作通常怪兽使用。可以把场上表侧表示的这张卡再 1 次召唤，那个场合这张卡变成
  当作效果怪兽使用并得到以下效果」。卡片数据里写的是得到效果之后的样子；在场上表侧表示、还没有再度召唤的时候是去掉效果的
  样子（`Monster.doze`、`MonsterSpec.dormant`），再度召唤（`Action.again`）之后变成写的样子（`Monster.wake`）。
  在墓地里按条件选卡时当作通常怪兽（`Card.lying`），手卡、卡组、除外的时候是效果怪兽 -/
  gemini : Bool := false
  /-- 额外卡组的怪兽（融合、同调、超量、连接怪兽）和它的召唤条件；`none` 是主卡组的怪兽 -/
  extra : Option ExtraKind := none
  /-- 灵摆怪兽的灵摆刻度；`none` 不是灵摆怪兽。灵摆怪兽卡表侧表示放在魔法与陷阱区里就是在灵摆区
  （`Player.pzone`；可以从手卡发动到这里，`Action.scale`；灵摆效果不建模，导入的灵摆怪兽都没有灵摆效果）；
  从场上离开时不送去墓地，表侧表示加入额外卡组（`Player.extraUp`）；发动到灵摆区被无效的话还不在场上，送去墓地 -/
  scale : Option Nat := none
  /-- 召唤规则的特殊召唤（`Action.proc`）：满足条件的话，自己的主要阶段可以把手卡的这张卡特殊召唤，
  不使用连锁，每回合不限次数（`Proc.once` 除外）。电子龙、诡术师、废品前锋 -/
  proc : Option Proc := none
  /-- 从手卡以外的地方的召唤规则的特殊召唤（`Far`）。凭依装着-奥丝（卡组）、狱火机·亚得米勒（墓地）、
  大地新宇侠（额外卡组，接触融合） -/
  far : Option Far := none
  /-- 「上级召唤满足 `f` 的怪兽的场合，这张卡可以作为 2 只的数量解放」（`Monster.tributeWeight`，持续效果，
  效果无效的话没有）。帝王海马（光属性）、双价体（暗属性）、圣构体（光属性通常怪兽）、蔷薇之魔女（植物族） -/
  doubleTribute : Option CardFilter := none
  /-- 「……的场合，这张卡可以不用解放作召唤」（`State.freeSummonOk`）：条件成立、主要怪兽区有空位的话，
  不解放就能通常召唤这张卡（只是召唤，不能盖放）。电子鲨（自己场上有表侧表示的水属性怪兽）、
  强力侵略者（对方场上有 2 只以上怪兽）、光神机-樱火（没有条件；「结束阶段送去墓地」在建模的回合之外） -/
  freeSummon : Option ProcCond := none
  /-- 「这张卡不能通常召唤，可以盖放」（`MonsterSpec.normalOk`；ygopro 的 `EFFECT_LIMIT_SUMMON_PROC` 只管召唤）。
  怒怒怒机器人 -/
  setOnly : Bool := false
  /-- 「这张卡的卡名只要在墓地存在当作『……』使用」（`Card.lying`、`Card.buried`）。白骨夫人（「白骨」） -/
  graveName : Option String := none
  /-- 「这张卡的卡名只要在场上表侧表示存在当作『……』使用」（`Monster.call`、`Monster.seen`；效果被无效的话没有）。
  原始电子龙（「电子龙」）、魔知青蛙（「恶魂邪苦蛙」） -/
  fieldName : Option String := none
  /-- 看卡名的条件（`CardFilter.matches`）里当作的卡名（`Card.call`）：「这张卡的卡名当作『……』使用」的卡在哪里都是
  （鹰身女郎1，「鹰身女郎」）；场上、墓地的 `fieldName`、`graveName` 也是换成这个（`Card.called`） -/
  callName : Option String := none
  /-- 「把这张卡上级召唤的场合，解放的怪兽必须是……族怪兽」（盖放也一样；`MonsterSpec.normalOk`；ygopro 的
  `EFFECT_TRIBUTE_LIMIT`）；空的话不限。对流气圈鸟（鸟兽族） -/
  tributeRaces : List Race := []
  /-- 「把这张卡上级召唤的场合，解放的怪兽必须是……属性怪兽」：和 `tributeRaces` 一样，看属性。神鸟 斯摩夫（风）、
  鲛颚人（水） -/
  tributeAttrs : List Attribute := []
  /-- 「把……怪兽 1 只解放，这张卡可以上级召唤」（`OneTribute`，`State.oneTributeOk`）。光神机-轰龙（哪只都可以）、
  邪心英雄 恶刃魔（对方场上有怪兽的场合）、异虫王（爬虫类族的「异虫」怪兽）、堕天使 迪赛尔（天使族，盖放也可以）、
  堕天使 杰拉特（自己墓地有 4 种类以上的暗属性怪兽的场合，暗属性） -/
  oneTribute : Option OneTribute := none
  /-- 「这张卡可以不用解放作召唤**·盖放**」：同样的条件成立的话，不解放也能盖放（ygopro 的 `EFFECT_SET_PROC`）。
  可变机兽 炮手龙 -/
  freeSet : Bool := false
  /-- 「自己场上有……存在的场合，这张卡不能通常召唤」（`State.normalBars`；盖放、反转召唤可以，ygopro 的
  `EFFECT_CANNOT_SUMMON`）：有一个条件（`Control.holds`）成立就不行。巨龙（自己场上有怪兽，里侧表示的也算） -/
  sumBars : List Control := []
  /-- 「……在场上只能有 1 张表侧表示存在」（`Sole`、`State.soleBars`） -/
  sole : Sole := .any
  /-- 「用这个方法召唤的话，这张卡原本的攻击力·守备力变成……」：不用解放的通常召唤、盖放（`freeSummon`）、召唤规则的
  特殊召唤（`proc`）时记进 `Monster.made`。可变机兽 炮手龙（1400/1000）、恶龙（1000/1200）、
  地狱大百足（只有攻击力，1300；守备力写原本的） -/
  madeStat : Option (Nat × Nat) := none
  /-- 「这张卡的攻击力变成作为素材（为上级召唤解放）的怪兽原本的攻击力……」（`ProcMade`）：上级召唤（表侧表示，
  `State.normalSummon`）、同调召唤、融合召唤（`State.extraSummon`、`Effect.fusion`）时按素材算一次。合成魔兽 加泽特、
  伟大魔兽 加泽特、朱罗纪伶盗龙、飞碟机人战士 -/
  matMade : ProcMade := .none
  /-- 「这张卡不能从卡组特殊召唤」：从卡组选怪兽特殊召唤的效果选不到（`State.pickMonster`；「任意数量的同名卡」
  （`Effect.swarm`）是按卡名、系列选的，没有这样的卡）。深夜急行骑士 -/
  noSpDeck : Bool := false
  /-- 「只在伤害步骤内」的攻击力变化（`BattleMod`，`State.battleMod`）。冲刺战士、蒸汽机人（两个）、正义盟军 风哮怪 -/
  inBattle : List BattleMod := []
  /-- 「陷阱卡以及场上的陷阱卡的效果不能发动。场上的陷阱卡的效果无效化」：这张卡表侧表示在场上的话（召唤之际的
  还不算），双方都不能发动陷阱卡（`State.trapLock`），场上表侧表示的陷阱卡的持续效果、结算的陷阱卡的效果无效
  （`State.trapsOff`）。人造人-念力震慑者 -/
  noTraps : Bool := false
  /-- 「战斗阶段中对方不能发动陷阱卡」：这张卡表侧表示在场上的话，战斗阶段里它的控制者的对方不能发动陷阱卡
  （`State.trapLock`）。漆黑的战士 狼人、幻影之龙 -/
  foeNoTrapsInBattle : Bool := false
  /-- 「双方不能特殊召唤（……以外的）怪兽」：这张卡表侧表示在场上的话（召唤之际的还不算），双方都不能特殊召唤
  这个誓约禁止的怪兽（`Oath.forbids`，`State.spLocks`、`State.maySpecial`）。虚无魔人（`{ noSpecial := true }`）、
  深渊之结界像（`spExcept := some { attrs := [.dark] }`）、曾被称为神的龟（攻击力 1800 以上的不能：
  `spExcept := some { maxAtk := some 1799 }`） -/
  spLock : Option Oath := none
  /-- `spLock` 只限制这张卡的控制者的对方（「对方不能特殊召唤怪兽」）。虚无之统括者 -/
  spLockFoe : Bool := false
  /-- 「这张卡召唤成功时，陷阱卡不能发动」：这张卡通常召唤成功的话，直到这次召唤成功的连锁结束（没有连锁的话双方都
  放弃了优先权为止），双方都不能发动陷阱卡（`State.noTrapChain`、`State.trapLock`；ygopro 的
  `Duel.SetChainLimitTillChainEnd`）。鹰眼、华丽的潜入工作员、侵略之炎、偷偷靠近的恶魔蝠鲼 -/
  sumNoTraps : Bool := false
  /-- 「这张卡攻击的场合，伤害步骤结束时变成守备表示」：这张卡攻击、进入了伤害步骤的话，伤害步骤结束时还在场上、
  表侧攻击表示的话变成表侧守备表示（`State.endDamageStep`）。长枪龙、巨斧龙人、光子粉碎者 -/
  defAfterAttack : Bool := false
  /-- 「这张卡攻击的场合，战斗阶段结束时变成守备表示」：这回合这张卡攻击、进入过伤害步骤的话（`Monster.battled`），
  战斗阶段结束时表侧攻击表示的话变成表侧守备表示（`State.endBattlePhase`）。「直到下次的自己回合的结束时不能把
  表示形式变更」：攻击过的怪兽这回合本来就不能手动改变表示形式。哥布林突击部队、哥布林精英部队 -/
  defAtBattleEnd : Bool := false
  /-- 「对方不能选择……作为攻击对象」（`Screen`，`State.screened`）。石龙、魔术女武神、冲锋陷阵的队长、指挥骑士 -/
  screen : Option Screen := none
  /-- 「……的场合，这张卡可以直接攻击」（`DirectCond`，`State.canDirect`）。钢钻龙、暗影杀手、火箭弹跳手、
  电子化芭蕾裙、冰结界的水影、永火弓手、元素英雄 水手侠 -/
  directIf : Option DirectCond := none
  /-- 「这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动」：这张卡是这个战斗阶段最后宣言攻击的怪兽
  （`State.lastAttacker`），表侧表示在场上的话，它的控制者的对方不能发动魔法·陷阱卡（`State.stLock`；只是卡的发动，
  怪兽的效果不算）。ygopro 的条件是 `Duel.GetAttacker()==e:GetHandler()`：`core.attacker` 在攻击结束以后也不清空，
  直到下一次攻击宣言或者战斗阶段结束，所以伤害步骤之后、下一次攻击宣言之前也不能发动。古代的机械巨人、古代的机械士兵 -/
  noSTOnAttack : Bool := false
  /-- 「这张卡在通常召唤的回合不能攻击」：这回合通常召唤成功的话（`Monster.normalUp`）不能宣言攻击
  （`State.attackBlocked`）；盖放、特殊召唤的不受限制。ygopro 是召唤成功时给这张卡加上 `EFFECT_CANNOT_ATTACK`：
  这张卡的效果之后被无效的话这个效果也无效（`MonsterSpec.strip`）。过迟的兽人 -/
  lateAttack : Bool := false
  /-- `lateAttack` 在变成表侧表示的回合（反转召唤、用效果翻开：`Monster.flipUp`、`Monster.turnedUp`）也是。
  幻奏的音女 欧佩拉（「这张卡在通常召唤·反转的回合不能攻击」） -/
  lateFlip : Bool := false
  /-- 「……的怪兽不能攻击」（`AtkLock`）：这张卡表侧表示在场上的话，满足条件的怪兽不能宣言攻击（`State.monsterBlocked`）。
  巨角猛犸（对方这回合召唤、盖放、反转召唤、特殊召唤的怪兽：`f := { side := some .opp, fresh := true }`） -/
  lockAttack : Option AtkLock := none
  /-- 「自己场上的……怪兽可以直接攻击」：这张卡表侧表示在场上的话，自己场上满足它的怪兽（看现在的等级）都可以直接攻击
  （`State.led`）。海皇的龙骑队（3 星以下的海龙族） -/
  leads : Option CardFilter := none
  /-- 「只要场上有……存在，这张卡在同 1 次的战斗阶段中可以作 2 次攻击」：双方的魔法与陷阱区（场地区域）里有
  表侧表示的这个卡名的卡的话，这回合可以攻击 2 次（`State.maxAttacks`；ygopro 的 `Duel.IsEnvironment`）。
  人鱼骑士（「海」） -/
  twiceWith : Option String := none
  /-- 「这张卡攻击后，对方场上有怪兽存在的场合，只再 1 次可以继续攻击」：对方场上有怪兽的时候可以攻击 2 次
  （`State.maxAttacks`；ygopro 是 `EFFECT_EXTRA_ATTACK` 加条件）。三子太阳 赫利俄斯 -/
  twiceFoe : Bool := false
  /-- 「这张卡可以向对方场上的全部怪兽各作 1 次攻击」（`State.allows`；ygopro 的 `EFFECT_ATTACK_ALL`）。阿修罗、
  元素英雄 荒野锯齿侠、贵甲螳螂 -/
  attackAll : Bool := false
  /-- `attackAll` 只能向这样的怪兽各作 1 次攻击（「可以向对方场上的特殊召唤的怪兽全部各作 1 次攻击」）。普通的那一次
  攻击可以选别的怪兽，不过选了的话（直接攻击也是）这个战斗阶段就不能再这样攻击（`State.slights`；ygopro 的
  `attack_all_target_check`）。星尘充能战士、急袭猛禽-起翼猎鹰 -/
  sweeps : Came := .any
  /-- 「这张卡向守备表示怪兽攻击的场合，伤害步骤结束时只再 1 次可以继续攻击」（`State.rerun`；不是发动的效果），
  自己墓地满足这个条件的时候。双剑破坏者（没有条件）、熔岩双杀手（自己墓地的「熔岩」怪兽 2 只以上） -/
  rerun : Option GraveCond := none
  /-- 自己墓地满足这个条件的时候有贯穿（`State.piercingOf`）。熔岩双杀手（自己墓地的「熔岩」怪兽 3 只以上） -/
  pierceIf : Option GraveCond := none
  /-- 「自己的战斗阶段，自己场上有可以攻击的这个卡名的怪兽存在的场合，这个卡名以外的怪兽不能攻击」（`State.crowded`）。
  究极恐兽 -/
  attackFirst : Bool := false
  /-- 「这张卡给与对方的战斗伤害变成一半」（`Monster.deals`；小数舍去）。雷帝神 -/
  halfDeals : Bool := false
  /-- 「这张卡进行战斗的场合，对方受到的战斗伤害变成 0」（`Monster.deals`；ygopro 的 `EFFECT_NO_BATTLE_DAMAGE`）。
  神机王 乌尔 -/
  noDeals : Bool := false
  /-- 「这张卡进行的战斗中自己受到的战斗伤害变成一半」（`Monster.battleDamage`；小数舍去）。光子法阵师 -/
  halfTakes : Bool := false
  /-- 「这张卡不能选择怪兽作为攻击对象」：只能直接攻击（ygopro 的 `EFFECT_CANNOT_SELECT_BATTLE_TARGET`；
  `State.attack`）。因幡之白兔（和 `directAttack` 一起） -/
  onlyDirect : Bool := false
  /-- 「这张卡可以攻击的场合必须作出攻击」（`State.mustAttack`、`State.mustReplay`；ygopro 的 `EFFECT_MUST_ATTACK`）。
  机巧兵 二三六、机巧商人 一七七 -/
  mustAttack : Bool := false
  /-- 「这张卡不能直接攻击」（`NoDirect`、`Monster.directBarred`）。暗黑英雄 尸魔侠、No.17 海恶龙（没有素材的时候） -/
  noDirect : Option NoDirect := none
  /-- 「这张卡的控制权不能变更」（`Monster.steady`；ygopro 的 `EFFECT_CANNOT_CHANGE_CONTROL`）：表侧表示、效果没有被
  无效的时候。植物狮子、盲信的哥布林、荷鲁斯之黑炎龙 LV4、奇袭的又佐 -/
  steady : Bool := false
  /-- 战斗破坏的怪兽的效果无效（`Hush`）。冥界的魔王 哈·迪斯、古代的机械兽 -/
  hush : Option Hush := none
  /-- 「……的场合才能攻击」（`AtkNeed`、`State.atkNeedOk`）。绝对服从魔人、光子斩击者、巨龙 -/
  atkNeed : Option AtkNeed := none
  /-- 有「这张卡反转的场合」的效果，但是不是反转怪兽（`MonsterSpec.isFlip`；ygopro 没有 `TYPE_FLIP`）。雪人食人怪 -/
  notFlip : Bool := false
  /-- 「这张卡不能从墓地特殊召唤」（`Card.canRevive`；ygopro 的 `EFFECT_SPSUMMON_CONDITION`，范围是墓地）。冥界的魔王 哈·迪斯 -/
  noRevive : Bool := false
  /-- 持续效果「对方不能发动……」（`Hold`，`State.monGag`）。暗黑之侵略者（速攻魔法卡）、机械猎犬、自然竹笋、永火兽、
  宝石骑士·橙黄晶 -/
  hold : Option Hold := none
  /-- 「这张卡通常召唤成功的回合，对方不能发动……」：通常召唤成功的时候给对方的 `Player.gags` 加上
  （`State.summonSuccess`）；不是发动的效果，召唤成功时对方就已经不能发动了。雪暴公主（魔法·陷阱卡）、躲避龙（反击陷阱卡） -/
  sumGag : Option Gag := none
  /-- 「这张卡的通常召唤不会被无效」：通常召唤的时候不打开召唤之际的窗口（`State.negatable`）。躲避龙 -/
  sureSummon : Bool := false
  /-- 「……的场合才能把这个效果发动和处理」（`Need`，`State.needOff`）：这只怪兽唯一要发动的效果（起动、诱发、诱发即时效果，墓地发动的效果，
  把自己特殊召唤的效果）发动时和结算时都要满足的条件 -/
  need : Need := {}
  deriving Repr, DecidableEq

/-- 场地魔法、永续魔法的「只在伤害计算时」的攻击力·守备力变化（`Aura.clash`，`State.clashMods`）：伤害步骤里
（`AttackStep.damageCalc`）攻击对方怪兽的这次战斗（直接攻击没有），战斗的一只表侧表示的怪兽满足 `f`、`role`，
另一只满足 `foe`（`MonsterFilter.side` 都从这张卡的控制者看），`weaker` 为真时还要攻击力比另一只低的话，
它的攻击力上升 `atkUp`、下降 `atkDown`，守备力下降 `defDown`。
ygopro 是 `PHASE_DAMAGE_CAL` 的 `EFFECT_UPDATE_ATTACK`；比攻击力的时候两只都不算这种变化（`State.atkNoClash`）。
摩天楼（「元素英雄」攻击攻击力更高的怪兽，1000）、暗黑都市（「命运英雄」）、亚马逊的斗志（自己的「亚马逊」）、
紫炎的霞城（攻击「六武众」的怪兽下降 500）、异界空间-A地带（和自己的「外星」怪兽战斗的对方怪兽下降 300） -/
structure Clash where
  f : MonsterFilter := {}
  /-- `some true`：要是攻击的怪兽；`some false`：要是攻击对象；`none`：哪一只都可以 -/
  role : Option Bool := none
  /-- 战斗的另一只怪兽要满足的条件（`none`：没有条件） -/
  foe : Option MonsterFilter := none
  /-- 要比战斗的另一只怪兽的攻击力低 -/
  weaker : Bool := false
  /-- 战斗的另一只怪兽要是里侧守备表示。破坏城壁的大枪 -/
  down : Bool := false
  atkUp : Nat := 0
  atkDown : Nat := 0
  defDown : Nat := 0
  deriving Repr, DecidableEq

/-- 场地魔法、装备魔法的「不能发动……」是哪一方、什么时候（`Aura.gag`，`State.gagFor`；条件从这张卡的控制者看） -/
inductive GagFor where
  /-- 自己场上满足 `f` 的表侧表示怪兽进行战斗的场合（`State.fought`），对方。雾动阵·输力 -/
  | battles (f : MonsterFilter)
  /-- 只有自己场上有满足 `f` 的表侧表示怪兽的场合，对方；自己场上没有的场合，自己。魔法族之里（魔法师族） -/
  | only (f : MonsterFilter)
  /-- 场上的怪兽数量比另一方多的一方。魔钟洞 -/
  | more
  /-- 装备的怪兽攻击的场合，直到伤害步骤结束，对方。宣言攻击的时候记下（`State.wieldGags`、`State.mutes`），之后这张卡离开了也
  照样不能发动。大日细丝 -/
  | wielder
  deriving Repr, DecidableEq

/-- 留在场上的卡（永续、装备、场地魔法，永续陷阱）的持续效果。
装备卡和取对象的永续陷阱只作用于它连着的那只怪兽（条件 `f` 不用），其他的作用于满足 `f` 的所有表侧表示怪兽。 -/
inductive Aura where
  /-- 攻击力上升 `atkUp`、下降 `atkDown`，守备力上升 `defUp`、下降 `defDown`；`piercing` 为真时得到贯穿。
  草原、海、传说之剑、混沌护盾 -/
  | stats (f : MonsterFilter) (atkUp atkDown defUp defDown : Nat) (piercing : Bool := false)
  /-- 不能宣言攻击。超重力网、除虫网、和平使者。装备卡（`SetCard.attached`）只对装备的怪兽：麻痹药、诅咒之面具 -/
  | noAttack (f : MonsterFilter)
  /-- 不能攻击，也不能改变表示形式；攻击力下降 `atkDown`。六芒星之咒缚、暗之咒缚 -/
  | bind (atkDown : Nat)
  /-- 「场上的其他的陷阱卡的效果无效化」（`State.trapsOff`）。王宫的通告 -/
  | negateTraps
  /-- 装备的怪兽可以直接攻击（`State.auraDirect`；装备的怪兽在这张卡的控制者场上时）。流星弓-烈焰、光学迷彩铠甲 -/
  | direct
  /-- 装备的怪兽不会被战斗破坏（`State.shielded`）。雾化 -/
  | battleProof
  /-- 装备的怪兽的攻击力（`p.dfn` 为真时守备力也）上升（`p.down` 为真时下降）：这张卡的控制者看来的张数 × `p.n`
  （`State.auraPer`）。团结之力（自己场上的表侧表示怪兽，800）、魔导师之力（自己场上的魔法·陷阱卡，500） -/
  | per (p : StatPer)
  /-- 装备的怪兽在同 1 次的战斗阶段中可以攻击 2 次（`State.maxAttacks`）。闪光之双剑-雷震 -/
  | twice
  /-- 装备的怪兽在同 1 次的战斗阶段中最多 2 次可以向怪兽攻击（`State.auraPair`、`State.allows`；ygopro 的
  `EFFECT_EXTRA_ATTACK_MONSTER`）。未界域捕缚作战、星际仙踪-光线剑 -/
  | pair
  /-- 装备的怪兽进行的战斗中这张卡的控制者不受战斗伤害（装备的怪兽要在这张卡的控制者场上）；`both` 为真的话双方都不受战斗伤害
  （`State.peaceful`）。盾牌猛击、龙盾甲（`both`） -/
  | peace (both : Bool := false)
  /-- 「只在伤害计算时」的攻击力·守备力变化（`Clash`，`State.clashMods`）。摩天楼、紫炎的霞城、异界空间-A地带 -/
  | clash (c : Clash)
  /-- 满足 `f` 的表侧表示怪兽（装备卡：装备的怪兽）有保护 `w`（`State.warded`）。超量遮护罩 -/
  | ward (f : MonsterFilter) (w : Ward)
  /-- 按条件、按张数的攻击力·守备力变化（`Flux`，`State.flux`；装备卡：只对装备的怪兽）。联合军、强者的苦痛、地狱联盟 -/
  | flux (x : Flux)
  /-- 满足条件的怪兽不受一些效果影响（`Exempt`，`State.immuneTo`；装备卡：只对装备的怪兽）。绝对魔法禁止区域 -/
  | exempt (e : Exempt)
  /-- 「把满足 `f` 的 1 只怪兽解放，7 星以上的怪兽可以上级召唤（盖放）」：这张卡的控制者手卡的每只 7 星以上的怪兽都有
  （`State.oneWays`）。上级召唤力（5 星以上的怪兽） -/
  | oneTribute (f : CardFilter)
  /-- `w` 的一方不能发动 `g` 里的卡和效果（`State.auraGag`）。魔法族之里、雾动阵·输力、魔钟洞 -/
  | gag (w : GagFor) (g : Gag)
  /-- 场上的怪兽数量比另一方多的一方不能宣言攻击（`State.auraBlocked`；和和平使者一样只是不能「宣言」）。魔钟洞 -/
  | moreNoAttack
  /-- 这张卡的控制者场上有怪兽（里侧表示的也算）的话，不受战斗伤害（`State.calmed`）。灵魂障壁 -/
  | calm
  /-- 装备的怪兽战斗破坏的对方怪兽的效果无效（`State.hushes`，和 `Hush` 一样）。破邪之大剑-黄昏 -/
  | hush
  /-- 「对方不能选择满足 `f` 的怪兽作为攻击对象」（`State.screened`，和 `Screen` 一样；都是这张卡的控制者场上的怪兽）；`ifs`：只在
  场上有……的时候；`zero`：只管现在的攻击力是 0 的怪兽。棉花糖的眼镜（自己场上有「棉花糖」的时候，「棉花糖」以外的怪兽）、
  零零封锁（攻击力 0 的表侧攻击表示怪兽）；`sole`：「不能选择……以外作为攻击对象」，也不能直接攻击（`State.directSealed`）。
  棉花糖的眼镜 -/
  | screen (f : MonsterFilter) (ifs : Option Control := none) (zero : Bool := false) (sole : Bool := false)
  /-- 满足 `f` 的怪兽（这张卡的控制者看来）不能改变表示形式（`State.positionLocked`：只是不能手动改变，效果照样能改变）。
  重力之斧-咆哮（对方场上的怪兽，里侧表示的也算；是装备卡，但不只是装备的怪兽）；`worn`：只是装备的怪兽，
  变形斗士·修复装置 -/
  | fixed (f : MonsterFilter) (worn : Bool := false)
  /-- 战斗的怪兽里有满足 `f` 的（有几只算几次），对玩家的战斗伤害的变化 `t`（`State.tolls`；不是对怪兽的效果，
  「不受效果影响」的怪兽也一样）。心眼之祭殿、断层地带（守备表示的岩石族怪兽被攻击）、天空的圣域（天使族怪兽） -/
  | toll (f : MonsterFilter) (t : Toll)
  deriving Repr, DecidableEq

/-- 卡的种类 -/
inductive CardKind where
  /-- 怪兽卡 -/
  | monster (spec : MonsterSpec)
  /-- 魔法卡：发动时的效果 `effect`，代价 `cost`，留在场上时的持续效果 `auras` -/
  | spell (type : SpellType) (effect : Effect) (cost : Cost := .none) (auras : List Aura := [])
  /-- 陷阱卡：能发动的时点 `trigger`，发动时的效果 `effect`，代价 `cost`，留在场上时的持续效果 `auras` -/
  | trap (type : TrapType) (trigger : Trigger) (effect : Effect) (cost : Cost := .none)
      (auras : List Aura := [])
  deriving Repr, DecidableEq

/-- 「基本分……的场合才能发动」（`Card.ifLP`，`LPCond.holds`）：`a` 是发动的一方的基本分，`b` 是对方的 -/
inductive LPCond where
  /-- `a ≥ n`。古之叶（9000 以上） -/
  | mineAtLeast (n : Nat)
  /-- `b ≥ n`。死亡流星（「比 3000 多」：3001） -/
  | oppAtLeast (n : Nat)
  /-- `b ≤ n`。英豪礼物（2000 以下） -/
  | oppAtMost (n : Nat)
  /-- `b ≥ a + n`：对方的基本分比自己多 `n` 以上。对活路的希望（1000） -/
  | behind (n : Nat)
  /-- 双方的基本分相差 `n` 以上。生命转换（8000） -/
  | gap (n : Nat)
  deriving Repr, DecidableEq

/-- 场上的魔法陷阱卡的效果在哪个阶段能发动（`FieldFx.time`、`State.fieldTime`） -/
inductive FieldTime where
  | any
  /-- 主要阶段（哪一方的都可以）。烙印之兽 -/
  | main
  /-- 自己的主要阶段或者对方的战斗阶段。神星波动 -/
  | mainOrFoeBattle
  deriving Repr, DecidableEq

/-- 表侧表示在场上的魔法陷阱卡（永续魔法、永续陷阱、场地魔法）自己的效果（`Card.fieldFx`、`Action.activateField`、
`State.activateField`）：发动之后这张卡留在场上，是魔法·陷阱卡的效果，不是卡的发动（`Link.spellFx`）。
时点 `trigger` 是 `Trigger.main` 的是起动效果：自己的主要阶段、开放状态下发动，咒文速度 1（木乃伊的呼声、质量加速器）；
`Trigger.free` 的是诱发即时效果：咒文速度 2，和速攻魔法一样的时点，对方的回合也能发动（水遁封印式、零式魔导粉碎机）。
先支付代价 `cost`（不能是把场上的魔法陷阱卡送去墓地，`Cost.fieldOk`），再选对象。
结算时这张卡已经不在场上了、效果被无效了的话不处理（`State.baseOff`；ygopro 的 `CHAIN_CONTINUOUS_CARD`） -/
structure FieldFx where
  trigger : Trigger := .main
  effect : Effect
  cost : Cost := .none
  /-- 代价是「从手卡送去墓地」，不是「丢弃」（和 `Card.sendCost` 一样）。水遁封印式、女武神的契约书 -/
  send : Bool := false
  /-- 「自己场上没有怪兽存在的场合」。木乃伊的呼声、物体显形 -/
  noMonsters : Bool := false
  /-- 「对方场上有怪兽存在的场合」。物体显形、金刚真力 -/
  oppMonsters : Bool := false
  /-- 结算时也要满足 `noMonsters`、`oppMonsters`、`noHand`、`ifControl`，不满足的话不处理效果。木乃伊的呼声（「发动时和效果处理时」）、
  金刚真力、天法院；物体显形不看 -/
  still : Bool := false
  /-- 「自己场上有……存在的场合」（`Control`；结算时看不看由 `still` 决定）。烙印之兽、天法院（结算时也看） -/
  ifControl : List Control := []
  time : FieldTime := .any
  /-- 这张卡的这个效果 1 回合 1 次（`SetCard.spent`） -/
  once : Bool := false
  /-- 「这个卡名的这个效果 1 回合只能使用 1 次」（`Ability.field`）。地狱门的契约书 -/
  nameOnce : Bool := false
  /-- 「这个卡名的这个效果在同一连锁上只能发动 1 次」。长眠不醒的噩梦 -/
  chainOnce : Bool := false
  /-- 这张卡的这个效果在同一连锁上只能发动 1 次，另一张同名卡可以再发动（ygopro 的 `EFFECT_COUNT_CODE_CHAIN`、
  `STATUS_CHAINING`）。光道防护罩、火焰壁 -/
  chainSelf : Bool := false
  /-- 盖放的这张卡发动的同时不能用这个效果（脚本的条件是 `not e:GetHandler():IsStatus(STATUS_CHAINING)`）。火焰壁 -/
  apart : Bool := false
  /-- 「自己手卡是 0 张的场合」（和 `noMonsters` 一样，结算时看不看由 `still` 决定）。弱者的意志 -/
  noHand : Bool := false
  /-- 是诱发效果（`FieldTrig.fx`）：时点。表侧表示在场上的话到了时点诱发（`State.notice`），不能自己发动；盖放的永续陷阱在这个
  时点发动的话可以同时用它（`State.setWith`） -/
  on : Option FieldWhen := none
  deriving Repr, DecidableEq

/-- 发动一次用掉多少 `Player.effectsLeft`：和 `Rise.units` 一样 -/
def FieldFx.units (f : FieldFx) : Nat := 1 + f.effect.units

/-- 表侧表示在场上的魔法陷阱卡的诱发效果（`Card.fieldTrig`）：场上有满足 `when` 的事发生（`State.notice`）的话诱发，
和怪兽的诱发效果一起组成连锁（`Pend`，咒文速度 1）；结算时这张卡不在场上了、效果被无效了的话不处理（`State.baseOff`）。
选发效果在伤害步骤里不诱发（ygopro：没有 `EFFECT_FLAG_DAMAGE_STEP`（`damage`）的 `EFFECT_TYPE_TRIGGER_O` 在伤害步骤
不能发动，`EFFECT_TYPE_TRIGGER_F` 可以） -/
structure FieldTrig where
  «when» : FieldWhen
  effect : TrigEffect
  /-- 「可以……」 -/
  optional : Bool := false
  /-- 「……时，可以……」，会错过时点（`Pend.canMiss`；ygopro 里没有 `EFFECT_FLAG_DELAY` 的选发效果）。生还的宝札 -/
  canMiss : Bool := false
  /-- 这张卡的这个效果 1 回合 1 次（`SetCard.spent`）。不死式冥界炮、电气大炮 -/
  once : Bool := false
  /-- 「这个卡名的这个效果 1 回合只能使用 1 次」（`Ability.trigger`）。光之继承、一点着地 -/
  nameOnce : Bool := false
  /-- 「自己手卡是 0 张的场合」：诱发时和结算时都看。弱者的意志 -/
  noHand : Bool := false
  /-- 选发效果在伤害步骤里也能发动（ygopro 的 `EFFECT_FLAG_DAMAGE_STEP`）。电脑网恢复 -/
  damage : Bool := false
  /-- 「自己场上有……存在的场合」（`Control`；只在诱发时看）。二重防御者（表侧守备表示怪兽 2 只以上） -/
  ifControl : List Control := []
  /-- 发动的代价（`Pend.cost`；永续魔法、场地魔法才有：盖放的永续陷阱发动的同时用的话不看它，`FieldTrig.fx`）。
  无视加护（墓地 1 只昆虫族怪兽除外）、星守之结界（手卡 1 张「星骑士」卡送去墓地） -/
  cost : IgnCost := .none
  deriving Repr, DecidableEq

/-- 诱发效果当作场上的魔法陷阱卡自己的效果（`FieldFx`）的样子：连锁上记着的（`Base.fx`），盖放的永续陷阱发动的同时用的 -/
def FieldTrig.fx (t : FieldTrig) : FieldFx :=
  { trigger := .free, effect := t.effect.toEffect, once := t.once, nameOnce := t.nameOnce, noHand := t.noHand,
    still := t.noHand, ifControl := t.ifControl, on := some t.when }

/-- 诱发、发动一次用掉多少 `Player.effectsLeft`：诱发 1 次（`State.noticeOne`），发动和 `FieldFx.units` 一样，
有代价的再加 1 次（`Pend.units`） -/
def FieldTrig.units (t : FieldTrig) : Nat := 1 + t.fx.units + (!t.cost.free).toNat

/-- 一张卡（在手卡、卡组、墓地或者除外状态） -/
structure Card where
  name : String
  kind : CardKind
  /-- 属于哪些系列（字段，比如元素英雄 `"Elemental HERO"`、卡通 `"Toon"`），怪兽卡、魔法陷阱卡都有。
  系列名用英文，由导入器按卡牌数据填（中文数据没有系列字段） -/
  series : List String := []
  /-- 「这个卡名的卡 1 回合只能发动 1 张」（魔法陷阱卡，比如篝火）：发动过一张，这回合就不能再发动同名卡了
  （发动被无效的话这次不算） -/
  once : Bool := false
  /-- 「发动的回合，自己不能……」（魔法陷阱卡） -/
  oath : Oath := {}
  /-- 「自己场上没有怪兽的场合才能发动」（魔法陷阱卡；只在发动时看，结算时不看）。独奏的第1乐章 -/
  ifNoMonsters : Bool := false
  /-- 「对方场上有怪兽的场合才能发动」（魔法陷阱卡；只在发动时看）。我我我学园的紧急联络网（「只有对方场上才有怪兽
  存在的场合」：和 `ifNoMonsters` 一起） -/
  ifOppMonsters : Bool := false
  /-- 「自己场上有……的场合才能发动」（魔法陷阱卡；只在发动时看）：每个条件都要满足（`Control.holds`）。
  千把刀（自己场上有表侧表示的「黑魔术师」）、我我我电击（「我我我」怪兽）、暗黑灭绝切割（暗属性怪兽 3 只以上）、
  极炎舞-「辰斗」（「炎星」怪兽和「炎舞」魔法陷阱卡）、王家长眠之谷的王墓（场上有「守墓」怪兽和「王家长眠之谷」） -/
  ifControl : List Control := []
  /-- 「自己手卡 0 张的时候才能发动」（魔法陷阱卡；只在发动时看）。魔力爆发 -/
  ifNoHand : Bool := false
  /-- 「基本分……的场合才能发动」（魔法陷阱卡；只在发动时看，支付代价之前）。死亡流星、古之叶、英豪礼物、生命转换、
  对活路的希望 -/
  ifLP : Option LPCond := none
  /-- 「墓地有（没有）……的场合才能发动」（魔法陷阱卡；只在发动时看，支付代价之前）。墓地墓地的怨恨、狡猾的落穴 -/
  ifGrave : Option GraveCond := none
  /-- 「那只怪兽破坏时，这张卡破坏」（连着怪兽的永续陷阱卡）：那只怪兽不是被破坏而离场（被除外、回到手卡、被解放、
  作为素材）的话，这张卡不连着怪兽留在场上（`SetCard.staysOn`）。六芒星之咒缚；暗之咒缚（「那只怪兽离场时」）不是 -/
  staysOnLeave : Bool := false
  /-- 正规召唤过（怪兽卡）：在场上出现过的怪兽离场时是真（`Monster.toCard`），加入手卡时变回假（`Card.reset`）。
  仪式怪兽（`MonsterSpec.ritual`）只有这样的才能用效果特殊召唤（`Card.canSpecial`；和 ygopro 的 `STATUS_PROC_COMPLETE`
  一样：送去墓地、除外还记着，回到手卡、卡组就没有了） -/
  proper : Bool := false
  /-- 代价是「从手卡送去墓地」，不是「丢弃」（魔法陷阱卡的 `Cost.discard`）：送去墓地的卡的「被丢弃时」的效果
  （`TrigWhen.discarded`）不诱发。ygopro 里这样的代价是 `REASON_COST`，没有 `REASON_DISCARD`。
  卡片反转者、电脑网挖矿、疾行机人刮刮乐、魔法再生 -/
  sendCost : Bool := false
  /-- 「从以下效果选择 1 个发动」（魔法陷阱卡）的第 2 个起的效果（第 1 个是 `kind` 里的）：发动时选
  （对象 `Target.alt`、`Target.altAt`，`Card.pick`），连锁上记着选的那个效果。隐居者的猛毒药、闪电风暴、治安战警队对决 -/
  alt : List Effect := []
  /-- 「自己场上没有表侧表示的卡存在的场合才能发动」（魔法陷阱卡；只在发动时看）：自己的怪兽区、魔法与陷阱区
  （场地区、灵摆区也在这里）都没有表侧表示的卡。闪电风暴 -/
  ifNoFaceUp : Bool := false
  /-- 「对方手卡是 `n` 张的场合才能发动」（`State.condOk`；正好 `n` 张）。惩罚游戏！（4 张） -/
  ifOppHand : Option Nat := none
  /-- 取对象的永续陷阱卡（`Effect.attach`）：结算时效果被无效（`State.trapsOff`）也连着对象（ygopro 的
  `EFFECT_FLAG_CONTINUOUS_TARGET`：这样的效果被无效也处理「连着对象」那一步；只是连着的怪兽不受影响，
  直到效果不再无效）。暗之咒缚；六芒星之咒缚不是：被无效的话不连着怪兽留在场上 -/
  keepsTarget : Bool := false
  /-- 魔法陷阱卡的墓地发动的效果（`GraveFx`；怪兽卡的在 `MonsterSpec.graveFx`，见 `Card.graveAbility`）。
  银河旋风、疾行再生、月华香、技能继承 -/
  graveFx : Option GraveFx := none
  /-- 表侧表示在场上的这张魔法陷阱卡自己的效果（`FieldFx`；第几个就是 `Action.activateField` 的 `k`）。
  木乃伊的呼声、水遁封印式；召魔装着有两个 -/
  fieldFx : List FieldFx := []
  /-- 表侧表示在场上的这张魔法陷阱卡的诱发效果（`FieldTrig`）。生还的宝札、猛毒之牙；超级运动员体育场有两个 -/
  fieldTrig : List FieldTrig := []
  /-- 「从场上离开的场合除外」的怪兽离场之后变成的卡（`Monster.outcast`）：放到哪里都马上除外（`State.outcast`） -/
  outcast : Bool := false
  /-- 效果无效了的怪兽变成的墓地里的卡（`Monster.dulled`）：从墓地把自己特殊召唤的效果（`Rise`）不处理（`some true` 的话
  也不能发动），墓地里的卡名不变（`Card.buried`）。加入手卡、回到卡组、特殊召唤的话就没有了（`Card.reset`；
  ygopro 的 `RESET_TOHAND`、`RESET_TODECK`、`RESET_TOFIELD`，没有 `RESET_TOGRAVE`） -/
  dull : Option Bool := none
  /-- 这回合开始时就在墓地里的卡（`State.setup` 记下，离开墓地加入手卡、回到卡组时去掉，`Card.reset`）：
  「这张卡送去墓地的回合」以外（`GraveFx.notFresh`）。这回合送去墓地的卡都是新的卡（离场的怪兽变成的卡、
  发动的卡、丢弃的卡都没有这个记号） -/
  old : Bool := false
  /-- 魔法陷阱卡从场上送去墓地时诱发的效果（`LeaveFx`；见 `Card.leaveAbility`）。黑项链、风魔手里剑、魔术咒文书 -/
  leaveFx : Option LeaveFx := none
  /-- 魔法陷阱卡「这张卡被除外的场合」的诱发效果（怪兽卡的在 `MonsterSpec.exile`，见 `Card.exile`）。迪亚贝尔的友爱 -/
  exileFx : Option Burial := none
  /-- 和特殊召唤的怪兽怎么连着（`Bond`；只对 `SetCard.binds` 的卡有意义）。过早的埋葬、再融合、苏生之魂、正统的血统 -/
  bond : Bond := {}
  /-- 「不能对应这张卡的发动把……发动」（魔法陷阱卡；`ChainLimit`）。冥王结界波、封魔之矢 -/
  limit : ChainLimit := {}
  /-- 「这张卡的发动后，直到回合结束时对方受到的全部伤害变成 0」：这张卡的效果处理完的时候，对方得到这样的保护
  （`State.spareFoe`；发动被无效、效果被无效的话没有；ygopro 的脚本要是卡的发动才有：
  `e:IsHasType(EFFECT_TYPE_ACTIVATE)`）。冥王结界波、削命的宝札、土俵间际 -/
  mercy : Bool := false
  /-- 「把……特殊召唤，把攻击对象转换为那只怪兽进行伤害计算」（陷阱卡；`Lure`）。通向进化的吊桥 -/
  lure : Option Lure := none
  /-- 接着处理的效果（魔法陷阱卡；`Follow`）。最古式念导、本阵强袭 -/
  follow : Option Follow := none
  /-- 速攻魔法卡只在这个时点能发动（`State.condOk`；陷阱卡的时点在 `kind` 里）。我身作盾、盗壶者 -/
  timing : Option Trigger := none
  /-- 只能在主要阶段发动（双方的都可以；`State.condOk`）。秘异三变联体的产声 -/
  mainOnly : Bool := false
  /-- 「这个卡名的各效果 1 回合各能使用 1 次」的卡，模型里只有发动这一个效果（别的效果在结束阶段），或者「这个卡名的这个
  效果 1 回合只能使用 1 次」说的是发动时的效果：发动被无效了也算用过（`Card.refunds`）。魔女术的创造、白之烙印、
  影灵衣的返魂术 -/
  usedUp : Bool := false
  /-- 怪兽从手卡发动的效果（`MonsterSpec.handTrap`，要有 `once`）和它别的效果 1 回合只能有 1 次使用其中任意 1 个：和从手卡
  把自己特殊召唤的效果一起数（淘气仙星·卡罗贝恩），和它在场上发动的诱发即时效果也一起数。用过别的就不能从手卡发动、不能把自己
特殊召唤（`State.shareUsed`、`State.riseOk`），从手卡发动过就不能用别的（`Card.lockKey`）。
「被除外的场合」的效果也一起数的见 `Card.sharing` -/
  share : Bool := false
  /-- 发动之后这张卡成为超量素材（魔法陷阱卡）：处理完的时候重叠在对象的怪兽（`Under.me`）、它特殊召唤的怪兽下面，不送去墓地
  （`State.hangsOn`、`State.settle`；没有那只怪兽的话照常送去墓地）。叠光再生（对象）、超量苏生、
  升阶魔法-幻影骑士团的出击（特殊召唤的怪兽） -/
  hangs : Bool := false
  /-- 「发动后这张卡不送去墓地，直接盖放」（魔法陷阱卡）：处理完的时候在自己场上盖放（`State.endLink`；这回合不能再发动）。
  发动、效果被无效的话照常送去墓地。废铁稻草人 -/
  resets : Bool := false
  /-- 魔法陷阱卡的发动「……的场合才能发动和处理」（`Need`，`State.needOff`；怪兽卡的在 `MonsterSpec.need`，场上的魔法陷阱卡自己的效果
  看 `FieldFx.still`）。D-精神 -/
  need : Need := {}
  /-- 特殊召唤的怪兽以作为代价离场（丢弃）的那只怪兽为基准（魔法陷阱卡；`Card.tied`）：发动时那样的怪兽就要有。
  孵化、突然变异、爆裂模式 -/
  tie : Option Tie := none
  /-- 发动这张卡的效果的数值按代价算（`Meter`，`Card.eval`）。奇策 -/
  meter : Option Meter := none
  deriving Repr, DecidableEq

/-- 这张卡的「发动和处理时都要满足的条件」：怪兽的，或者魔法陷阱卡的发动的 -/
def Card.needs (c : Card) : Need :=
  match c.kind with
  | .monster spec => spec.need
  | _ => c.need

/-- 这回合的一次特殊召唤：特殊召唤时的样子（`Monster.toCard`）和召唤的方法 -/
structure Special where
  card : Card
  how : SpHow
  deriving Repr, DecidableEq

/-- 怪兽在场上的哪个格子。每一方有 5 个主要怪兽区；两个额外怪兽区在双方之间，
左边的在回合玩家的第 1 格（从 0 数起）的上面、对手的第 3 格的上面，右边的在回合玩家的第 3 格、对手的第 1 格的上面 -/
inductive Zone where
  /-- 主要怪兽区，不记在第几格（不是连接怪兽的怪兽；见 `Basic.lean` 开头的「简化」） -/
  | main
  /-- 主要怪兽区的第 `c` 格（从控制者看从左往右，0～4）：连接怪兽 -/
  | col (c : Nat)
  /-- 额外怪兽区：`right` 为假是左边的，为真是右边的（都从回合玩家看） -/
  | emz (right : Bool)
  deriving Repr, DecidableEq

/-- 怪兽自己的效果给自己的攻击力·守备力变化（`Monster.own`、`Effect.grow`） -/
structure OwnStat where
  atkUp : Nat := 0
  atkDown : Nat := 0
  defUp : Nat := 0
  defDown : Nat := 0
  deriving Repr, DecidableEq

/-- 「攻击力变成……」（`Monster.fatk`、`Monster.fdfn`；ygopro 的 `EFFECT_SET_ATTACK_FINAL`）：变成 `n`；`seen` 是那时场上
表侧表示的卡的编号（这只怪兽自己也在里面），它们的持续效果不再算进去，之后才来的卡的照样算（ygopro 按效果的编号从小到大算，
`EFFECT_SET_ATTACK_FINAL` 把前面的都清零）。`own` 是它自己的效果给的，效果被无效时消失 -/
structure Fix where
  n : Nat
  seen : List Nat := []
  own : Bool := false
  /-- 到什么时候消失（`SetStat.till`；`none` 是直到回合结束）。消失以后，这之前的上升下降也不回来（ygopro 登记
  `EFFECT_SET_ATTACK_FINAL` 时就把它们去掉了，`card::add_effect`），这之后的上升下降照样算 -/
  till : Option Until := none
  deriving Repr, DecidableEq

/-- 会消失的攻击力·守备力上升（`Monster.ebbs`）：已经算在 `Monster.atkBonus`、`Monster.defBonus` 里（`own` 为真的话
`Monster.own` 里也有），到了 `till` 的时候减掉（`Monster.settled`）。毛绒动物·狮子、虚荣巨影 -/
structure Ebb where
  till : Until
  atk : Nat := 0
  dfn : Nat := 0
  own : Bool := false
  deriving Repr, DecidableEq

/-- 场上的一只怪兽 -/
structure Monster where
  /-- 编号：场上的每张卡有不同的编号，连锁上的卡用它记住对象（对象离场再回来就是另一张卡了） -/
  id : Nat := 0
  name : String
  spec : MonsterSpec
  /-- 这张卡属于的系列（`Card.series`） -/
  series : List String := []
  pos : Position := .attack
  /-- 直到回合结束的攻击力上升（突进） -/
  atkBonus : Nat := 0
  /-- 直到回合结束的攻击力下降（弱体化之假面） -/
  atkLoss : Nat := 0
  /-- 直到回合结束的守备力上升、下降（盾矛） -/
  defBonus : Nat := 0
  defLoss : Nat := 0
  /-- 上面四种变化里，这张卡自己的效果给的部分（`Effect.grow`）：这张卡的效果被无效时消失（`Monster.negate`；ygopro 的
  `RESET_DISABLE`），别的卡给的变化还留着。炎龙、废品战士 -/
  own : OwnStat := {}
  /-- 上升里到伤害步骤、战斗阶段结束时消失的（`Ebb`）。离场、变成里侧表示时清空 -/
  ebbs : List Ebb := []
  /-- 「攻击力（守备力）变成……」的数值（`Fix`、`Effect.setStat`）。离场、变成里侧表示时消失。颠倒眼镜、暗叛逆超量龙 -/
  fatk : Option Fix := none
  fdfn : Option Fix := none
  /-- 「原本的攻击力（守备力）变成……」的数值。离场、变成里侧表示时消失。收缩、右手持盾左手持剑 -/
  batk : Option Nat := none
  bdfn : Option Nat := none
  /-- 等级的变化，按发生的顺序，和是不是这张卡自己的效果给的（`true`：这张卡的效果被无效时消失，和 `Monster.own` 一样）。
  现在的等级是 `Monster.level`。离场、变成里侧表示时消失 -/
  lvs : List (LvOp × Bool) := []
  /-- 这张卡自己的召唤方法决定的原本攻击力·守备力（`MonsterSpec.madeStat`）。离场、从表侧表示变成里侧表示、效果被无效时
  消失（ygopro 的 `RESET_EVENT+0xff0000`，包括 `RESET_DISABLE`）；不用解放盖放的话里侧表示时也留着，翻开后还是这个数值。
  收缩这样的变化（`batk`）在它的上面 -/
  made : Option (Nat × Nat) := none
  /-- 「每回合 n 次不会被战斗破坏」（`BattleProof.times`）这回合已经用了几次。变成里侧表示时归零
  （和 ygopro 一样：里侧表示时次数限制重新计算） -/
  proofUsed : Nat := 0
  /-- 这回合已经宣言攻击的次数 -/
  attacks : Nat := 0
  /-- 这回合召唤、盖放或特殊召唤的：不能手动改变表示形式 -/
  summoned : Bool := false
  /-- 这回合已经手动改变过表示形式（包括反转召唤） -/
  posChanged : Bool := false
  /-- 这回合表侧表示通常召唤的（包括上级召唤；盖放的不算）：过迟的兽人（`MonsterSpec.lateAttack`）不能攻击 -/
  normalUp : Bool := false
  /-- 这回合反转召唤的（ygopro 的 `STATUS_FLIP_SUMMON_TURN`；效果翻开、手动变成攻击表示的不算） -/
  flipUp : Bool := false
  /-- 这回合用效果从里侧表示变成了表侧表示的（`State.flipTo`）：欧佩拉（`MonsterSpec.lateFlip`）不能攻击 -/
  turnedUp : Bool := false
  /-- 这只怪兽的持有者是控制者的对手（比如用死者苏生从对方墓地特殊召唤的）。
  离场时回到持有者的墓地（或者除外）。 -/
  foreign : Bool := false
  /-- 正在被战斗破坏：送去墓地时，「被战斗破坏送去墓地时」的效果诱发 -/
  byBattle : Bool := false
  /-- 伤害计算之后要被战斗破坏、还在场上（`State.strike`；ygopro 的 `STATUS_BATTLE_DESTROYED`）：伤害计算后诱发的效果
  处理完了才被战斗破坏（`State.fall`、`State.battleBreak`）。这时不能成为效果的对象（`State.unaimable`），
  不能发动诱发即时效果（`State.quickOk`）；先被效果破坏的话就是被效果破坏，不是被战斗破坏 -/
  doomed : Bool := false
  /-- 正在被规则破坏（得到控制权的怪兽放不下：ygopro 的 `REASON_RULE`）：送去墓地时「被卡的效果破坏」的效果不诱发 -/
  byRule : Bool := false
  /-- 「1 回合 1 次」（或者「这个卡名的效果 1 回合只能使用 1 次」）的起动效果这回合已经发动过了 -/
  onceUsed : Bool := false
  /-- 「1 回合 1 次」（或者「这个卡名的效果 1 回合只能使用 1 次」）的诱发即时效果这回合已经发动过了 -/
  quickUsed : Bool := false
  /-- 超量素材：超量召唤时放在这只怪兽下面的卡，和它是不是对手持有的（`true`：用死者苏生从对方墓地特殊召唤的怪兽
  作为素材）。这只怪兽离场时它们送去持有者的墓地（不是「从场上送去墓地」） -/
  xyzMats : List (Card × Bool) := []
  /-- 在哪个格子 -/
  zone : Zone := .main
  /-- 衍生物（`Effect.tokens`）：离场时消失，不能成为超量素材，不能变成里侧表示 -/
  token : Bool := false
  /-- 不能为上级召唤而解放（替罪羊的羊衍生物） -/
  noTribute : Bool := false
  /-- 这回合不能解放：为上级召唤（这时 `noTribute` 也是真）、仪式召唤，作为代价都不行（精神操作，`Take.mark`；ygopro 的
  `EFFECT_UNRELEASABLE_SUM`、`EFFECT_UNRELEASABLE_NONSUM`）。离场、变成里侧表示时消失 -/
  noRelease : Bool := false
  /-- 这回合可以直接攻击：别的卡的效果给的（外界异物，`Take.mark`）。离场、变成里侧表示时消失 -/
  direct : Bool := false
  /-- 控制权由谁、靠哪张卡（`some n`：编号 `n` 的卡表侧表示在场上的时候才算）决定，后来的在前面；最后一条是 `none`：
  没有这些卡的时候是谁的。空的话谁控制就是谁的。灵使、强夺（`Monster.hook`）；
  那张卡离场、变成里侧表示的话那一条作废，控制权按剩下的第一条（`State.regrip`；ygopro 的
  `card::refresh_control_status`）。这只怪兽变成里侧表示的话靠卡的都作废；离场时消失 -/
  grips : List (Side × Option Nat) := []
  /-- 这回合这只怪兽攻击、进入过伤害步骤（ygopro 的 `GetAttackedCount`：攻击被无效、攻击对象不在了这些没有进入伤害
  步骤的不算）。伤害步骤结束时记下（`State.endDamageStep`），战斗阶段结束时用（`MonsterSpec.defAtBattleEnd`） -/
  battled : Bool := false
  /-- 这回合自己的主要阶段 1 里这只怪兽表侧表示在场上时，有 2 环以上的连锁发生过（`MonsterSpec.combo`，
  `State.markCombo`；ygopro 的 `RegisterFlagEffect`，离场、变成里侧表示时消失） -/
  comboed : Bool := false
  /-- 这回合可以攻击 2 次：效果给的（奇异三叶草 `Pump.twice`，灰翼龙 `Strikes.twice`；ygopro 的 `EFFECT_EXTRA_ATTACK`
  带 `RESETS_STANDARD`）。离场、变成里侧表示时消失；这只怪兽的效果被无效也不消失（效果是别的卡给的，
  或者不会被无效：灰翼龙的是 `EFFECT_FLAG_CANNOT_DISABLE`） -/
  twice : Bool := false
  /-- 攻击限制（`AtkLimit`）：让它特殊召唤的效果写着「不能攻击」（`State.attackBlocked`）或者「不能直接攻击」
  （`State.canDirect`），或者这回合发动过它自己的「发动的回合不能攻击」的效果（`IgnAbility.use`）。离场、变成里侧表示时消失；效果被无效也不消失 -/
  limit : AtkLimit := .free
  /-- 不是正规召唤的（限定解除特殊召唤的仪式怪兽、电子革命特殊召唤的融合怪兽；ygopro 的 `STATUS_PROC_COMPLETE`
  没有）：离场之后的卡不算正规召唤过（`Card.proper` 是假），不能从墓地特殊召唤 -/
  improper : Bool := false
  /-- 「从场上离开的场合除外」：把它特殊召唤的效果给的（`Rise.ban`；ygopro 的 `EFFECT_LEAVE_FIELD_REDIRECT`）。
  离场、变成里侧表示、作为超量素材时消失；效果被无效也不消失。僵尸带菌者 -/
  outcast : Bool := false
  /-- 当作调整使用：效果给的（`SetStat.tune`；ygopro 的 `EFFECT_ADD_TYPE`）。离场、变成里侧表示时消失；效果被无效也不消失 -/
  tune : Bool := false
  /-- 只要这张卡在场上表侧表示存在，这一方不能做这些（`SetStat.bar`；ygopro 的 `SetAbsoluteRange`：控制权换了还是原来的那一方）。
  离场、变成里侧表示时消失；效果被无效也不消失 -/
  bar : Option (Side × Oath) := none
  /-- 这回合必须向对方怪兽全部各作 1 次攻击，战斗破坏的怪兽的效果不能发动、无效（扩散的波动，`Pump.wave`）。
  离场、变成里侧表示时消失；这只怪兽的效果被无效也不消失 -/
  wave : Bool := false
  /-- 效果无效，去了墓地也还是无效（`Hush`、`FoeDo.mute`、`Pump.wave`；`Monster.toCard` 记在卡上：`Card.dull`）。
  `some true`：也不能发动（扩散的波动；ygopro 的 `EFFECT_CANNOT_TRIGGER`）。要被战斗破坏的怪兽在伤害计算时就记下
  （`State.hush`），留在场上的时候（`Monster.doomed`）和效果被无效（`Monster.negate`）一样 -/
  dulled : Option Bool := none
  /-- 效果无效（`Monster.negate`）的怪兽原本的样子：这时 `spec` 是去掉了持续效果的（`MonsterSpec.strip`），
  离场时变回原本的卡（`Monster.toCard`）。没有再度召唤的二重怪兽（`asleep`）也记在这里。
  `none` 是效果没有被无效 -/
  base : Option MonsterSpec := none
  /-- 还没有再度召唤的二重怪兽（`Monster.doze`）：`spec` 是当作通常怪兽的样子（`MonsterSpec.dormant`），`base` 是卡上写的样子。
  里侧表示的二重怪兽也是这样（翻开之后还没有再度召唤；ygopro 的 `EFFECT_DUAL_STATUS` 在变成里侧表示时消失） -/
  asleep : Bool := false
  /-- 这回合这只怪兽有的保护：效果给的（`Effect.ward`、`SetStat.ward`）。离场、变成里侧表示时消失；这只怪兽的效果被无效
  也不消失（别的卡给的） -/
  wards : List Ward := []
  /-- 这回合这只怪兽不受这些效果影响：效果给的（`Pump.immune` 这些），连同给的一方（`Immune.foe` 看的是这一方的对方）。
  离场、变成里侧表示时消失 -/
  immunes : List (Side × Immune) := []
  /-- 这只怪兽是解放 `Hold.raised` 的怪兽上级召唤的（`State.provenBy`）。离场、变成里侧表示时消失（ygopro 是召唤成功的时候
  给它加上带 `RESETS_STANDARD` 的效果；控制权变更以后还在）。自然竹笋 -/
  proven : Bool := false
  /-- 这只怪兽的效果（`Effect.jam`）让这些编号的盖放的卡不能发动（`State.jammed`）：表侧表示在场上、效果没有无效的时候。
  离场、变成里侧表示时消失。电力军曹 -/
  jams : List Nat := []
  /-- 这只怪兽通常召唤（盖放）时解放了几只怪兽（`SumWatch.tributes`）。冥界的宝札 -/
  tribs : Nat := 0
  /-- 是解放怪兽召唤（盖放）的（ygopro 的 `SUMMON_TYPE_ADVANCE`，`MonsterFilter.raised`）：变成里侧表示、二重怪兽再度召唤
  之后也还是 -/
  advanced : Bool := false
  /-- 是特殊召唤的话从哪里（`Birth`），`none` 是通常召唤、盖放的。控制权变了也留着；变成里侧表示的话还是特殊召唤的，
  不过不记得从哪里来的了（`Birth.other`；ygopro 的 `summon.type`、`summon.location`）。
  二重怪兽再度召唤之后也还是（ygopro 的 `SUMMON_TYPE_DUAL` 加在上面） -/
  sp : Option Birth := none
  /-- 是用自己的召唤规则（`MonsterSpec.proc`、`MonsterSpec.far`）特殊召唤的（`FluxWhen.proc`）；变成里侧表示之后也还是
  （ygopro 的 `summon_info` 只去掉从哪里来的） -/
  byProc : Bool := false
  deriving Repr, DecidableEq

/-- 魔法与陷阱区里的一张卡：盖放的（上一回合以前盖放的都可以发动，这回合用效果盖放的看 `jammed`），
或者表侧表示留在场上的（永续、装备、场地魔法，永续陷阱） -/
structure SetCard where
  id : Nat := 0
  card : Card
  faceUp : Bool := false
  /-- 连着的怪兽的编号（装备卡装备的怪兽、取对象的永续陷阱的对象、活死人的呼声特殊召唤的怪兽） -/
  attached : Option Nat := none
  /-- 盖放的这张卡这回合不能发动（`Effect.jam`：拘束足），或者这回合用效果盖放的（`SetHow.put`） -/
  jammed : Bool := false
  /-- 这张卡让这些编号的盖放的卡不能发动（`State.jammed`）：表侧表示在场上、效果没有无效的时候。心镇壶 -/
  jams : List Nat := []
  /-- 这回合发动过这张卡自己的第几个效果（`Card.fieldFx`、`FieldFx.once`；离开场上的话重新算） -/
  spent : List Nat := []
  deriving Repr, DecidableEq

/-- 一名玩家 -/
structure Player where
  /-- 基本分 -/
  lp : Nat := 8000
  hand : List Card := []
  /-- 卡组，从上往下（抽卡从列表开头抽） -/
  deck : List Card := []
  /-- 怪兽区，从左往右 -/
  monsters : List Monster := []
  /-- 魔法与陷阱区（场地魔法也放在这里）：盖放的卡和表侧表示的卡 -/
  spellTraps : List SetCard := []
  /-- 墓地，按送去的顺序 -/
  grave : List Card := []
  /-- 除外的卡 -/
  banished : List Card := []
  /-- 额外卡组：融合、同调、超量、连接怪兽 -/
  extra : List Card := []
  /-- 额外卡组里表侧表示的灵摆怪兽：灵摆怪兽卡从场上离开、要送去墓地时加入这里（灵摆召唤可以从这里召唤） -/
  extraUp : List Card := []
  /-- 这回合已经通常召唤或盖放过 -/
  normalSummoned : Bool := false
  /-- 这回合已经通常召唤（表侧表示，不是盖放）或反转召唤过：「不能把怪兽召唤·反转召唤」的卡不能发动了（`Oath.noSummon`） -/
  summonedUp : Bool := false
  /-- 这回合已经灵摆召唤过（每回合一次） -/
  pendSummoned : Bool := false
  /-- 这回合已经结算过 `Effect.refill`（金满之壶）：不能再发动这种效果，结算时也不再处理 -/
  refilled : Bool := false
  /-- 这回合的特殊召唤（特殊召唤时的样子和方法）：有的话「发动的回合不能特殊召唤」的卡
  不能发动了；「除了……以外不能特殊召唤」的卡要看其中有没有不是例外的（`State.oathOk`） -/
  specials : List Special := []
  /-- 这回合不能宣言攻击（威吓之咆哮） -/
  cannotAttack : Bool := false
  /-- 这回合只有这些编号的怪兽可以宣言攻击（`State.attackBlocked`）：奇异三叶草「自己场上存在的其他怪兽不能攻击宣言」
  （`Pump.solo`）记下的对象；别的怪兽已经宣言的攻击也停下来（`State.attackable`）。发动了 2 张、对象不同的话哪只都不能攻击。ygopro 的誓约记着对象的 `GetFieldID`：
  对象离场再回来就是另一只怪兽了，和模型的编号一样 -/
  attackOnly : List Nat := []
  /-- 这回合宣言过攻击的自己的怪兽（宣言时的样子，`Monster.seen`；离场了的也留着）：「……不能攻击」的誓约要没有做过才能发动
  （`State.oathOk`；ygopro 的 `ACTIVITY_ATTACK` 计数） -/
  strikers : List Card := []
  /-- 这回合不受战斗伤害（和睦的使者） -/
  noBattleDamage : Bool := false
  /-- 这回合怪兽不会被战斗破坏（和睦的使者） -/
  battleProtected : Bool := false
  /-- `battleProtected` 是哪些效果给的：不受这些效果影响的怪兽没有这样的保护（`State.protects`；空的话不看） -/
  protectors : List Source := []
  /-- 这回合自己场上满足条件的怪兽有的保护（`WardFor.field`）和给它的效果：之后上场的怪兽也有，
  不受那个效果影响的怪兽没有 -/
  shelters : List (MonsterFilter × Ward × Option Source) := []
  /-- 这回合不能发动的卡名（三眼怪、黑森林的魔女加入手卡的卡；已经发动过的「1 回合只能发动 1 张」的卡；
  怪兽从手卡发动的「1 回合 1 次」的效果记的名字见 `Card.lockKey`） -/
  locked : List String := []
  /-- 这回合发动过的卡的誓约（`Card.oath`）：其中有一个禁止的事，这回合就不能做。
  一次发动记一个，发动被无效的话去掉那一个 -/
  oaths : List Oath := []
  /-- 这回合还能发动几次「会让局面变大的效果」：墓地的效果（`GraveFx`，每次 1）、结算时会让局面变大的怪兽效果
  （从墓地特殊召唤、加入手卡，回到手卡……，每次 `Effect.units`）、发动次数没有限制的起动效果（只支付基本分的，每次 1）。
  摆残局时（`State.setup`）按双方的卡给（`Card.uses`：有墓地的效果的卡 1 次，有这样的怪兽效果的卡 16 次），真的对局里用不完；
  它只是让「一回合内的动作数有上界」（`State.budget`）好证明 -/
  effectsLeft : Nat := 0
  /-- 这回合这一方不能发动的卡和效果（`Effect.gag`、`MonsterSpec.sumGag`；`State.gagged`） -/
  gags : List Gag := []
  /-- 这回合受到的伤害变成 0（`NoHurt`；`Effect.relief`、`Card.mercy`；`State.unhurt`） -/
  noHurts : List NoHurt := []
  /-- 这回合这一方的效果给玩家的战斗伤害的变化（`Relief.turn`；`Toll.mine` 是这一方受到的，`State.tolls`） -/
  tolls : List Toll := []
  deriving Repr

/-- 两个玩家的局面逐栏相同吗。自动推导的 `DecidableEq` 比较后面的栏之前要先把前面的栏相等的证明代进去，内核算「`Follow.wait` 的
后半句做了什么没有」（`State.followed`）时会慢得多；`DecidableEq Player` 用这个 -/
def Player.same (a b : Player) : Bool :=
  a.lp == b.lp && a.hand == b.hand && a.deck == b.deck && a.monsters == b.monsters &&
    a.spellTraps == b.spellTraps && a.grave == b.grave && a.banished == b.banished && a.extra == b.extra &&
    a.extraUp == b.extraUp && a.normalSummoned == b.normalSummoned && a.summonedUp == b.summonedUp &&
    a.pendSummoned == b.pendSummoned && a.refilled == b.refilled && a.specials == b.specials &&
    a.cannotAttack == b.cannotAttack && a.attackOnly == b.attackOnly && a.strikers == b.strikers &&
    a.noBattleDamage == b.noBattleDamage && a.battleProtected == b.battleProtected &&
    a.protectors == b.protectors && a.shelters == b.shelters && a.locked == b.locked && a.oaths == b.oaths &&
    a.effectsLeft == b.effectsLeft && a.gags == b.gags && a.noHurts == b.noHurts && a.tolls == b.tolls

theorem Player.same_iff {a b : Player} : a.same b = true ↔ a = b := by
  cases a; cases b
  simp only [Player.same, Bool.and_eq_true, beq_iff_eq, Player.mk.injEq, and_assoc]

instance : DecidableEq Player := fun a b => decidable_of_iff (a.same b = true) Player.same_iff

/-- 回合中的阶段。抽卡阶段和准备阶段这一阶段没有可做的选择，从主要阶段 1 开始。 -/
inductive Phase where
  | main1
  | battle
  | main2
  deriving Repr, DecidableEq

/-- 进行中的攻击处在哪一步 -/
inductive AttackStep where
  /-- 刚宣言攻击（战斗步骤），响应攻击宣言的窗口 -/
  | declared
  /-- 伤害步骤开始时：战斗的怪兽「伤害步骤开始时」的效果诱发了，正在处理（`State.battleStart`）。
  没有诱发的话不经过这一步 -/
  | started
  /-- 伤害步骤里、伤害计算之前的窗口（`Event.damageStep`）打开了。没有这时能发动的效果的话不经过这一步
  （`State.stepReady`） -/
  | opened
  /-- 伤害计算前，响应伤害计算的窗口 -/
  | damageCalc
  /-- 伤害计算后：「伤害计算后」的效果、反转效果、「给与对方战斗伤害时」的效果诱发了，正在处理；
  要被战斗破坏的怪兽还在场上（`State.strike`、`Monster.doomed`）。没有诱发的话不经过这一步 -/
  | battled
  /-- 伤害步骤结束时：战斗的怪兽「伤害步骤结束时」的效果诱发了，正在处理（`State.stopFires`）。没有诱发的话不经过这一步 -/
  | ended
  deriving Repr, DecidableEq

/-- 持续效果（`State.mods`）、「只在伤害计算时」的效果（`Attack.briefs`）对一只怪兽的修正 -/
structure Mods where
  atkUp : Nat := 0
  atkDown : Nat := 0
  defUp : Nat := 0
  defDown : Nat := 0
  piercing : Bool := false
  deriving Repr, DecidableEq

/-- 一次进行中的攻击（怪兽用编号记住） -/
structure Attack where
  attacker : Nat
  /-- `none` 是直接攻击 -/
  target : Option Nat
  step : AttackStep := .declared
  /-- 这次战斗被攻击的一方不受战斗伤害（栗子球） -/
  noDamage : Bool := false
  /-- 这次战斗攻击的一方不受战斗伤害（炸药人） -/
  noHurt : Bool := false
  /-- 「只在这次伤害计算时」的攻击力·守备力变化：怪兽的编号和修正（`State.brief`）。突进战士、注射天使 莉莉 -/
  briefs : List (Nat × Mods) := []
  /-- 不会被这次战斗破坏的怪兽的编号（`State.battleGuard`）。苍天之捷特、守卫竹篱 -/
  guards : List Nat := []
  /-- 攻击对象在伤害计算时才被翻开（伤害计算后才记下，`State.strike`）。棉花糖 -/
  hidden : Bool := false
  /-- 攻击对象在伤害计算之前的表示形式（伤害计算后有效果诱发的话才记下，`State.strike`、`Attack.before`） -/
  stance : Option Position := none
  /-- 雷魔神-桑迦的效果结算的时候攻击的怪兽的攻击力（`none`：没有结算过）。这次伤害计算时它的攻击力先变成 0，
  之后再加减的照样算：伤害计算时的攻击力是那时的攻击力减去这个数（`State.battleAtk`） -/
  zeroAtk : Option Nat := none
  /-- 攻击宣言之后，连锁的某一环结算完的时候，攻击的怪兽已经不能继续攻击了（`State.stopAttack`：控制权变了、不是攻击表示了、
  被六芒星之咒缚这样的卡束缚了）。之后恢复了也不再攻击（ygopro 的 `STATUS_ATTACK_CANCELED`） -/
  stopped : Bool := false
  /-- 选择攻击对象的时候对方场上的怪兽（编号；ygopro 的 `core.opp_mzone`） -/
  foes : List Nat := []
  /-- 选择攻击对象之后，连锁的某一环结算完的时候，对方场上的怪兽和 `foes` 不一样了，或者不能直接攻击了（`State.stopAttack`）：
  要重新选择攻击对象（`State.replay`），之后变回来了也一样（ygopro 的 `core.attack_rollback`） -/
  rolled : Bool := false
  /-- 效果把这次攻击变成过直接攻击（`State.redirect`）：对方场上有怪兽也能继续直接攻击，直到重新选择攻击对象
  （ygopro 的 `core.attack_player`） -/
  forced : Bool := false
  /-- 效果把攻击对象变成了别的怪兽，连锁结算完之后还要打开响应窗口（`State.realign`） -/
  moved : Bool := false
  /-- 第几次改变（重新选择）攻击对象（`Event.replayed`） -/
  turns : Nat := 0
  /-- 攻击对象不会被这次战斗破坏（`Lure.safe`）。工作列车 红色信号 -/
  safe : Bool := false
  /-- 这是「只再 1 次可以继续攻击」（`State.encore`）的那次攻击：选攻击对象不看攻击次数（ygopro 的 `core.chain_attack`） -/
  chained : Bool := false
  /-- 这次战斗的战斗伤害的变化和是谁的效果（`Relief.now`、`Fight.toll`，`State.tolls`）。次元壁 -/
  tolls : List (Side × Toll) := []
  deriving Repr, DecidableEq

/-- 伤害计算之前的攻击对象 `d`：表示形式是那时的（`Attack.stance`） -/
def Attack.before (b : Attack) (d : Monster) : Monster := { d with pos := b.stance.getD d.pos }

/-- 这次战斗 `side` 一方不受战斗伤害吗（`State.hurt`） -/
def Attack.calm (b : Attack) : Side → Bool
  | .mine => b.noHurt
  | .opp => b.noDamage

/-- 这次战斗 `side` 一方不受战斗伤害（`Effect.noBattleDamage`） -/
def Attack.becalm (b : Attack) : Side → Attack
  | .mine => { b with noHurt := true }
  | .opp => { b with noDamage := true }

/-- 表侧表示在场上的这张魔法陷阱卡自己的全部效果：自己发动的（`Card.fieldFx`），然后是诱发的（`Card.fieldTrig`）。
`Action.activateField` 的 `k`、`SetCard.spent` 数的是这里面的第几个 -/
def Card.fieldAll (c : Card) : List FieldFx := c.fieldFx ++ c.fieldTrig.map FieldTrig.fx

/-- 连锁上的一环是场上的魔法陷阱卡自己的效果（`FieldFx`）：那张卡在场上的编号、那张卡、那个效果（`Link.base`） -/
structure Base where
  id : Nat
  card : Card
  fx : FieldFx
  /-- 盖放的永续陷阱发动的同时用的这个效果（`Card.blank`、`State.setWith`）：结算之后放到场上时记着用过了
  （`SetCard.spent`）；诱发的效果（`Pend.base`）也记着是第几个；别的是空的 -/
  spent : List Nat := []
  deriving Repr, DecidableEq

/-- 要把自己特殊召唤的卡（`Rise`）发动之后在哪里 -/
inductive RiseAt where
  | hand
  /-- 墓地的第 `i` 张 -/
  | grave (i : Nat)
  /-- 除外状态的第 `i` 张（「被除外的场合，这张卡特殊召唤」）。点阵图跳离士 -/
  | banished (i : Nat)
  /-- 已经不在了（墓地的这张卡作为别的效果的代价除外了） -/
  | gone
  deriving Repr, DecidableEq

/-- 从那里特殊召唤的怪兽记着从哪里来（`Monster.sp`） -/
def RiseAt.origin : RiseAt → Birth
  | .hand => .hand
  | .grave _ => .grave
  | .banished _ => .banished
  | .gone => .other

/-- 怪兽的哪一种效果。「这个卡名的效果 1 回合只能使用 1 次」按发动的一方、卡名和是哪一种效果记
（`State.used`）：同一张卡的诱发效果和起动效果各算各的 -/
inductive Ability where
  | trigger
  | ignition
  | quick
  /-- 召唤规则的特殊召唤（`Proc.once`：「这个方法的特殊召唤 1 回合只能有 1 次」） -/
  | proc
  /-- 墓地发动的效果（`GraveFx.once`） -/
  | grave
  /-- 把自己特殊召唤的效果（`Rise.once`） -/
  | rise
  /-- 场上的魔法陷阱卡自己的第 `k` 个效果（`FieldFx.nameOnce`） -/
  | field (k : Nat)
  /-- 怪兽看别的卡的诱发效果：`none` 是「这个卡名的这个效果」（`Watch.nameOnce`），`some id` 是编号为 `id` 的那只怪兽的
  （`Watch.once`；离场之后再出场的话编号变了，又能用了）。怪兽自己的诱发效果的「1 回合 1 次」（`TrigAbility.each`）
  也这样记 -/
  | watch (id : Option Nat)
  /-- 「这张卡被送去墓地的场合」的效果（`Burial.once`；`Burial.shared` 的记 `.trigger`） -/
  | burial
  /-- 「这张卡被除外的场合」「从场上离开的场合」的效果（`Card.exile`；`Burial.key`） -/
  | exile
  /-- 在手卡诱发的效果（`MonsterSpec.palm`、`Pend.key`） -/
  | palm
  deriving Repr, DecidableEq

/-- 要把自己特殊召唤的卡：连锁上的一环的（`Link.rise`），诱发了还没有发动的（`Pend.rise`） -/
structure Riser where
  card : Card
  place : RiseAt
  rise : Rise
  deriving Repr, DecidableEq

/-- 特殊召唤时守备表示（`d` 为真时；`Pend.lies`） -/
def Riser.lie (x : Riser) (d : Bool) : Riser := { x with rise := { x.rise with dfn := x.rise.dfn || d } }

/-- 诱发了、还没有发动的效果 -/
structure Pend where
  /-- 发动的一方 -/
  who : Side
  /-- 这个效果的怪兽的卡名 -/
  name : String
  effect : TrigEffect
  /-- 选发效果 -/
  optional : Bool
  /-- 1 回合只能使用 1 次（见 `TrigAbility.once`） -/
  once : Bool := false
  /-- 「……时，可以……」，会错过时点（见 `TrigAbility.canMiss`） -/
  canMiss : Bool := false
  /-- 在场上发动的效果（反转效果、召唤成功时的效果）：这只怪兽的编号；离场时诱发、在墓地里发动的效果是 `none` -/
  mon : Option Nat := none
  /-- 通常召唤成功时诱发的效果（叠返只能无效这种效果） -/
  onSummon : Bool := false
  /-- 怪兽特殊召唤成功时诱发的怪兽的效果（`Cue.landed`；燕返只能无效这种效果） -/
  onSpecial : Bool := false
  /-- 发动条件（`TrigAbility.cond`） -/
  cond : TrigCond := .free
  /-- 魔法陷阱卡从场上送去墓地时诱发的效果（`Card.leaveFx`）：不是怪兽的效果（`Link.spellFx`） -/
  spellFx : Bool := false
  /-- 作为素材送去墓地时诱发的效果（`TrigWhen.material`、`BuryHow.used`）：用这张卡召唤的怪兽的编号（「那只怪兽的攻击力上升」，
  `Pend.self`）；发动的是墓地里的这张卡，不是那只怪兽（`mon` 是 `none`） -/
  sum : Option Nat := none
  /-- 场上的魔法陷阱卡诱发的效果（`FieldTrig`）：那张卡和它的那个效果（`Link.base`；`Base.spent` 是第几个效果，
  发动时记下用过了，`Player.wear`）。它不在场上了、这回合用过了的话不能发动（`State.baseGone`） -/
  base : Option Base := none
  /-- 怪兽在场上看别的卡的诱发效果（`MonsterSpec.watch`）：发动的时候那只怪兽（`mon`）还要表侧表示在自己场上
  （`State.watchGone`） -/
  watch : Option Watch := none
  /-- 手卡、墓地的卡把自己特殊召唤的诱发效果（`Rise.on`）。墓地的第几张（`RiseAt.grave`）在发动的时候才看
  （`State.riserNow`） -/
  rise : Option Riser := none
  /-- 接着处理的效果（`TrigAbility.follow`、`LeaveFx.follow`） -/
  follow : Option Follow := none
  /-- 「这张卡被送去墓地的场合」「被除外的场合」「从场上离开的场合」的效果（`MonsterSpec.burial`、`Card.exile`）的
  「1 回合 1 次」记成哪一种（`Burial.key`、`Pend.mark`）；在手卡诱发的效果（`MonsterSpec.palm`）是 `.palm`；
  别的效果是 `none` -/
  key : Option Ability := none
  /-- 「1 回合 1 次」按怪兽的编号记，不按卡名（`TrigAbility.each`、`Pend.mark`） -/
  each : Bool := false
  /-- 发动的代价（`TrigAbility.cost`、`Burial.cost`；`State.payFee`） -/
  cost : IgnCost := .none
  /-- 「发动的回合，自己不能……」（`TrigAbility.oath`、`Burial.oath`）：发动的时候看（`State.oathOk`），支付代价的时候
  记下来（`Player.payPend`）。把自己特殊召唤的效果的是 `Rise.vow` -/
  oath : Oath := {}
  deriving Repr, DecidableEq

/-- 手卡里诱发的效果（把自己特殊召唤的，`MonsterSpec.palm`）：排在别的诱发效果后面（`segoc`） -/
def Pend.inHand (p : Pend) : Bool := p.rise.any (·.place == .hand) || p.key == some .palm

/-- 发动一次用掉多少 `Player.effectsLeft`：效果的（`TrigEffect.units`），把自己特殊召唤的话再加 1 次，
后半句要再选一次卡、会让局面变大的再加上它的（`Follow.units`），有代价的话（`Pend.cost`）再加 1 次 -/
def Pend.units (p : Pend) : Nat :=
  p.effect.units + p.rise.isSome.toNat + Follow.unitsOf p.follow + (!p.cost.free).toNat

/-- 效果里「这张卡」（`TrigEffect.aboutSelf`）是哪一只怪兽：在场上发动的是发动的怪兽自己（`mon`），
作为素材送去墓地时诱发的是用它召唤的怪兽（`sum`） -/
def Pend.self (p : Pend) : Option Nat := p.sum <|> p.mon

/-- 召唤之际（`Event.summoning`）是哪一种召唤：通常召唤（上级召唤），反转召唤，规则上的特殊召唤
（同调、超量、连接、灵摆召唤，召唤规则的特殊召唤；`sps` 是各只怪兽召唤成功时要记下的特殊召唤，`Player.specials`；
`over` 是「1 回合只能有 1 次」的叠放的超量召唤（`Over.once`），被无效的话不算用过）。
效果的特殊召唤（死者苏生、融合、仪式召唤）不能被无效召唤（无效的是效果的发动） -/
inductive SumKind where
  | normal
  | flip
  /-- 二重怪兽的再度召唤（`Action.again`）：当作通常召唤，能无效通常召唤的卡可以无效它；怪兽本来就在场上，
  被无效的话和反转召唤一样是从场上离开 -/
  | again
  | special (sps : List Special) (over : Bool := false)
  deriving Repr, DecidableEq

/-- 伤害步骤里被战斗破坏的一只怪兽：被破坏时控制它的一方（`side`）、卡上写的样子（`Monster.toCard`）、
有没有送去墓地（`grave`：衍生物消失、灵摆怪兽加入额外卡组的话没有） -/
structure Lost where
  side : Side
  card : Card
  grave : Bool
  deriving Repr, DecidableEq

/-- 打开响应窗口的事件 -/
inductive Event where
  /-- 开放状态下发动了一张卡 -/
  | activation
  /-- 通常召唤（`flip` 为假）或反转召唤（`flip` 为真）了编号为 `id` 的怪兽 -/
  | summoned (id : Nat) (flip : Bool)
  /-- 宣言了攻击（见 `State.attack`） -/
  | attackDeclared
  /-- 重新选择攻击对象（`State.replay`）：只有回合玩家能行动，选攻击对象（`Action.attack`）或者放弃（`Action.pass`），
  不能发动卡 -/
  | replay
  /-- 重新选择了攻击对象（`State.reattack`），或者效果把攻击对象变成了别的怪兽（`State.realign`）：不是攻击宣言，
  「攻击宣言时」的卡不能发动，「被选择为攻击对象时」的可以。`n`：这次攻击第几次改变攻击对象（`Attack.turns`；
  接连改变两次的话是两个不同的窗口） -/
  | replayed (n : Nat)
  /-- 进入了战斗阶段（`State.toBattle`）；对方在这里还可以发动只能在主要阶段发动的效果，那样的话回合玩家回到主要阶段
  （`State.mainEnd`） -/
  | battleStart
  /-- 伤害步骤里、伤害计算之前：只有伤害步骤里能发动的效果（`Brawl`）能发动。有这样的效果时才打开（`State.stepReady`） -/
  | damageStep
  /-- 伤害计算前 -/
  | damageCalc
  /-- 同调、超量、连接、灵摆召唤了编号为 `id` 的怪兽（规则上的特殊召唤；灵摆召唤是召唤的第一只） -/
  | special (id : Nat)
  /-- 怪兽的效果诱发了：先发动（或者不发动）这些效果，组成连锁，然后才能响应。
  `damageStep` 为真时是在伤害步骤里，不能连锁伤害步骤里不能发动的卡 -/
  | trigger (damageStep : Bool)
  /-- 召唤之际：编号在 `ids` 里的怪兽要召唤（已经放在场上了，还没有召唤成功），对方可以无效这次召唤
  （神之宣告、升天之角笛……，`Trigger.summoning`）。`later` 是解放的怪兽、作为素材的怪兽诱发的效果，
  `fires` 是召唤成功时诱发的效果：召唤成功（或者被无效）之后才处理（`State.finishSummon`） -/
  | summoning (ids : List Nat) (kind : SumKind) (later fires : List Pend)
  /-- 伤害步骤里战斗破坏之后：`lost` 是这次战斗被破坏的怪兽。有能响应的陷阱卡时才打开（`State.lostReady`），
  和 ygopro 一样回合玩家先；不能连锁伤害步骤里不能发动的卡 -/
  | battleDestroyed (lost : List Lost)
  deriving Repr, DecidableEq

/-- 两个对象处理方法不同的效果（`Duo`）记着的一半的对象：场上的卡的编号，双方墓地的卡（回合玩家的、对手的；位置和卡本身），
怪兽要放的位置（`Seat`；别的是 `.main`） -/
structure Marks where
  ids : List Nat := []
  mine : List (Nat × Card) := []
  opp : List (Nat × Card) := []
  zone : Zone := .main
  deriving Repr, DecidableEq

/-- 连锁上记住的对象：场上的卡用编号，墓地的卡用位置和卡本身，
连锁上的一环用它是第几环（从 0 开始，最早发动的是 0）、发动它的一方和发动效果的怪兽（`Link.mon`） -/
inductive Ref where
  | monster (id : Nat)
  | spellTrap (id : Nat)
  /-- 墓地的卡；特殊召唤的话放在 `zone` -/
  | grave (side : Side) (idx : Nat) (card : Card) (zone : Zone := .main)
  | link (n : Nat) (who : Side) (mon : Option Nat)
  /-- 自己卡组（`fromDeck`）或手卡里的卡 `card`；特殊召唤的话，`defense` 为真时守备表示。
  结算时才选（见 `State.resolving`），选好之后马上处理 -/
  | card (fromDeck : Bool) (card : Card) (defense : Bool)
  /-- 融合召唤：额外卡组的第 `idx` 张卡，素材是第 `hand` 这几张手卡和自己怪兽区的第 `field` 这几只怪兽，
  还有别的地方的 `more`（见 `Target.fusion`），`defense` 为真时守备表示，放在 `zone`。结算时才选，选好之后马上处理 -/
  | fusion (idx : Nat) (hand field : List Nat) (defense : Bool) (zone : Zone := .main) (more : List Nat := [])
  /-- 仪式召唤：`src` 的第 `idx` 张卡（一般是手卡），解放第 `hand` 这几张手卡和自己怪兽区的第 `field` 这几只怪兽，
  还有别的地方的 `more`（见 `Target.fusion`），`defense` 为真时守备表示。结算时才选，选好之后马上处理 -/
  | ritual (idx : Nat) (hand field : List Nat) (defense : Bool) (src : MatSrc := .hand) (more : List Nat := [])
  /-- 自己墓地的第 `idx` 张卡 `card`，特殊召唤，`defense` 为真时守备表示。结算时才选，选好之后马上处理 -/
  | gy (idx : Nat) (card : Card) (defense : Bool)
  /-- 金满之壶回到卡组的卡：自己墓地的第 `gy` 这几张和额外卡组里表侧表示的第 `ups` 这几张。结算时才选，选好之后马上处理 -/
  | refill (gy ups : List Nat)
  /-- 天使的施舍丢弃的手卡：抽卡之后的第 `hand` 这几张。结算时才选，选好之后马上处理 -/
  | discard (hand : List Nat)
  /-- 得到编号为 `id` 的怪兽的控制权，放在 `zone`（`Effect.control`） -/
  | take (id : Nat) (zone : Zone)
  /-- 作为对象的场上的这几张卡的编号（`Effect.destroyCards`；怪兽和魔法与陷阱区的卡的编号各不相同） -/
  | cards (ids : List Nat)
  /-- 任意数量特殊召唤（`Effect.swarm`）：自己卡组（手卡）的这几张（编号和是否守备表示，`Target.many`）。
  结算时才选，选好之后马上处理 -/
  | many (picks : List (Nat × Bool))
  /-- 除外状态的卡（`side` 一方的第 `idx` 张，卡本身是 `card`）；特殊召唤的话放在 `zone`
  （`Effect.reborn`、`Effect.recover` 的 `pile`） -/
  | banished (side : Side) (idx : Nat) (card : Card) (zone : Zone := .main)
  /-- 双方墓地的这几张卡（回合玩家的、对手的，每张是位置和卡本身；`Effect.graves`） -/
  | graves (mine opp : List (Nat × Card))
  /-- 编号为 `a` 和 `b` 的怪兽交换控制权（`Effect.swap`、`Effect.swapSelf`）：`a` 放在对方那边的 `z`，`b` 放在 `w` -/
  | swap (a : Nat) (z : Zone) (b : Nat) (w : Zone)
  /-- 选好的超量素材（回合玩家场上的、对手场上的；`Target.mats`）。`to` 是接受它的怪兽的编号（结算时才选的话）。
  结算时才选，选好之后马上处理 -/
  | mats (mine opp : List Nat) (to : Option Nat := none)
  /-- 两个对象，处理的方法不同（`Duo`）：前一半的、后一半的 -/
  | duo (a b : Marks)
  deriving Repr, DecidableEq

/-- 发动、结算 `who` 的卡 `c`（`none`：怪兽的效果，或者魔法·陷阱卡在墓地发动、离场时诱发的效果 `fx`）的效果 `e` 的来源
（在场上发动的怪兽效果的话，`id` 是那只怪兽的编号）。
在墓地发动、离场时诱发的效果不分魔法还是陷阱，都算魔法卡的（只分得出来的话才有区别的「陷阱卡的效果」的保护只管破坏，
收录的卡里没有这样的陷阱卡的效果会破坏怪兽） -/
def Source.of (who : Side) (c : Option CardKind) (fx : Bool) (e : Effect) (id : Option Nat := none) : Source :=
  { who, aims := e.aims, id,
    kind := match c with
      | some (.trap ..) => .trap
      | some (.spell ..) => .spell
      | some (.monster _) => .monster
      | none => if fx then .spell else .monster }

/-- 「1 回合只能使用 1 次」的诱发效果发动时在 `State.used` 里记什么：按发动的一方、卡名记；怪兽看别的卡的效果和它别的诱发效果
分开记（`.watch`），「这张卡的这个效果 1 回合 1 次」的（`Watch.once`）按编号记，不管现在由谁控制；
把自己特殊召唤的效果（`Rise.once`）记 `.rise`，「这张卡被送去墓地的场合」「被除外的场合」的效果看 `Pend.key`；
没有写「这个卡名的」的「1 回合 1 次」（`Pend.each`）也按编号记 -/
def Pend.mark (p : Pend) : Side × String × Ability :=
  match p.watch with
  | some w =>
    if w.once then (.mine, p.name, .watch p.mon) else (p.who, p.name, if w.share then .trigger else .watch none)
  | none =>
    if p.each then (.mine, p.name, .watch p.mon)
    else (p.who, p.name, p.key.getD (if p.rise.isSome then .rise else .trigger))

/-- 怪兽的效果、不在场上的卡的效果（手坑，墓地发动的、在墓地诱发的效果）：是哪张卡（发动时的样子），
发动的时候在哪里（`Link.body`） -/
structure Body where
  card : Card
  place : Place
  /-- 支付代价之后卡还在那里（墓地）：发动无效并除外、回到卡组的话，那张卡也除外、回到卡组（`State.whisk`）。
  作为代价丢弃、除外了的卡不是这样（ygopro 的 `IsRelateToEffect`） -/
  here : Bool := false
  /-- 场上的怪兽的起动效果、诱发即时效果、有代价的诱发效果：支付代价之前的那只怪兽。把自己解放作为代价的话已经不在场上了，
  「特殊召唤的怪兽的效果发动时」（`Chaining.doer`）还是看它 -/
  mon : Option Monster := none
  deriving Repr, DecidableEq

/-- 连锁上的一环 -/
structure Link where
  /-- 发动的一方 -/
  who : Side
  /-- 发动的卡（结算之后送去墓地；留在场上的卡和发动到灵摆区的灵摆怪兽卡放到场上，`State.settle`）；
  手坑是怪兽效果，卡已经作为代价丢弃了，这里是 `none` -/
  card : Option Card
  effect : Effect
  /-- 咒文速度 -/
  speed : Nat
  /-- 是陷阱卡的发动（盗贼的七道具只能无效陷阱卡） -/
  isTrap : Bool
  ref : Option Ref
  /-- 从魔法与陷阱区发动的卡原来的编号：留在场上的卡结算之后还用这个编号，
  所以连锁到旋风上发动的永续陷阱，结算之后还会被旋风破坏 -/
  src : Option Nat := none
  /-- 怪兽的诱发效果、起动效果（这时 `effect` 是 `trig.toEffect`） -/
  trig : Option TrigEffect := none
  /-- 作为发动的代价离场的怪兽诱发的效果：这一环结算之后（连锁结算完）才发动
  （「……时，可以……」的效果已经错过了时点，不在这里） -/
  after : List Pend := []
  /-- 在场上发动的怪兽效果（起动效果、诱发即时效果、反转效果、召唤成功时的效果）：这只怪兽的编号。
  这一环的发动被无效时破坏「那只怪兽」 -/
  mon : Option Nat := none
  /-- 通常召唤成功时诱发的怪兽效果（`Pend.onSummon`） -/
  onSummon : Bool := false
  /-- 这次发动支付了基本分、取除了自己的超量素材吗，是怪兽特殊召唤成功时诱发的吗（`Cue`、`State.cuesOf`） -/
  cues : List Cue := []
  /-- 怪兽效果发动时记下的誓约（`IgnAbility.oath`）：这一环的发动被无效的话去掉它（魔法陷阱卡的誓约在 `card` 上） -/
  oath : Oath := {}
  /-- 发动时那只怪兽（`mon`）的效果已经无效（`Monster.negate`）：这一环不处理效果，那只怪兽之后离场了也一样
  （ygopro 的 `add_chain` 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`，离场时不重置） -/
  negated : Bool := false
  /-- 魔法陷阱卡在墓地发动的效果（`GraveFx`）、从场上送去墓地时诱发的效果（`LeaveFx`）：`card` 是 `none`
  （卡已经除外了，或者在墓地里），但不是怪兽的效果（`NegAlt.monster`、`Trigger.monsterEffect`、`Trigger.chaining`
  不算它）；也不是卡的发动 -/
  spellFx : Bool := false
  /-- 不能对应这一环发动的卡和效果（`Card.limit`、`IgnAbility.limit`；`State.chainGag`） -/
  limit : ChainLimit := {}
  /-- 把自己特殊召唤的效果（`Rise`）：发动的卡还在手卡、墓地里，结算时特殊召唤（`State.riseBody`） -/
  rise : Option Riser := none
  /-- 场上的魔法陷阱卡自己的效果（`FieldFx`）：发动的卡留在场上，结算时看它还在不在（`State.baseOff`）；
  `card` 是 `none`，`spellFx` 是真。盖放的永续陷阱发动的同时用自己的效果的话（`State.setWith`）是那张卡的发动：
  `card` 是那张卡，`spellFx` 是假，和别的永续陷阱一样结算之后留在场上 -/
  base : Option Base := none
  /-- 怪兽看别的卡的诱发效果（`Pend.watch`）：结算时那只怪兽（`mon`）也要在场上的效果看它（`State.watchOff`） -/
  watch : Option Watch := none
  /-- 接着处理的效果（`State.followed`）：卡的（`Card.follow`）、怪兽的（`TrigAbility.follow`、`IgnAbility.follow`） -/
  follow : Option Follow := none
  /-- 这一环是前面一环的后半句（`Next.pick`、`State.sequel`），写着「可以」：可以选不做（`State.chooseStep`） -/
  may : Bool := false
  /-- 怪兽、不在场上的卡发动的效果是哪张卡的（`Body`；把自己特殊召唤的效果的卡在 `rise` 里，场上的魔法陷阱卡在 `base` 里） -/
  body : Option Body := none
  deriving Repr, DecidableEq

/-- 一环是怎么被无效的（`State.voided`、`Negation.mark`）：被无效的一环在无效它的一环之后马上处理（`State.skipVoid`） -/
inductive Voided where
  /-- 发动无效并破坏：发动的卡送去墓地，手卡里要把自己特殊召唤的卡也破坏。盗贼的七道具、神之宣告 -/
  | act
  /-- 发动无效，不破坏：发动的魔法陷阱卡照样送去墓地（发动无效的卡不留在场上），手卡的卡留在手卡。
  屋敷童、No.65 裁断魔人 -/
  | kept
  /-- 只是效果无效：发动照样成立（「1 回合 1 次」照样用掉），永续魔法陷阱卡、场地魔法留在场上。灰流丽 -/
  | fx
  /-- 效果无效并破坏：发动照样成立，发动的卡被破坏。超量诛罚 -/
  | broke
  /-- 发动无效，那张卡已经除外、回到手卡或者卡组了（`State.whisk`）。透破拔、龙星的九支 -/
  | moved
  deriving Repr, DecidableEq

/-- 这样无效的话，被无效的一环怎么处理 -/
def Negation.mark (z : Negation) : Voided :=
  if z.to.isSome then .moved else if z.soft then (if z.spare then .fx else .broke) else if z.spare then .kept else .act

/-- 离场的 1 只怪兽（`State.losses`、`State.lose`） -/
structure Loss where
  /-- 离场之前在哪一方场上 -/
  side : Side
  /-- 离场之前的样子 -/
  mon : Monster
  why : Gone
  /-- 是被破坏的。「破坏并除外」的也算（`Effect.wrecks`） -/
  broke : Bool
  /-- 送去了墓地（衍生物消失、灵摆怪兽加入额外卡组、除外的话没有） -/
  grave : Bool
  /-- 连着的卡离场，所以被那张卡的效果破坏（`State.dropBound`；活死人的呼声）：和别的怪兽不是同时离场的，也不是对方的效果 -/
  bound : Bool := false
  /-- 离场的时候下一张卡的编号（`State.nextId`）：之后才出场的卡看不到（`Happening.fresh`） -/
  before : Nat
  /-- 离场之后又发生了别的事（`State.missTiming`）：它的「……时，可以……」的效果错过时点 -/
  missed : Bool := false
  /-- 除外了（「离场的场合除外」的也算，`Monster.outcast`；衍生物没有） -/
  ban : Bool := false
  deriving Repr, DecidableEq

/-- 用一张卡作为素材召唤成功的怪兽（`Cause.made`） -/
structure Made where
  how : MatFor
  /-- 那只怪兽卡上写的样子（ygopro 的 `GetReasonCard`） -/
  card : Card
  id : Nat
  /-- 召唤成功时的攻击力（`TrigEffect.madeFor`） -/
  atk : Nat
  deriving Repr, DecidableEq

/-- 一件事说的是送去墓地（除外、离场）本身，还是另外的时点 -/
inductive Cause where
  | plain
  /-- 作为素材召唤的怪兽 `m` 召唤成功了（`BuryHow.used`；ygopro 的 `EVENT_BE_MATERIAL`）。卡已经在墓地、除外状态了 -/
  | made (m : Made)
  /-- 为发动怪兽卡 `c` 的效果作为代价送去墓地了（`BuryHow.fee`） -/
  | fee (c : Card)
  deriving Repr, DecidableEq

/-- 送去了墓地（或者离开了场上、除外了）的 1 张卡（`Happening.fell`，`State.burialNotices`） -/
structure Fell where
  /-- 持有者：进他的墓地（除外状态、手卡），效果由他发动 -/
  who : Side
  /-- 之前由谁控制（怪兽在哪一方场上，是哪一方的手卡、卡组，超量怪兽在哪一方场上） -/
  side : Side
  card : Card
  «from» : Origin
  why : Gone
  /-- 是被破坏的 -/
  broke : Bool := false
  /-- 送去了墓地（除外、灵摆怪兽加入额外卡组的话没有） -/
  grave : Bool := true
  /-- 效果被无效了的怪兽的编号（`Monster.dullId`） -/
  id : Option Nat := none
  /-- 之后又发生了别的事：「……时，可以……」的效果错过时点 -/
  missed : Bool := false
  /-- 场上的怪兽：是从哪里特殊召唤的（`Monster.sp`） -/
  sp : Option Birth := none
  /-- 除外了 -/
  ban : Bool := false
  /-- 场上的怪兽：离场之前是表侧表示 -/
  up : Bool := false
  /-- 场上的怪兽：离场之前是反转过的（`Monster.sprung`） -/
  sprung : Bool := false
  /-- 是哪张卡的效果（连锁的一环处理的时候，`Happening.told`）；代价、素材、战斗的话没有 -/
  src : Option Card := none
  /-- 从手卡丢弃的（被效果，`Effect.tosses`） -/
  toss : Bool := false
  /-- 里侧表示除外（从卡组最上面除外的代价，`Cost.banishTop`） -/
  down : Bool := false
  /-- 因为效果从卡组加入了手卡（`State.fetched`）：没有去墓地，也没有除外 -/
  add : Bool := false
  /-- 说的是哪个时点（`BuryHow.ok`） -/
  cause : Cause := .plain
  deriving Repr, DecidableEq

/-- 一个局面 -/
structure State where
  me : Player
  opp : Player
  phase : Phase := .main1
  /-- 这是先攻玩家的第一个回合：不能进行战斗阶段 -/
  firstTurn : Bool := false
  /-- 下一张上场的卡用的编号 -/
  nextId : Nat := 0
  /-- 进行中的攻击 -/
  battle : Option Attack := none
  /-- 打开着的响应窗口；`none` 是开放状态（回合玩家可以自由行动） -/
  window : Option Event := none
  /-- 连锁，最后加入的在最前面 -/
  chain : List Link := []
  /-- 现在有优先权的一方 -/
  priority : Side := .mine
  /-- 最后一次发动之后（或者窗口打开之后）连续放弃的次数；到 2 次就结算连锁、关闭窗口 -/
  passes : Nat := 0
  /-- 诱发了、还没有发动的效果，排在前面的先处理（这时由它的控制者行动，见 `State.actor`） -/
  pending : List Pend := []
  /-- 这回合已经使用过的「这个卡名的效果 1 回合只能使用 1 次」的效果（发动的一方、卡名、哪一种效果） -/
  used : List (Side × String × Ability) := []
  /-- 连锁结算到一半、停下来等着选卡：`chain` 是还没结算的各环，最前面的那一环要从卡组（手卡）选卡，
  由它的控制者选（见 `State.actor`）；记着的是已经被无效的各环。`none` 是没有在结算 -/
  resolving : Option (List Nat) := none
  /-- 这次连锁结算中从墓地离开的卡，按发生的顺序：哪一方的墓地，同时离开的是第几张。墓地的卡没有编号，
  连锁上以墓地的卡为对象的一环记的是位置；先结算的环让前面的卡离开墓地的话，位置要往前挪，
  对象自己离开了的话就不处理（`graveIdx`）。连锁结算完清空 -/
  graveOut : List (Side × List Nat) := []
  /-- 和 `graveOut` 一样，这次连锁结算中离开除外状态的卡（`Effect.reborn`、`Effect.recover` 的 `pile`）。
  连锁结算完清空 -/
  banOut : List (Side × List Nat) := []
  /-- 这次连锁里已经结算完、送去了墓地的卡（发动的一方、卡），按结算的顺序。ygopro 里它们要等整个连锁
  结算完才离场（`core.leave_confirmed`），结算后面的环时还在场上，数场上的卡时也要数（`State.chainCards`）。
  连锁结算完清空 -/
  leaving : List (Side × Card) := []
  /-- 直到这次连锁结束，双方都不能发动陷阱卡（`State.trapLock`）：通常召唤成功的怪兽有「这张卡召唤成功时，陷阱卡
  不能发动」（`MonsterSpec.sumNoTraps`，`State.summonSuccess`）。连锁结算完（没有连锁的话双方都放弃了优先权）时
  去掉（`State.resolveFrom`） -/
  noTrapChain : Bool := false
  /-- 这次连锁结算中效果被无效了的怪兽（发动的效果还在连锁上的）的编号：之后离场了，那个效果结算时也不处理
  （`State.silence`、`State.monNegated`；ygopro 的 `Duel.NegateRelatedChain`）。连锁结算完清空 -/
  silent : List Nat := []
  /-- 这个战斗阶段最后宣言攻击的怪兽的编号（ygopro 的 `core.attacker`：攻击结束以后也不清空，下一次攻击宣言时换掉，
  战斗阶段结束时清空，`State.endBattlePhase`）。古代的机械巨人的「这张卡攻击的场合」看它（`State.stLock`） -/
  lastAttacker : Option Nat := none
  /-- 最后宣言的那次攻击的攻击对象的编号（直接攻击是 `none`；ygopro 的 `core.attack_target`，和 `lastAttacker` 一样攻击结束
  以后也不清空）。「这张卡进行战斗的场合」看它（`State.fought`） -/
  lastTarget : Option Nat := none
  /-- 伤害步骤里有「战斗阶段结束」的效果处理了（`State.endBattle`；廷达魔三角之天使）：这次攻击结束的时候战斗阶段结束
  （`State.lull`；ygopro 的 `EFFECT_SKIP_BP`） -/
  bpOver : Bool := false
  /-- 最后宣言攻击的时候登记的「直到伤害步骤结束时不能发动……」（`GagFor.wielder`）：管哪一方、什么（`State.muted`；ygopro 的
  `EVENT_ATTACK_ANNOUNCE` 时登记、`RESET_PHASE+PHASE_DAMAGE` 时消失的 `EFFECT_CANNOT_ACTIVATE`） -/
  mutes : List (Side × Gag) := []
  /-- 这个战斗阶段更早的攻击（不包括最后宣言的那次）：攻击的怪兽的编号、攻击对象的编号（直接攻击是 `none`）。
  「可以向对方场上的全部怪兽各作 1 次攻击」看它（`State.allows`；ygopro 的 `card::announced_cards`） -/
  hits : List (Nat × Option Nat) := []
  /-- 「只再 1 次可以继续攻击」（`Strikes.encore`、`MonsterSpec.rerun`）的怪兽的编号：它的下一次攻击不看攻击次数。
  有怪兽宣言攻击的话清空（ygopro 的 `core.chain_attack`、`core.chain_attacker_id`） -/
  encore : Option Nat := none
  /-- 效果无效、去了墓地也还是无效的怪兽（`Monster.dulled`）的编号，和它的效果能不能发动（`true`：不能）。那只怪兽离场之后，
  它的「送去墓地时」这些效果发动了也不处理（`State.negatedMon`），或者不能发动（`State.usedUp`） -/
  felled : List (Nat × Bool) := []
  /-- 刚刚从场上送去墓地、被除外的怪兽（`State.lose`），场上的卡的「怪兽被破坏时」「怪兽送去墓地时」的效果还没有看
  （`State.mourn`）。每个动作之后都是空的 -/
  losses : List Loss := []
  /-- 接着结算的一环是怎么被无效的（`Voided`）；那一环处理的时候变回 `.act` -/
  voided : Voided := .act
  deriving Repr

/-- 两个局面逐栏相同吗。自动推导的 `DecidableEq` 比较后面的栏之前要先把前面的栏相等的证明代进去，内核算「`Follow.wait` 的
后半句做了什么没有」（`State.followed`）时会慢得多；`DecidableEq State` 用这个 -/
def State.same (a b : State) : Bool :=
  a.me == b.me && a.opp == b.opp && a.phase == b.phase && a.firstTurn == b.firstTurn && a.nextId == b.nextId &&
    a.battle == b.battle && a.window == b.window && a.chain == b.chain && a.priority == b.priority &&
    a.passes == b.passes && a.pending == b.pending && a.used == b.used && a.resolving == b.resolving &&
    a.graveOut == b.graveOut && a.banOut == b.banOut && a.leaving == b.leaving &&
    a.noTrapChain == b.noTrapChain && a.silent == b.silent && a.lastAttacker == b.lastAttacker &&
    a.lastTarget == b.lastTarget && a.bpOver == b.bpOver && a.mutes == b.mutes && a.hits == b.hits &&
    a.encore == b.encore && a.felled == b.felled && a.losses == b.losses && a.voided == b.voided

theorem State.same_iff {a b : State} : a.same b = true ↔ a = b := by
  cases a; cases b
  simp only [State.same, Bool.and_eq_true, beq_iff_eq, State.mk.injEq, and_assoc]

instance : DecidableEq State := fun a b => decidable_of_iff (a.same b = true) State.same_iff

/-- 场上的 1 张卡的位置：`side` 一方的怪兽区（`monster` 为真时）或者魔法与陷阱区的第 `idx` 张（从 0 开始）。
以复数的卡为对象的效果（`Target.cards`）用 -/
structure Spot where
  side : Side
  monster : Bool
  idx : Nat
  deriving Repr, DecidableEq

/-- 两个对象处理方法不同的效果（`Duo`）发动时选的一半的对象：场上的卡（`Half.fs` 的每个条件 1 张），回合玩家、对手的墓地的
第几张卡（编号从小到大），怪兽要放的位置（连接怪兽选主要怪兽区的一格；别的是 `.main`） -/
structure Aims where
  on : List Spot := []
  mine : List Nat := []
  opp : List Nat := []
  zone : Zone := .main
  deriving Repr, DecidableEq

/-- 效果的对象（动作里用位置指定） -/
inductive Target where
  /-- `side` 一方怪兽区的第 `idx` 只怪兽（从 0 开始） -/
  | monster (side : Side) (idx : Nat)
  /-- `side` 一方墓地的第 `idx` 张卡；特殊召唤的话放在 `zone`（连接怪兽要选主要怪兽区的一格 `.col c`，
  其他怪兽是 `.main`） -/
  | grave (side : Side) (idx : Nat) (zone : Zone := .main)
  /-- `side` 一方魔法与陷阱区的第 `idx` 张卡 -/
  | spellTrap (side : Side) (idx : Nat)
  /-- 自己卡组的第 `idx` 张卡（特殊召唤的话，`defense` 为真时守备表示）；只在结算时选卡用 -/
  | deck (idx : Nat) (defense : Bool)
  /-- 自己的第 `idx` 张手卡；只在结算时选卡用 -/
  | hand (idx : Nat) (defense : Bool)
  /-- 自己墓地的第 `idx` 张卡（特殊召唤的话，`defense` 为真时守备表示）；只在结算时选卡用 -/
  | gy (idx : Nat) (defense : Bool)
  /-- 融合召唤额外卡组的第 `idx` 张卡，素材是第 `hand` 这几张手卡（编号从小到大）和自己怪兽区的第 `field` 这几只怪兽
  （编号从小到大），`defense` 为真时守备表示，放在 `zone`（主要怪兽区 `.main` 或者额外怪兽区）；只在结算时选卡用。
  别的地方的素材写在 `more` 里（编号从小到大；`matSrc`）：对方场上的第 `i` 只怪兽是 `6 * i`，自己墓地的第 `i` 张卡是
  `6 * i + 1`，对方墓地的 `6 * i + 2`，自己除外的 `6 * i + 3`，自己卡组的 `6 * i + 4`，自己额外卡组的 `6 * i + 5` -/
  | fusion (idx : Nat) (hand field : List Nat) (defense : Bool) (zone : Zone := .main) (more : List Nat := [])
  /-- 仪式召唤第 `idx` 张手卡，解放第 `hand` 这几张手卡（编号从小到大，不含第 `idx` 张）和自己怪兽区的第 `field` 这几只怪兽
  （编号从小到大），`defense` 为真时守备表示；只在结算时选卡用。仪式怪兽在别的地方的话 `src` 是那个地方，
  别的地方的素材写在 `more` 里（和 `fusion` 一样，见 `matSrc`） -/
  | ritual (idx : Nat) (hand field : List Nat) (defense : Bool) (src : MatSrc := .hand) (more : List Nat := [])
  /-- 金满之壶回到卡组的卡：自己墓地的第 `gy` 这几张和额外卡组里表侧表示的第 `ups` 这几张（编号从小到大）；
  只在结算时选卡用 -/
  | refill (gy ups : List Nat)
  /-- 天使的施舍丢弃的手卡：抽卡之后的第 `hand` 这几张手卡（编号从小到大；抽到的卡排在原来的手卡后面）；
  只在结算时选卡用 -/
  | discard (hand : List Nat)
  /-- `side` 一方怪兽区的第 `idx` 只怪兽，得到控制权之后放在自己的 `zone`（连接怪兽选主要怪兽区的一格 `.col c`，
  其他怪兽是 `.main`；`Effect.control`） -/
  | take (side : Side) (idx : Nat) (zone : Zone)
  /-- 场上的这几张卡（按选的顺序），以复数的卡为对象的效果（`Effect.destroyCards`） -/
  | cards (spots : List Spot)
  /-- 「从以下效果选择 1 个发动」的卡发动第 `k + 2` 个效果（`Card.alt` 的第 `k` 个，从 0 数起），没有对象。
  别的对象（包括没有对象）是发动第 1 个效果。手卡、墓地里把自己特殊召唤的诱发效果（`Rise.on`）的 `.alt 0` 是选守备表示
  （`Pend.lies`） -/
  | alt (k : Nat)
  /-- 发动第 `k + 2` 个效果（`Card.alt` 的第 `k` 个），对象是 `t` -/
  | altAt (k : Nat) (t : Target)
  /-- 任意数量特殊召唤（`Effect.swarm`）的卡：自己卡组（手卡）的这几张，每张是编号和是否守备表示（编号从小到大；
  里侧守备表示的话都是 `true`）；可以一张也不选的话可以是空的。只在结算时选卡用 -/
  | many (picks : List (Nat × Bool))
  /-- `side` 一方除外状态的第 `idx` 张卡（从 0 开始，按除外的顺序）；特殊召唤的话放在 `zone`（同 `grave`）。
  以除外状态的怪兽为对象特殊召唤、加入手卡的卡（`Effect.reborn`、`Effect.recover` 的 `pile`） -/
  | banished (side : Side) (idx : Nat) (zone : Zone := .main)
  /-- 回合玩家的墓地的第 `mine` 这几张卡和对手的墓地的第 `opp` 这几张卡（编号从小到大），以墓地的复数的卡为对象的效果
  （`Effect.graves`） -/
  | graves (mine opp : List Nat)
  /-- 回合玩家的第 `mine` 只怪兽和对手的第 `opp` 只怪兽交换控制权（`Effect.swap`）：回合玩家的放在对手的 `z`，
  对手的放在回合玩家的 `w`（连接怪兽选主要怪兽区的一格 `.col c`，其他怪兽是 `.main`） -/
  | swap (mine : Nat) (z : Zone) (opp : Nat) (w : Zone)
  /-- 回合玩家场上的怪兽的第 `mine` 这几个、对手场上的怪兽的第 `opp` 这几个超量素材（编号见 `matIdx`，从小到大）；
  `to`：还要选自己的第 `to` 只怪兽来接受它（叠光吞噬者）。只在结算时选卡用 -/
  | mats (mine opp : List Nat) (to : Option Nat := none)
  /-- 两个对象，处理的方法不同（`Duo`）：前一半的、后一半的 -/
  | duo (a b : Aims)
  deriving Repr, DecidableEq

/-- 有优先权的一方的一个动作 -/
inductive Action where
  /-- 通常召唤第 `idx` 张手卡，解放自己怪兽区的 `tributes` 这几只怪兽（编号从小到大） -/
  | summon (idx : Nat) (tributes : List Nat)
  /-- 把第 `idx` 张手卡里侧守备表示盖放，解放 `tributes` -/
  | set (idx : Nat) (tributes : List Nat)
  /-- 发动第 `idx` 张手卡（魔法卡，或者手坑），对象是 `target`。
  代价是丢弃手卡的话，`discard` 是丢弃的那几张手卡（发动的卡离开手卡**之后**的编号，从小到大）；否则是 `[]` -/
  | activate (idx : Nat) (target : Option Target) (discard : List Nat := [])
  /-- 发动魔法与陷阱区里盖放的第 `idx` 张卡，对象是 `target`，`discard` 同上 -/
  | activateSet (idx : Nat) (target : Option Target) (discard : List Nat := [])
  /-- 改变自己第 `idx` 只怪兽的表示形式（里侧守备表示的是反转召唤） -/
  | changePosition (idx : Nat)
  /-- 再度召唤：把自己场上表侧表示的第 `idx` 只怪兽（还没有再度召唤的二重怪兽）再 1 次通常召唤 -/
  | again (idx : Nat)
  /-- 从主要阶段 1 进入战斗阶段 -/
  | toBattle
  /-- 结束战斗阶段，进入主要阶段 2 -/
  | toMain2
  /-- 自己第 `idx` 只怪兽攻击对方第 `target` 只怪兽；`none` 是直接攻击 -/
  | attack (idx : Nat) (target : Option Nat)
  /-- 不发动：放弃这次优先权；或者不发动排在最前面的诱发效果（只能是选发效果，或者现在没法发动的必发效果） -/
  | pass
  /-- 发动第 `idx` 个诱发了的效果，对象是 `target`。只能是和排在最前面的那个同一类的效果
  （同一方的、都是必发或者都是选发）：同一类的几个效果组成连锁的顺序由控制者决定。`cost` 是选的代价（`Pend.cost`，
  和 `ignite` 的 `tributes` 一样写），对象的位置是支付代价之后的 -/
  | trigger (idx : Nat) (target : Option Target) (cost : List Nat := [])
  /-- 连锁结算到要选卡的一环时，选自己卡组（手卡）里的一张卡（`target` 是 `.deck` 或 `.hand`） -/
  | choose (target : Option Target)
  /-- 发动自己第 `idx` 只怪兽的起动效果，作为代价解放自己怪兽区的 `tributes` 这几只怪兽（编号从小到大；
  解放这张卡自己的效果是 `[idx]`；代价是取除超量素材的话，是取除的这只怪兽的第几个超量素材；
  代价是丢弃手卡的话，是丢弃的第几张手卡），
  对象是 `target`（支付代价**之后**的场上的位置） -/
  | ignite (idx : Nat) (tributes : List Nat) (target : Option Target)
  /-- 有优先权的一方发动自己第 `idx` 只怪兽的诱发即时效果，对象是 `target`（支付代价**之后**的场上的位置）；
  代价是取除超量素材的话，`mats` 是取除的第几个超量素材（编号从小到大） -/
  | quick (idx : Nat) (target : Option Target) (mats : List Nat := [])
  /-- 同调、超量、连接召唤额外卡组的第 `idx` 张卡，素材是自己怪兽区的 `mats` 这几只怪兽（编号从小到大），
  `defense` 为真时表侧守备表示（连接怪兽不行），放在 `zone`（同调、超量怪兽：主要怪兽区 `.main` 或者额外怪兽区；
  连接怪兽：额外怪兽区，或者主要怪兽区里有连接标记指着的一格 `.col c`） -/
  | extraSummon (idx : Nat) (mats : List Nat) (defense : Bool) (zone : Zone := .main)
  /-- 灵摆召唤：自己的 `hand` 这几张手卡（编号从小到大，各自为真时表侧守备表示），
  和额外卡组里表侧表示的灵摆怪兽（`up = some (j, defense, zone)`：第 `j` 张，放在额外怪兽区或者连接标记指着的一格） -/
  | pendulum (hand : List (Nat × Bool)) (up : Option (Nat × Bool × Zone))
  /-- 把第 `idx` 张手卡（灵摆怪兽卡）当作魔法卡在灵摆区发动 -/
  | scale (idx : Nat)
  /-- 召唤规则的特殊召唤第 `idx` 张手卡（`MonsterSpec.proc`），`defense` 为真时表侧守备表示；
  `cost` 是代价：丢弃的手卡（这张卡离开手卡**之后**的编号）、解放的怪兽或者除外的自己墓地的卡的编号（从小到大），
  没有代价时是 `[]`。`src` 不是 `hand` 的话是卡组、墓地、额外卡组的第 `idx` 张卡（`MonsterSpec.far`），代价的编号也是
  这张卡离开那里之后的 -/
  | proc (idx : Nat) (defense : Bool) (cost : List Nat) (src : Birth := .hand)
  /-- 发动自己墓地的第 `idx` 张卡的墓地的效果（`GraveFx`）：把这张卡除外，`cost` 是另外的代价丢弃的手卡（编号从小到大），
  对象是 `target`（这张卡除外、支付代价**之后**的位置） -/
  | activateGrave (idx : Nat) (target : Option Target) (cost : List Nat := [])
  /-- 发动自己的第 `idx` 张手卡（`fromGrave` 为真时是墓地的第 `idx` 张卡）把自己特殊召唤的效果（`Rise`）：
  `cost` 是代价选的手卡、墓地的卡（不算这张卡的编号，从小到大），对象是 `target`（支付代价**之后**的位置） -/
  | rise (fromGrave : Bool) (idx : Nat) (target : Option Target) (cost : List Nat := [])
  /-- 发动自己魔法与陷阱区里的第 `idx` 张表侧表示的卡自己的第 `k` 个效果（`Card.fieldFx`）：`cost` 是代价选的
  手卡、怪兽、墓地的卡（编号从小到大），对象是 `target`（支付代价**之后**的位置）。第 `idx` 张是盖放的永续陷阱的话，
  发动那张卡，同时用这个效果（`State.setWith`）；只发动那张卡是 `Action.activateSet` -/
  | activateField (idx k : Nat) (target : Option Target) (cost : List Nat := [])
  deriving Repr, DecidableEq

/-! ## 小工具 -/

def State.player (s : State) : Side → Player
  | .mine => s.me
  | .opp => s.opp

def State.modifyPlayer (s : State) (side : Side) (f : Player → Player) : State :=
  match side with
  | .mine => { s with me := f s.me }
  | .opp => { s with opp := f s.opp }

/-- 把列表第 `i` 个元素换成 `f` 作用后的结果（越界时不变） -/
def updateAt {α : Type} (f : α → α) : List α → Nat → List α
  | [], _ => []
  | x :: xs, 0 => f x :: xs
  | x :: xs, n + 1 => x :: updateAt f xs n

/-- 列表里编号在 `idxs` 中的元素（`base` 是第一个元素的编号） -/
def pickIdxs {α : Type} (idxs : List Nat) : List α → (base : Nat := 0) → List α
  | [], _ => []
  | x :: xs, i => if i ∈ idxs then x :: pickIdxs idxs xs (i + 1) else pickIdxs idxs xs (i + 1)

/-- 去掉编号在 `idxs` 中的元素后剩下的列表 -/
def dropIdxs {α : Type} (idxs : List Nat) : List α → (base : Nat := 0) → List α
  | [], _ => []
  | x :: xs, i => if i ∈ idxs then dropIdxs idxs xs (i + 1) else x :: dropIdxs idxs xs (i + 1)

/-- 严格递增 -/
def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasing (b :: rest)

/-- 通常召唤这只怪兽要解放几只：4 星以下 0 只，5～6 星 1 只，7 星以上 2 只 -/
def tributesFor (level : Nat) : Nat :=
  if level ≤ 4 then 0 else if level ≤ 6 then 1 else 2

/-- 每次战斗阶段最多能攻击几次。「连击」怪兽（`MonsterSpec.combo`）算 2 次：真的能攻击几次看 `Monster.maxAttacks` -/
def MonsterSpec.maxAttacks (m : MonsterSpec) : Nat := if m.doubleAttack || m.combo then 2 else 1

/-- 这只怪兽这回合能攻击几次：「连击」怪兽（`MonsterSpec.combo`）没有记下 2 环以上的连锁（`Monster.comboed`）的话只有 1 次 -/
def Monster.maxAttacks (m : Monster) : Nat := if m.spec.combo && !m.comboed then 1 else m.spec.maxAttacks

/-- 现在的攻击力 -/
def Monster.atk (m : Monster) : Nat := m.spec.atk + m.atkBonus

def Monster.dfn (m : Monster) : Nat := m.spec.dfn

/-- 在场上的原本攻击力：「原本的攻击力变成……」（`Monster.batk`，收缩）的话是那个数值；
没有的话看召唤方法决定的（`Monster.made`，炮手龙），也没有的话是卡上的数值。
「原本的攻击力变成……的数量 × `n`」（无限恐龙，`StatPer.base`）要看局面，见 `State.origAtkOf` -/
def Monster.origAtk (m : Monster) : Nat := m.batk.getD ((m.made.map Prod.fst).getD m.spec.atk)

/-- 在场上的原本守备力 -/
def Monster.origDfn (m : Monster) : Nat := m.bdfn.getD ((m.made.map Prod.snd).getD m.spec.dfn)

/-- 上升下降从哪个数值算起：「攻击力变成……」（`Monster.fatk`）的话是变成的数值，否则是原本攻击力 -/
def Monster.startAtk (m : Monster) : Nat := (m.fatk.map Fix.n).getD m.origAtk

def Monster.startDfn (m : Monster) : Nat := (m.fdfn.map Fix.n).getD m.origDfn

/-- 对这只怪兽的攻击力已经不算的来源（`Fix.seen`） -/
def Monster.seenAtk (m : Monster) : List Nat := (m.fatk.map Fix.seen).getD []

def Monster.seenDfn (m : Monster) : List Nat := (m.fdfn.map Fix.seen).getD []

/-- 攻击力变成 `x`（`Effect.setStat`）：之前的上升下降都清零 -/
def Monster.fixAtk (m : Monster) (x : Fix) : Monster :=
  { m with fatk := some x, atkBonus := 0, atkLoss := 0, own := { m.own with atkUp := 0, atkDown := 0 },
           ebbs := m.ebbs.map fun e => { e with atk := 0 } }

/-- 守备力变成 `x` -/
def Monster.fixDfn (m : Monster) (x : Fix) : Monster :=
  { m with fdfn := some x, defBonus := 0, defLoss := 0, own := { m.own with defUp := 0, defDown := 0 },
           ebbs := m.ebbs.map fun e => { e with dfn := 0 } }

/-- 刚上升的攻击力 `a`、守备力 `d` 到 `t` 的时候消失（`Ebb`；`none` 的话直到回合结束，什么也不用记） -/
def Monster.ebbing (m : Monster) (t : Option Until) (a d : Nat) (own : Bool) : Monster :=
  match t with
  | some till => { m with ebbs := { till, atk := a, dfn := d, own } :: m.ebbs }
  | none => m

/-- 有到伤害步骤、战斗阶段结束时消失的变化吗（`Monster.ebbs`、`Fix.till`） -/
def Monster.waning (m : Monster) : Bool :=
  !m.ebbs.isEmpty || m.fatk.any (·.till.isSome) || m.fdfn.any (·.till.isSome)

/-- 到了 `u` 的时候：到这时为止的上升（`Monster.ebbs`）减掉，「变成……」的数值（`Fix.till`）消失 -/
def Monster.settled (m : Monster) (u : Until) : Monster :=
  if m.waning then
    let es := m.ebbs.filter (·.till.over u)
    let os := es.filter (·.own)
    { m with atkBonus := m.atkBonus - (es.map Ebb.atk).sum, defBonus := m.defBonus - (es.map Ebb.dfn).sum,
             own := { m.own with atkUp := m.own.atkUp - (os.map Ebb.atk).sum,
                                 defUp := m.own.defUp - (os.map Ebb.dfn).sum },
             fatk := m.fatk.filter (!·.till.any (·.over u)), fdfn := m.fdfn.filter (!·.till.any (·.over u)),
             ebbs := m.ebbs.filter (!·.till.over u) }
  else m

def Monster.faceUp (m : Monster) : Bool := m.pos != .faceDown

/-- 这回合召唤、盖放、反转召唤、特殊召唤的怪兽（ygopro 的 `STATUS_SUMMON_TURN`、`STATUS_FLIP_SUMMON_TURN`、
`STATUS_SPSUMMON_TURN` 之一；`MonsterFilter.fresh`） -/
def Monster.fresh (m : Monster) : Bool := m.summoned || m.flipUp

/-- 反转过的怪兽：在场上从里侧表示变成过表侧表示（反转召唤、用效果翻开、受到攻击），现在还是表侧表示（`Burial.sprung`；
ygopro 在 `EVENT_FLIP` 时给怪兽留的记号，变成里侧表示的话没有了） -/
def Monster.sprung (m : Monster) : Bool := m.faceUp && (m.flipUp || m.turnedUp)

/-- 「可以攻击的场合必须作出攻击」（`MonsterSpec.mustAttack`；扩散的波动给的 `Monster.wave`） -/
def Monster.mustAttack (m : Monster) : Bool := m.spec.mustAttack || m.wave

/-- 「可以向对方场上的全部怪兽各作 1 次攻击」（`MonsterSpec.attackAll`；扩散的波动给的 `Monster.wave`） -/
def Monster.attackAll (m : Monster) : Bool := m.spec.attackAll || m.wave

/-- `Monster.attackAll` 的怪兽可以这样攻击怪兽 `d` 吗（`MonsterSpec.sweeps`；扩散的波动不限） -/
def Monster.sweepOk (m d : Monster) : Bool := m.wave || m.spec.sweeps.ok d.sp

/-- 反转怪兽（有「反转：」的效果；ygopro 的 `TYPE_FLIP`） -/
def MonsterSpec.isFlip (m : MonsterSpec) : Bool := m.trigger.any (·.when == .flip) && !m.notFlip

/-- 有等级的怪兽：超量怪兽有阶级、连接怪兽有连接标记，都没有等级（`level` 是 0）。
所以「4 星以上」这样的条件对它们不成立，它们也不能作为同调、超量召唤的素材 -/
def MonsterSpec.hasLevel (m : MonsterSpec) : Bool :=
  match m.extra with
  | some (.xyz ..) | some (.link ..) => false
  | _ => true

/-- 等级 `n` 变化一次之后（中途可以不到 1，最后才看，见 `Monster.level`） -/
def LvOp.app : LvOp → Int → Int
  | .to k, _ => k
  | .up k, n => n + k
  | .down k, n => n - k

/-- 场上的怪兽现在的等级：卡上写的等级按顺序变化（`Monster.lvs`）。「变成 `n` 星」之前的上升下降不再算，之后的照样算；
最后最少是 1（ygopro 的 `card::get_level`）。没有等级的怪兽（`MonsterSpec.hasLevel`）是 0 -/
def Monster.level (m : Monster) : Nat :=
  if m.lvs.isEmpty || !m.spec.hasLevel then m.spec.level
  else max 1 (m.lvs.foldl (fun n x => x.1.app n) (m.spec.level : Int)).toNat

/-- 怪兽现在的等级和原本的（卡上写的）等级不同（没有等级的不算；`Control.shifted`） -/
def Monster.shifted (m : Monster) : Bool := m.spec.hasLevel && m.level != m.spec.level

/-- 原本的样子：效果被无效的怪兽是无效之前的（`Monster.base`） -/
def Monster.orig (m : Monster) : MonsterSpec := m.base.getD m.spec

/-- 离场时变成的卡：效果被无效的怪兽变回原本的卡；从手卡发动的效果的栏目照 `MonsterSpec.handUse` 恢复 -/
def Monster.toCard (m : Monster) : Card :=
  { name := m.name, kind := .monster m.orig, series := m.series, proper := !m.improper, outcast := m.outcast,
    dull := m.dulled, once := m.orig.handUse.once, sendCost := m.orig.handUse.sendCost,
    ifControl := m.orig.handUse.ifControl, follow := m.orig.handUse.follow, share := m.orig.handUse.share }

/-- 怪兽卡从手卡发动的效果的那些栏目（和 `MonsterSpec.handUse` 一样） -/
def Card.handUse (c : Card) : HandUse :=
  { once := c.once, sendCost := c.sendCost, ifControl := c.ifControl, follow := c.follow, share := c.share }

/-- 去掉持续效果的样子（效果被无效的怪兽在场上时）：等级、攻击力、守备力、种族、属性、卡的种类（通常怪兽、调整、
额外卡组的怪兽、灵摆刻度）这些不是效果的留着；贯穿、直接攻击、攻击两次（连击）、攻击力上升的效果、怪兽的持续效果、
不会被战斗破坏、可以作为 2 只的数量解放、「只在伤害步骤内」的攻击力变化、封锁陷阱卡的效果（人造人-念力震慑者、
漆黑的战士 狼人、鹰眼）、攻击之后变成守备表示的效果（长枪龙、哥布林突击部队）、攻击的限制（古代的机械巨人、
过迟的兽人、巨角猛犸）、场上当作别的卡名、「场上只能有 1 张」都没有了。
发动的效果（起动效果、诱发即时效果、诱发效果）留着：ygopro 里效果无效的怪兽照样能发动
（`effect::is_activateable` 不看 `STATUS_DISABLED`），只是不处理效果（`Link.negated`、`State.monNegated`）；
「这张卡不能特殊召唤」、仪式怪兽、召唤规则的特殊召唤、可以不用解放作召唤、手坑这些只在场上以外用的也留着。
二重怪兽例外：发动的效果也没有了（发动条件 `aux.IsDualState` 要求效果没有被无效） -/
def MonsterSpec.strip (m : MonsterSpec) : MonsterSpec :=
  { m with piercing := false, directAttack := false, doubleAttack := false, combo := false, atkPer := none,
           boosts := [], fluxes := [], battleProof := none, shields := [], exempts := [],
           noBattleDamage := false, noEffectDamage := false,
           doubleTribute := none,
           inBattle := [], noTraps := false, foeNoTrapsInBattle := false, spLock := none, spLockFoe := false,
           sumNoTraps := false, defAfterAttack := false, defAtBattleEnd := false, screen := none,
           directIf := none, noSTOnAttack := false, lateAttack := false, lateFlip := false, lockAttack := none,
           leads := none,
           twiceWith := none,
           halfDeals := false, noDeals := false, halfTakes := false, onlyDirect := false, mustAttack := false,
           noDirect := none,
           twiceFoe := false, attackAll := false, rerun := none, pierceIf := none, attackFirst := false,
           steady := false, hush := none, atkNeed := none, sole := .any, fieldName := none, hold := none,
           sumGag := none,
           trigger := if m.gemini then none else m.trigger, ignition := if m.gemini then none else m.ignition,
           quick := if m.gemini then none else m.quick, watch := if m.gemini then none else m.watch,
           also := if m.gemini then none else m.also }

/-- 场上的怪兽看别的卡的诱发效果（`MonsterSpec.watch`、`MonsterSpec.also`） -/
def MonsterSpec.watches (m : MonsterSpec) : List Watch := m.watch.toList ++ m.also.toList

/-- 「这张卡被送去墓地的场合」的效果（`MonsterSpec.burial`）。二重怪兽在墓地里是通常怪兽，没有 -/
def Card.burial (c : Card) : Option Burial :=
  match c.kind with
  | .monster m => if m.gemini then none else m.burial
  | _ => none

/-- 「这张卡被除外的场合」「从场上离开的场合」的效果：怪兽的（`MonsterSpec.exile`；二重怪兽在场上以外是通常怪兽，没有），
魔法陷阱卡的（`Card.exileFx`） -/
def Card.exile (c : Card) : Option Burial :=
  match c.kind with
  | .monster m => if m.gemini then none else m.exile
  | _ => c.exileFx

/-- 卡 `c` 离开原来的地方时会诱发的它自己的效果：「被送去墓地的场合」（`Card.burial`），「被除外的场合」「从场上离开的场合」
（`Card.exile`） -/
def Card.burials (c : Card) : List Burial := c.burial.toList ++ c.exile.toList

/-- 从手卡、墓地发动的效果和别的效果 1 回合只能有 1 次使用其中任意 1 个的卡：写在卡上（`Card.share`），或者「被送去墓地的场合」
「被除外的场合」的效果、手卡·墓地的诱发效果是这样的（`Burial.shared`、`Rise.shared`） -/
def Card.sharing (c : Card) : Bool :=
  c.share || c.burials.any (·.shared) || match c.kind with | .monster m => m.rise.any (·.shared) | _ => false

/-- 这个效果的「1 回合 1 次」记成哪一种（`State.used`）：和这张卡别的效果一共 1 次的（`Burial.shared`）记成诱发效果；
「被除外的场合」「从场上离开的场合」的单独记，和「送去墓地的场合」是同一个效果的话（`Burial.twin`）记在一起 -/
def Burial.key (b : Burial) : Ability :=
  if b.shared then .trigger else if (b.ban || b.away || b.hand) && !b.twin then .exile else .burial

/-- 二重怪兽在场上还没有再度召唤的样子：当作通常怪兽，没有效果 -/
def MonsterSpec.dormant (m : MonsterSpec) : MonsterSpec := { m.strip with normal := true }

/-- 这只怪兽的效果无效（禁忌的圣杯、废品同调士）：去掉持续效果（`MonsterSpec.strip`），记下原本的样子（`Monster.base`），
它自己的效果给自己的攻击力·守备力变化、保护也消失（`Monster.own`、`Fix.own`、`Monster.made`、`Ward.own`），
发动的效果结算时不处理（`State.monNegated`）。
直到它离场；变成里侧表示也不恢复（见 `Basic.lean` 开头的「简化」）。没有再度召唤的二重怪兽的效果被无效的话，变成没有效果的
效果怪兽，不能再度召唤（ygopro：`Auxiliary.EnableDualAttribute` 的几个效果自己也被无效了） -/
def Monster.negate (m : Monster) : Monster :=
  { m with spec := { m.spec.strip with normal := m.spec.normal && !m.asleep }, base := some m.orig, asleep := false,
           own := {}, made := none,
           atkBonus := m.atkBonus - m.own.atkUp, atkLoss := m.atkLoss - m.own.atkDown,
           defBonus := m.defBonus - m.own.defUp, defLoss := m.defLoss - m.own.defDown,
           fatk := m.fatk.filter (!·.own), fdfn := m.fdfn.filter (!·.own), ebbs := m.ebbs.filter (!·.own),
           lvs := m.lvs.filter (!·.2), wards := m.wards.filter (!·.own) }

/-- 效果无效（`Monster.negate`），去了墓地也还是无效（`Monster.dulled`；`bar`：也不能发动） -/
def Monster.dullBy (bar : Bool) (m : Monster) : Monster := { m with dulled := some (bar || m.dulled.getD false) }

/-- 效果无效了的怪兽（`Monster.dulled`）留在场上的话也没有效果 -/
def Monster.hushed (m : Monster) : Monster := if m.dulled.isSome then m.negate else m

/-- 这只怪兽的效果被无效了（`Monster.negate`；没有再度召唤的二重怪兽不算） -/
def Monster.muted (m : Monster) : Bool := m.base.isSome && !m.asleep

/-- 二重怪兽（`MonsterSpec.gemini`）刚表侧表示出现在场上、或者变成里侧表示的样子：还没有再度召唤，当作通常怪兽
（`MonsterSpec.dormant`）。别的怪兽、效果被无效的怪兽、已经是这样的不变 -/
def Monster.doze (m : Monster) : Monster :=
  let b := m.spec.gemini && m.base.isNone
  { m with spec := if b then m.spec.dormant else m.spec, base := if b then some m.spec else m.base,
           asleep := b || m.asleep, made := if b then none else m.made }

/-- 二重怪兽变成「再度召唤的状态」（ygopro 的 `card::EnableDualState`；`w` 为假时不变）：当作效果怪兽，得到效果。
「这张卡的原本攻击力变成……」（`MonsterSpec.madeStat`；龙影鱼 雷龙鳐）这时开始适用。别的怪兽不变 -/
def Monster.wake (m : Monster) (w : Bool := true) : Monster :=
  let b := w && m.asleep
  { m with spec := if b then m.orig else m.spec, base := if b then none else m.base, asleep := !b && m.asleep,
           made := if b then m.orig.madeStat else m.made }

@[simp] theorem Monster.doze_orig (m : Monster) : m.doze.orig = m.orig := by
  unfold Monster.orig Monster.doze
  cases hb : m.base <;> cases hg : m.spec.gemini <;> rfl
@[simp] theorem Monster.wake_orig (m : Monster) (w : Bool) : (m.wake w).orig = m.orig := by
  unfold Monster.wake
  cases w <;> cases h : m.asleep <;> rfl
@[simp] theorem Monster.doze_toCard (m : Monster) : m.doze.toCard = m.toCard := by
  unfold Monster.toCard
  rw [Monster.doze_orig]; rfl
@[simp] theorem Monster.wake_toCard (m : Monster) (w : Bool) : (m.wake w).toCard = m.toCard := by
  unfold Monster.toCard
  rw [Monster.wake_orig]; rfl

/-- 不是二重怪兽的话 `Monster.doze` 什么都不变 -/
theorem Monster.doze_eq (m : Monster) (h : m.spec.gemini = false) : m.doze = m := by
  cases m; simp_all [Monster.doze]

/-- 已经再度召唤的、不是二重怪兽的话 `Monster.wake` 什么都不变 -/
theorem Monster.wake_eq (m : Monster) (w : Bool) (h : m.asleep = false) : m.wake w = m := by
  cases m; simp_all [Monster.wake]

@[simp] theorem Monster.wake_false (m : Monster) : m.wake false = m := by cases m; simp [Monster.wake]

/-- `b` 为真时效果无效 -/
def Monster.negateIf (b : Bool) (m : Monster) : Monster := if b then m.negate else m

@[simp] theorem Monster.negateIf_pos (b : Bool) (m : Monster) : (m.negateIf b).pos = m.pos := by cases b <;> rfl
@[simp] theorem Monster.negateIf_summoned (b : Bool) (m : Monster) : (m.negateIf b).summoned = m.summoned := by
  cases b <;> rfl
@[simp] theorem Monster.negateIf_xyzMats (b : Bool) (m : Monster) : (m.negateIf b).xyzMats = m.xyzMats := by
  cases b <;> rfl
@[simp] theorem Monster.negateIf_id (b : Bool) (m : Monster) : (m.negateIf b).id = m.id := by cases b <;> rfl
@[simp] theorem Monster.negateIf_zone (b : Bool) (m : Monster) : (m.negateIf b).zone = m.zone := by cases b <;> rfl
@[simp] theorem Monster.negateIf_name (b : Bool) (m : Monster) : (m.negateIf b).name = m.name := by cases b <;> rfl
@[simp] theorem Monster.negateIf_foreign (b : Bool) (m : Monster) : (m.negateIf b).foreign = m.foreign := by
  cases b <;> rfl
@[simp] theorem Monster.negateIf_false (m : Monster) : m.negateIf false = m := rfl
@[simp] theorem Monster.doze_pos (m : Monster) : m.doze.pos = m.pos := rfl
@[simp] theorem Monster.doze_summoned (m : Monster) : m.doze.summoned = m.summoned := rfl
@[simp] theorem Monster.doze_xyzMats (m : Monster) : m.doze.xyzMats = m.xyzMats := rfl
@[simp] theorem Monster.doze_id (m : Monster) : m.doze.id = m.id := rfl
@[simp] theorem Monster.doze_zone (m : Monster) : m.doze.zone = m.zone := rfl
@[simp] theorem Monster.doze_name (m : Monster) : m.doze.name = m.name := rfl
@[simp] theorem Monster.doze_foreign (m : Monster) : m.doze.foreign = m.foreign := rfl
@[simp] theorem Monster.wake_pos (m : Monster) (w : Bool) : (m.wake w).pos = m.pos := rfl
@[simp] theorem Monster.wake_summoned (m : Monster) (w : Bool) : (m.wake w).summoned = m.summoned := rfl
@[simp] theorem Monster.wake_xyzMats (m : Monster) (w : Bool) : (m.wake w).xyzMats = m.xyzMats := rfl
@[simp] theorem Monster.wake_id (m : Monster) (w : Bool) : (m.wake w).id = m.id := rfl
@[simp] theorem Monster.wake_zone (m : Monster) (w : Bool) : (m.wake w).zone = m.zone := rfl
@[simp] theorem Monster.wake_name (m : Monster) (w : Bool) : (m.wake w).name = m.name := rfl
@[simp] theorem Monster.wake_foreign (m : Monster) (w : Bool) : (m.wake w).foreign = m.foreign := rfl

/-- 看卡名的条件（`CardFilter.matches`）里的卡名：当作别的卡名的话是那个（`MonsterSpec.callName`）。
「这个卡名的效果 1 回合 1 次」看的还是卡上的名字 -/
def Card.call (c : Card) : String :=
  match c.kind with
  | .monster spec => spec.callName.getD c.name
  | _ => c.name

/-- 卡表侧表示出场之后的卡名（`MonsterSpec.fieldName`，没有的话和 `Card.call` 一样） -/
def Card.fieldCall (c : Card) : String :=
  match c.kind with
  | .monster spec => spec.fieldName.getD c.call
  | _ => c.call

/-- 卡上写的「……在场上只能有 1 张表侧表示存在」（`MonsterSpec.sole`；场上的怪兽 `Monster.toCard` 是卡上写的样子，
效果被无效也不变） -/
def Card.sole (c : Card) : Sole :=
  match c.kind with
  | .monster spec => spec.sole
  | _ => .any

/-- 「1 回合只能特殊召唤 1 次」（`MonsterSpec.spOnce`） -/
def Card.spOnce (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.spOnce
  | _ => false

/-- 卡名当作 `n` 使用的样子（`none`：不变） -/
def Card.called (c : Card) (n : Option String) : Card :=
  match n, c.kind with
  | some n, .monster spec => { c with kind := .monster { spec with callName := some n } }
  | _, _ => c

/-- 二重怪兽当作通常怪兽的样子（`MonsterSpec.gemini`），别的卡不变 -/
def Card.asNormal (c : Card) : Card :=
  match c.kind with
  | .monster spec => if spec.gemini then { c with kind := .monster { spec with normal := true } } else c
  | _ => c

/-- 按条件选卡（`CardFilter`）时墓地里的卡的样子：二重怪兽在墓地里当作通常怪兽（`Card.asNormal`），卡名当作别的名字的
（`MonsterSpec.graveName`；在墓地里效果也无效的话不当作，`Card.dull`）是那个名字，别的卡不变 -/
def Card.lying (c : Card) : Card :=
  match c.kind with
  | .monster spec => c.asNormal.called (if c.dull.isSome then none else spec.graveName)
  | _ => c

/-- 等级是 `n` 的样子（不是怪兽卡的话不变） -/
def Card.atLevel (c : Card) (n : Nat) : Card :=
  match c.kind with
  | .monster spec => { c with kind := .monster { spec with level := n } }
  | _ => c

/-- 当作调整使用的样子（`Monster.tune`） -/
def Card.asTuner (c : Card) : Card :=
  match c.kind with
  | .monster spec => { c with kind := .monster { spec with tuner := true } }
  | _ => c

/-- 按条件选卡（`CardFilter`）时场上的怪兽的样子：卡上写的样子（`Monster.toCard`），没有再度召唤的二重怪兽表侧表示的话
当作通常怪兽，卡名当作别的名字的表侧表示怪兽是那个名字（`MonsterSpec.fieldName`），等级变过的话是现在的等级（`Monster.level`），
当作调整使用的话是调整（`Monster.tune`） -/
def Monster.seen (m : Monster) : Card :=
  let c := (if m.asleep && m.faceUp then m.toCard.asNormal else m.toCard).called
    (if m.faceUp then m.spec.fieldName else none)
  let c := if m.lvs.isEmpty then c else c.atLevel m.level
  if m.tune then c.asTuner else c

/-- 看卡名的条件（`MonsterFilter.names`）里场上的怪兽的卡名：表侧表示、「只要在场上表侧表示存在当作『……』使用」
（`MonsterSpec.fieldName`）的话是那个，不然和 `Card.call` 一样 -/
def Monster.call (m : Monster) : String :=
  match if m.faceUp then m.spec.fieldName else none with
  | some n => n
  | none => m.spec.callName.getD m.name

/-- 加入手卡（卡组）的卡：不再算正规召唤过（`Card.proper`），也不再是这回合开始时就在墓地里的卡（`Card.old`） -/
def Card.reset (c : Card) : Card := { c with proper := false, old := false, dull := none }

/-- 卡在墓地里的效果：怪兽卡的在 `MonsterSpec.graveFx`（离场的怪兽变成的卡也有，`Monster.toCard`），
魔法陷阱卡的在 `Card.graveFx` -/
def Card.tomb (c : Card) : Option GraveFx :=
  match c.kind with
  | .monster spec => spec.graveFx
  | _ => c.graveFx

/-- 卡的墓地**发动**的效果（`Action.activateGrave`）；在墓地诱发的（`GraveFx.on`）不算 -/
def Card.graveAbility (c : Card) : Option GraveFx := c.tomb.filter (·.on.isNone)

/-- 卡在墓地**诱发**的效果（`GraveFx.on`） -/
def Card.graveTrig (c : Card) : Option Watch := c.tomb.bind (·.on)

/-- 这张魔法·陷阱卡的发动被无效的话，这次发动不算：「这个卡名的卡 1 回合只能发动 1 张」（`Card.once`）。写着「这个卡名的
各效果 1 回合各能使用 1 次」「1 回合只能有 1 次使用其中任意 1 个」的（`GraveFx.apart` 而且 `GraveFx.once`、`GraveFx.share`，
别的效果不在模型里、没有次数限制的 `Card.usedUp`）限制的是效果的使用，被无效了也算用过（ygopro 的 `SetCountLimit` 不带
`EFFECT_COUNT_CODE_OATH`）。英豪使者、妖怪筑巢的祠堂、影灵衣的返魂术 -/
def Card.refunds (c : Card) : Bool :=
  c.once && !(c.usedUp || c.exileFx.isSome || c.graveFx.any fun g => g.apart && g.once || g.share)

/-- 魔法陷阱卡从场上送去墓地时诱发的效果（`Card.leaveFx`）：只收录发动时的效果（`CardKind.effect?` 和「选择 1 个发动」的
`Card.alt`）都是「安全」的（`Effect.safe`）的卡。诱发的效果本身会让局面「变大」的话（水舞台装置的特殊召唤），
发动时用掉 `Player.effectsLeft`（`Pend.units`，`Card.uses`）。
诱发的效果的 4 是这张卡在场上（表侧表示时，`Player.weight`）、在连锁上（`Link.weight`）时留着的：
发动结算时会让局面「变大」的卡（`Effect.growth` 是 82）的话，发动的 -86 放不下这一环的 83、窗口的 2 再加上这 4
（见 `TurnBound.lean`）。怪兽卡没有 -/
def Card.leaveAbility (c : Card) : Option LeaveFx :=
  match c.kind with
  | .monster _ => none
  | .spell _ e _ _ | .trap _ _ e _ _ =>
    match c.leaveFx with
    | some f => if e.safe && c.alt.all Effect.safe then some f else none
    | none => none

/-- 怪兽的诱发效果、起动效果、诱发即时效果、把自己特殊召唤的效果、看别的卡的诱发效果（两个都算）、在手卡诱发的效果、
「这张卡被送去墓地的场合」的效果各发动一次、不从手卡的召唤规则的特殊召唤（`Far.units`）用掉多少 `Player.effectsLeft`，加起来；
可以向全部怪兽各作 1 次攻击的多算 1 次（第 3 次以后的攻击用掉的） -/
def MonsterSpec.units (m : MonsterSpec) : Nat :=
  ((m.trigger.map TrigAbility.units).getD 0) + ((m.ignition.map IgnAbility.units).getD 0) +
    ((m.quick.map QuickAbility.units).getD 0) + ((m.rise.map Rise.units).getD 0) +
    ((m.watch.map Watch.units).getD 0) + (if m.attackAll then 1 else 0) + ((m.burial.map Burial.units).getD 0) +
    ((m.exile.map Burial.units).getD 0) + ((m.far.map Far.units).getD 0) + ((m.also.map Watch.units).getD 0) +
    ((m.palm.map Watch.units).getD 0)

/-- 从 `o`（手卡、卡组、墓地、额外卡组）的召唤规则的特殊召唤：手卡的是 `MonsterSpec.proc`，别的是 `MonsterSpec.far` -/
def MonsterSpec.procAt (m : MonsterSpec) : Birth → Option Proc
  | .hand => m.proc
  | o => (m.far.filter (·.src == o)).map Far.proc

/-- 衍生物的样子：通常怪兽 -/
def TokenSpec.spec (t : TokenSpec) : MonsterSpec :=
  { level := t.level, atk := t.atk, dfn := t.dfn, race := t.race, attr := t.attr, normal := true }

/-- 衍生物当作卡（特殊召唤的记录 `Player.specials`、`State.maySpecial` 用） -/
def TokenSpec.card (t : TokenSpec) : Card := { name := t.name, kind := .monster t.spec, series := t.series }

/-- 特殊召唤的一只衍生物：表侧守备表示，编号 `id`；`foreign` 为真时持有者是控制者的对手（竹头木屑）。
守备表示的衍生物这回合不能攻击，记作攻击次数用完了（见 `Basic.lean` 开头的「简化」） -/
def TokenSpec.monster (t : TokenSpec) (id : Nat) (foreign : Bool) : Monster :=
  { id, name := t.name, spec := t.spec, pos := .defense, attacks := 2, summoned := true, foreign,
    token := true, noTribute := t.noTribute || t.noRelease, noRelease := t.noRelease, sp := some .other,
    series := t.series }

/-- 从卡摆出一只怪兽（摆残局用；不是这回合召唤的）。编号由 `State.setup` 统一分配。
二重怪兽是还没有再度召唤的样子（`Monster.doze`），要摆已经再度召唤的用 `Monster.wake` -/
def Card.toMonster (c : Card) (pos : Position := .attack) (zone : Zone := .main) : Monster :=
  match c.kind with
  | .monster spec => Monster.doze { name := c.name, spec, series := c.series, pos, zone }
  | _ => { name := c.name, spec := { level := 0, atk := 0, dfn := 0, race := .warrior, attr := .earth },
           series := c.series, pos, zone }

/-- 盖放一张卡（摆残局用） -/
def Card.toSet (c : Card) : SetCard := { card := c }

/-- 表侧表示放在场上的一张卡（摆残局用；装备卡要用 `attached` 写上怪兽的编号） -/
def Card.toFaceUp (c : Card) (attached : Option Nat := none) : SetCard := { card := c, faceUp := true, attached }

/-- 发动之后留在场上的卡：永续、装备、场地魔法，永续陷阱 -/
def CardKind.persistent : CardKind → Bool
  | .spell .continuous .. | .spell .equip .. | .spell .field .. | .trap .continuous .. => true
  | _ => false

def CardKind.isField : CardKind → Bool
  | .spell .field .. => true
  | _ => false

def CardKind.isEquip : CardKind → Bool
  | .spell .equip .. => true
  | _ => false

/-- 发动时结算的效果（没有手坑效果的怪兽卡不能发动） -/
def CardKind.effect? : CardKind → Option Effect
  | .monster spec => spec.handTrap.map (·.2)
  | .spell _ e _ _ | .trap _ _ e _ _ => some e

/-- 「从以下效果选择 1 个发动」的卡的第 `k + 2` 个效果（`Card.alt` 的第 `k` 个）；怪兽卡（手坑）没有 -/
def Card.altEffect (c : Card) (k : Nat) : Option Effect :=
  match c.kind with
  | .monster _ => none
  | _ => c.alt[k]?

/-- 发动卡 `c` 的效果 `e` 要用掉多少「会让局面变大的效果」的次数（`Card.fee`）。魔法陷阱卡离开手卡、场上（预算 86），
抵得过效果（加上后半句的，`Follow.tail`）让预算增加的 82；有丢弃手卡的代价的话还抵得过 86。抵不过，或者这张卡成为
超量素材（`Card.hangs`）、有从场上送去墓地时的效果（`Card.leaveFx`）的话，和怪兽的效果一样算（`Effect.units`，
加上后半句的）；直接盖放的卡（`Card.resets`）回到场上，再加 88；手坑也是（「安全」的效果是 0） -/
def Card.feeOf (c : Card) (e : Effect) : Nat :=
  let n := e.growth + Follow.tailOf c.follow + 88 * c.resets.toNat
  match c.kind with
  | .monster _ => if n ≤ 1 then 0 else (n + 85) / 86
  | .spell _ _ co _ | .trap _ _ _ co _ =>
    if (n ≤ 82 || (0 < co.cards && n ≤ 86)) && (n ≤ 1 || !(c.hangs || c.leaveFx.isSome)) then 0 else (n + 85) / 86

/-- 发动卡 `c`（从手卡，或者盖放的）要用掉多少「会让局面变大的效果」的次数（`Player.effectsLeft`；「从以下效果选择
1 个发动」的卡按用得最多的算）：真的对局里用不完，只是让一回合内的动作数有上界（`TurnBound.lean`）。
死者苏生、死者转生、魔法石采掘这些不用（离开手卡的卡、代价抵得过）；暗之量产工厂（2 只怪兽加入手卡）、贪欲之壶用掉的次数
和卡的张数差不多。不用掉的话，两张能互相加入手卡的卡会让一回合永远不结束 -/
def Card.fee (c : Card) : Nat :=
  c.alt.foldl (fun n e => max n (c.feeOf e)) ((c.kind.effect?.map c.feeOf).getD 0)

/-- 这张卡让双方这回合能多发动几次「会让局面变大的效果」（`Player.effectsLeft`）：有墓地的效果的话发动 1 次的
（`GraveFx.units`；发动时这张卡除外，不会回来；回到卡组的 `GraveFx.home` 也算 16 次），发动这张卡（`Card.fee`）、场上的魔法陷阱卡自己的效果
（`FieldFx.units`、`FieldTrig.units`）、从场上送去墓地时的效果（`Card.leaveFx`）的话每个算发动 16 次 -/
def Card.uses (c : Card) : Nat :=
  ((c.graveAbility.map fun g => if g.home then 16 * g.units else g.units).getD 0) +
      16 * ((c.graveTrig.map Watch.units).getD 0) + 16 * c.fee +
      16 * (c.fieldFx.map FieldFx.units).sum + 16 * (c.fieldTrig.map FieldTrig.units).sum +
      16 * ((c.leaveFx.map LeaveFx.units).getD 0) + 16 * ((c.exileFx.map Burial.units).getD 0) + match c.kind with
    | .monster spec => 16 * spec.units
    | _ => 0

/-- 一名玩家的卡的 `Card.uses` 加起来（手卡、卡组、墓地、除外的卡、额外卡组、场上的卡和超量素材） -/
def Player.uses (p : Player) : Nat :=
  let n := fun (l : List Card) => (l.map Card.uses).sum
  n p.hand + n p.deck + n p.grave + n p.banished + n p.extra + n p.extraUp + n (p.monsters.map Monster.toCard) +
    n (p.spellTraps.map SetCard.card) + n (p.monsters.flatMap fun m => m.xyzMats.map Prod.fst)

/-- 以 `t` 为对象发动卡 `c` 时发动的效果和它的对象：`.alt k`、`.altAt k t'` 是第 `k + 2` 个效果（`Card.altEffect`），
没有对象、对象是 `t'`；别的是第 1 个效果（`CardKind.effect?`），对象是 `t`。
ygopro 在发动时选（`Duel.SelectOption`，或者一张卡有几个发动的效果），对方响应时知道选的是哪个 -/
def Card.pick (c : Card) : Option Target → Option (Effect × Option Target)
  | some (.alt k) => (c.altEffect k).map fun e => (e, none)
  | some (.altAt k t) => (c.altEffect k).map fun e => (e, some t)
  | t => c.kind.effect?.map fun e => (e, t)

/-- 留在场上时的持续效果 -/
def CardKind.auras : CardKind → List Aura
  | .spell _ _ _ a => a
  | .trap _ _ _ _ a => a
  | .monster _ => []

def CardKind.isTrap : CardKind → Bool
  | .trap .. => true
  | _ => false

def Card.isMonster (c : Card) : Bool :=
  match c.kind with
  | .monster _ => true
  | _ => false

/-- 数墓地的卡（`State.perCount`）时墓地里的卡 `c` 的样子：`Card.lying`，卡名当作别的名字的话
（`MonsterSpec.graveName`）换成那个名字（守护神之矛数和装备怪兽同名的卡） -/
def Card.buried (c : Card) : Card :=
  match c.kind with
  | .monster m => { c.lying with name := if c.dull.isSome then c.name else m.graveName.getD c.name }
  | _ => c

@[simp] theorem Card.reset_kind (c : Card) : c.reset.kind = c.kind := rfl

@[simp] theorem Card.isMonster_reset (c : Card) : c.reset.isMonster = c.isMonster := rfl

/-- 额外卡组的怪兽卡（融合、同调、超量、连接怪兽）：回到手卡时回到额外卡组 -/
def Card.isExtra (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.extra.isSome
  | _ => false

/-- 灵摆怪兽卡 -/
def Card.isPendulum (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.scale.isSome
  | _ => false

/-- 灵摆刻度（不是灵摆怪兽卡的话是 0） -/
def Card.scale (c : Card) : Nat :=
  match c.kind with
  | .monster spec => spec.scale.getD 0
  | _ => 0

/-- 仪式怪兽卡（`MonsterSpec.ritual`） -/
def Card.isRitual (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.ritual
  | _ => false

/-- 可以用效果特殊召唤的怪兽卡：不是「不能特殊召唤」的；仪式怪兽、额外卡组的怪兽（融合、同调、超量、连接怪兽）
和「这张卡不能通常召唤」的怪兽（`MonsterSpec.nomi`）只有正规召唤过的（`Card.proper`）才行（ygopro 的 `EFFECT_REVIVE_LIMIT`：召唤被无效的同调怪兽不能用死者苏生特殊召唤）；
离场的场合除外的卡（`Card.outcast`）不行：马上就除外了 -/
def Card.canSpecial (c : Card) : Bool :=
  match c.kind with
  | .monster spec => !spec.noSpecial && (!(spec.ritual || spec.extra.isSome || spec.nomi) || c.proper) && !c.outcast
  | _ => false

/-- 可以用效果从墓地特殊召唤的怪兽卡：能用效果特殊召唤（`Card.canSpecial`），没有「这张卡不能从墓地特殊召唤」
（`MonsterSpec.noRevive`，冥界的魔王 哈·迪斯） -/
def Card.canRevive (c : Card) : Bool :=
  c.canSpecial && match c.kind with
    | .monster spec => !spec.noRevive
    | _ => true

/-- 能从卡组特殊召唤：不是「这张卡不能从卡组特殊召唤」（`MonsterSpec.noSpDeck`，深夜急行骑士） -/
def Card.fromDeckOk (c : Card) : Bool :=
  match c.kind with
  | .monster spec => !spec.noSpDeck
  | _ => true

/-- 用卡名是 `calls` 的卡（算是用它，`SummonFrom.calls`）能特殊召唤这张「必须用「……」特殊召唤」的怪兽卡吗（`MonsterSpec.only`） -/
def Card.heeds (c : Card) (calls : Option String) : Bool :=
  calls.isSome && !c.outcast && match c.kind with
    | .monster spec => spec.only == calls
    | _ => false

/-- `Effect.summonCard` 能特殊召唤这张怪兽卡吗：能用效果特殊召唤（`Card.canSpecial`），或者
「无视召唤条件」（`rit`，`SummonFrom.ritual`）时是没有「必须仪式召唤」（`MonsterSpec.noSpecial`）的仪式怪兽，
或者是必须用这张卡特殊召唤的怪兽（`Card.heeds`） -/
def Card.canCall (c : Card) (rit : Bool) (calls : Option String := none) : Bool :=
  c.canSpecial || (rit && match c.kind with
    | .monster spec => spec.ritual && !spec.noSpecial
    | _ => false) || c.heeds calls

/-- 用算是卡名 `calls` 的卡融合召唤（`Melt.calls`）能融合召唤这只怪兽吗：没有「必须用「……」特殊召唤」，或者就是它 -/
def Card.meltBy (c : Card) (calls : Option String) : Bool :=
  match c.kind with
  | .monster spec => spec.only.all (calls == some ·)
  | _ => true

/-- 可以通常召唤、盖放的怪兽（ygopro 的 `IsSummonableCard`）：不是额外卡组的怪兽、仪式怪兽、「这张卡不能通常召唤」的怪兽 -/
def MonsterSpec.summonable (m : MonsterSpec) : Bool := m.extra.isNone && !m.ritual && !m.nomi

/-- 超量怪兽的阶级；别的怪兽没有阶级（0） -/
def MonsterSpec.rank (m : MonsterSpec) : Nat :=
  match m.extra with
  | some (.xyz r ..) => r
  | _ => 0

/-- 用额外卡组的这种怪兽的召唤方法（融合怪兽是融合召唤） -/
def ExtraKind.spHow : ExtraKind → SpHow
  | .fusion .. => .fusion
  | .synchro .. => .synchro
  | .xyz .. => .xyz
  | .link .. => .link

/-- 怪兽卡的种类（`CardFilter.how`）：额外卡组的怪兽是它的召唤方法（`ExtraKind.spHow`），仪式怪兽是 `.ritual`，
别的怪兽没有 -/
def MonsterSpec.madeBy (m : MonsterSpec) : Option SpHow :=
  match m.extra with
  | some k => some k.spHow
  | none => if m.ritual then some .ritual else none

/-- 这种怪兽吗（`MonsterFilter.type`）：融合、同调、超量、连接怪兽看额外卡组的种类，仪式怪兽看 `MonsterSpec.ritual`，
通常怪兽看 `MonsterSpec.normal`，调整看 `MonsterSpec.tuner`，二重怪兽看 `MonsterSpec.gemini`，效果怪兽是没有效果的怪兽
（`MonsterSpec.normal`、`MonsterSpec.plain`）以外的 -/
def MonsterSpec.isType (m : MonsterSpec) : MonType → Bool
  | .fusion =>
    match m.extra with
    | some (.fusion _) => true
    | _ => false
  | .ritual => m.ritual
  | .synchro =>
    match m.extra with
    | some (.synchro ..) => true
    | _ => false
  | .xyz =>
    match m.extra with
    | some (.xyz ..) => true
    | _ => false
  | .link =>
    match m.extra with
    | some (.link ..) => true
    | _ => false
  | .normal => m.normal
  | .tuner => m.tuner
  | .gemini => m.gemini
  | .effect => !(m.normal || m.plain)

/-- 连接怪兽 -/
def MonsterSpec.isLink (m : MonsterSpec) : Bool :=
  match m.extra with
  | some (.link ..) => true
  | _ => false

/-- 连接怪兽的连接标记（其他怪兽是 0） -/
def MonsterSpec.linkRating (m : MonsterSpec) : Nat :=
  match m.extra with
  | some (.link as ..) => as.length
  | _ => 0

/-- 连接怪兽的连接标记的方向（其他怪兽没有） -/
def MonsterSpec.arrows (m : MonsterSpec) : List Arrow :=
  match m.extra with
  | some (.link as ..) => as
  | _ => []

/-- 连接怪兽卡 -/
def Card.isLink (c : Card) : Bool :=
  match c.kind with
  | .monster spec => spec.isLink
  | _ => false

/-- 额外怪兽区 -/
def Zone.isEmz : Zone → Bool
  | .emz _ => true
  | _ => false

/-- 从墓地特殊召唤卡 `c` 时可以选的位置：连接怪兽选主要怪兽区的一格，其他怪兽不选格子 -/
def Card.graveZones (c : Card) : List Zone :=
  if c.isLink then (List.range maxMonsters).map Zone.col else [.main]

/-- 得到怪兽 `m` 的控制权时可以放的位置：连接怪兽选主要怪兽区的一格，其他怪兽不选格子 -/
def Monster.takeZones (m : Monster) : List Zone :=
  if m.spec.isLink then (List.range maxMonsters).map Zone.col else [.main]

/-- 控制权转移到对方之后的怪兽 `m`（放在 `z`）：持有者不变，所以「持有者是控制者的对手」反过来，超量素材也一样 -/
def Monster.taken (m : Monster) (z : Zone) : Monster :=
  { m with foreign := !m.foreign, zone := z, xyzMats := m.xyzMats.map fun x => (x.1, !x.2) }

/-- 控制权现在不能变更（`MonsterSpec.steady`；ygopro 的 `card::is_capable_change_control`） -/
def Monster.steady (m : Monster) : Bool := m.spec.steady && m.faceUp

/-- 只要编号 `n` 的卡表侧表示在场上，控制权就是 `to` 的（`Monster.grips`）；`old` 是现在的控制者 -/
def Monster.hook (to : Side) (n : Nat) (old : Side) (m : Monster) : Monster :=
  { m with grips := (to, some n) :: if m.grips.isEmpty then [(old, none)] else m.grips }

/-- 控制权该是 `side` 的（`Monster.grips` 的第一条） -/
def Monster.heldBy (side : Side) (m : Monster) : Bool := m.grips.head?.any (·.1 == side)

/-- 没有靠卡的了：谁控制就是谁的 -/
def Monster.tidy (m : Monster) : Monster := if m.grips.all (·.2.isNone) then { m with grips := [] } else m

/-- 控制权因为 `h`（发动效果的怪兽是 `n`）从 `old` 变成 `to` 之后的怪兽。不是靠卡的话，以前靠卡的都不算了
（后来的效果优先，而且一直有效） -/
def Take.mark (h : Take) (to old : Side) (n : Option Nat) (m : Monster) : Monster :=
  match h.how, n with
  | .hold, some n => m.hook to n old
  | .direct, _ => { m with grips := [], direct := true }
  | .bound, _ => { m with grips := [], limit := .noAttack, noTribute := true, noRelease := true }
  | _, _ => { m with grips := [] }

/-- 交换控制权之后的怪兽：以前靠卡的控制权都不算了（和 `Take.mark` 一样）；`stuck` 的话这回合不能改变表示形式 -/
def Monster.swapped (stuck : Bool) (m : Monster) : Monster :=
  { m with grips := [], posChanged := m.posChanged || stuck }

/-- `side` 一方控制的这只怪兽的持有者 -/
def Monster.owner (m : Monster) (side : Side) : Side := if m.foreign then side.other else side

/-- 所有者的刻印（`Effect.returnAll`）之后，`side` 一方控制的怪兽的控制权的记录：不靠卡的都不算了，原本是持有者的；
灵使、强夺这些还在场上的卡的照样算（`State.regrip` 会再拿过来） -/
def Monster.homeward (side : Side) (m : Monster) : Monster :=
  { m with grips := m.grips.map fun g => if g.2.isNone then (m.owner side, none) else g }

/-- 融合怪兽的素材有几个（其他卡是 0） -/
def Card.fusionSlots (c : Card) : Nat :=
  match c.kind with
  | .monster spec =>
    match spec.extra with
    | some (.fusion mats) => mats.length
    | _ => 0
  | _ => 0

/-- 从列表 `l` 里按原来的顺序选 `k` 个元素的所有选法 -/
def combos : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (combos k xs).map (x :: ·) ++ combos (k + 1) xs

/-- 编号都小于 `n`、从小到大的所有编号列表（包括空的） -/
def subsets (n : Nat) : List (List Nat) := (List.range (n + 1)).flatMap fun k => combos k (List.range n)

/-- 这一方场上编号为 `id` 的怪兽 -/
def Player.monster? (p : Player) (id : Nat) : Option Monster := p.monsters.find? (·.id == id)

def Player.lost (p : Player) : Bool := p.lp == 0

/-- 有一方的基本分已经是 0，决斗结束 -/
def State.gameOver (s : State) : Bool := s.me.lost || s.opp.lost

/-- 回合玩家赢了：对手的基本分是 0，自己的不是 -/
def State.wins (s : State) : Bool := s.opp.lost && !s.me.lost

def State.isMain (s : State) : Bool := s.phase == .main1 || s.phase == .main2

/-- 开放状态：没有响应窗口，回合玩家可以自由行动 -/
def State.isOpen (s : State) : Bool := s.window.isNone

/-- 结算到这一环停下来时，由哪一方选：双方各选 1 只怪兽交换控制权的第二步（`Effect.cede`）、对方选自己的卡送去墓地、
丢弃（`Effect.foeDump`、`Effect.foeDiscard`）、对方选自己留下的怪兽（`Effect.foeKeep`）是对方；双方各自从手卡选卡（`Effect.deal`）是先选的一方（`Deal.lead`），
第二步（`Effect.dealt`）是另一方；别的是这一环的控制者 -/
def Link.chooser (l : Link) : Side :=
  match l.effect with
  | .cede .. | .foeDump .. | .foeDiscard | .foeKeep .. => l.who.other
  | .deal d => d.lead l.who
  | .dealt d _ => (d.lead l.who).other
  | _ => l.who

/-- 现在行动的一方：连锁结算到要选卡的一环时，是选的一方（`Link.chooser`）；有诱发了的效果时，
是排在最前面的那个效果的控制者；否则是有优先权的一方 -/
def State.actor (s : State) : Side :=
  match s.resolving with
  | some _ =>
    match s.chain with
    | l :: _ => l.chooser
    | [] => .mine
  | none =>
    match s.pending with
    | p :: _ => p.who
    | [] => s.priority

/-- 给场上的卡分配编号（摆残局用）：双方的怪兽和魔法与陷阱区的卡按顺序编号 0, 1, 2, ...
已经装备着怪兽的卡写 `attached := some id`，`id` 是那只怪兽在这里给的编号（各只怪兽的编号要不同）。
双方墓地里的卡都是这回合开始时就在墓地里的（`Card.old`）；双方还能发动「会让局面变大的效果」的次数（`Player.effectsLeft`）
是双方的卡加起来算的（`Player.uses`：对方的卡也可能被自己控制，离场时回到持有者的墓地，这样数就不用分谁持有），
再加上重新选择攻击对象（`State.replay`）的 16 次。 -/
def State.setup (me opp : Player) (firstTurn : Bool := false) : State :=
  let n1 := me.monsters.length
  let n2 := n1 + me.spellTraps.length
  let n3 := n2 + opp.monsters.length
  let n4 := n3 + opp.spellTraps.length
  let numberM := fun (base : Nat) (l : List Monster) =>
    (l.zipIdx base).map fun (m, i) => { m with id := i }
  -- 连着怪兽的卡（装备卡……）：按原来的编号找到那只怪兽，换成它的新编号
  let newId : Nat → Option Nat := fun id =>
    match me.monsters.findIdx? (·.id == id) with
    | some j => some j
    | none => (opp.monsters.findIdx? (·.id == id)).map (n2 + ·)
  let numberS := fun (base : Nat) (l : List SetCard) =>
    (l.zipIdx base).map fun (c, i) => { c with id := i, attached := c.attached.bind newId }
  let g := me.uses + opp.uses + 16
  let old := fun (l : List Card) => l.map fun c => { c with old := true }
  { me := { me with monsters := numberM 0 me.monsters, spellTraps := numberS n1 me.spellTraps, grave := old me.grave,
                    effectsLeft := g }
    opp := { opp with monsters := numberM n2 opp.monsters, spellTraps := numberS n3 opp.spellTraps,
                      grave := old opp.grave, effectsLeft := g }
    firstTurn, nextId := n4 }

end YuGiOh

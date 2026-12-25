import YuGiOh.TurnBound

/-!
# 游戏王：规则定理

`Rules.lean` 把规则写成了一个可执行的函数 `State.step`。这个文件证明这个函数确实满足游戏王规则书里的
那些「一句话规则」。这些定理不是对某几个局面测试出来的，而是对**所有**局面、**所有**动作序列成立。
动作序列里双方的动作交替出现（谁有优先权谁行动），所以这些定理对**对方的任何应对**（连锁、陷阱、手坑）都成立。

* **通常召唤每回合最多一次**（`State.run_normalSummons_le_one`）：任何合法的动作序列里，
  通常召唤和盖放加起来最多一次；这回合已经通常召唤过的话，一次也没有（`State.run_no_normalSummon`）。
* **解放的数量**（`State.summon_tributes`）：通常召唤或盖放一只 `L` 星怪兽，解放的怪兽不超过 `tributesFor L` 只，
  算作的数量合计不少于它（「可以作为 2 只的数量解放」的怪兽算作 2 只；没有这样的怪兽、不是不用解放的召唤时正好是
  `tributesFor L` 只：`State.summon_tributes_exact`），或者不解放、「可以不用解放作召唤」的条件成立，或者用「可以把 1 只……怪兽
  解放作上级召唤」的方法只解放了 1 只；解放的怪兽进了墓地（装备在它们身上的卡也从魔法与陷阱区进了墓地，
  所以「墓地 + 魔法与陷阱区」的卡数正好多了解放的数目；解放的衍生物消失，不算）；之后自己场上的怪兽数是
  原来的数目减去解放的数目再加 1。
* **先攻的第一个回合不能战斗**（`State.firstTurn_no_attack`）：任何合法的动作序列里都没有攻击。
* **「不能宣言攻击」**（`State.cannotAttack_no_attack`，威吓咆哮）：生效之后这回合再也没有攻击宣言。
* **怪兽区放得下**（`State.run_fits`）：一开始双方的主要怪兽区都不超过 5 只、额外怪兽区都最多用 1 个的话，
  怎么打（包括用死者苏生苏生对方墓地的怪兽、同调·超量·连接召唤到额外怪兽区）都不会超过。
* **额外卡组的召唤**：同调、超量、连接召唤只能在自己的主要阶段、开放状态下进行，召唤之后打开响应窗口
  （`State.extraSummon_ok`、`State.extraSummon_open`）；素材满足召唤条件（`State.synchro_materials`、
  `State.xyz_materials`、`State.link_materials`、`State.fusionOk_spec`），超量素材放在超量怪兽下面
  （`State.xyz_overlay`），超量怪兽离场时送去墓地（`State.toGrave_xyzMats`）；连接怪兽不能改变表示形式、
  不能变成里侧表示（`State.changePosition_not_link`、`State.toFaceDown_not_link`；衍生物也不能变成里侧表示）。
  **放在哪一格**（`State.extraSummon_zone`）：融合、同调、超量怪兽放在主要怪兽区或者额外怪兽区，
  连接怪兽放在额外怪兽区或者连接标记指着的、没有别的连接怪兽的主要怪兽区（作为素材离场的连接怪兽的连接标记不算）；
  放在额外怪兽区时自己没有在用额外怪兽区、对方也没有在用那一个。从墓地特殊召唤的怪兽不能放在额外怪兽区，
  连接怪兽也不用放在连接标记指着的格子（`State.reborn_zone`）。
* **连锁的咒文速度**（`State.run_chain_speeds`）：后加入连锁的每一环速度都不低于它下面的那一环，
  并且至少是 2：通常魔法只能是连锁 1，反击陷阱上面只能连锁反击陷阱；诱发效果（速度 1）只能接在诱发效果上面。
* **对方总是有合法的动作**（`State.opp_has_move`）：轮到对方行动时一定是在响应窗口里，总可以放弃
  （有必发的诱发即时效果能发动的话，发动它），或者不发动选发效果、发动必发效果，连锁停下来等着对方选卡时总能选一张，所以「对方怎么应对都输」不是空洞的。
* **诱发效果**：有诱发了的效果要处理时，唯一合法的动作是发动其中的某一个，或者不发动排在最前面的那个
  （`State.step_pending`）；发动的只能是和排在最前面的那个**同一类**的效果，发动或者不发动之后它离开队列，
  其余的顺序不变（`State.step_pending_pop`）；同一类的任何一个效果都可以先发动，组成连锁的顺序由控制者决定
  （`State.trigger_any_order`）；必发效果能发动的话不能不发动（`State.mandatory_trigger`）；
  同时诱发的效果按「回合玩家的必发 → 对方的必发 → 回合玩家的选发 → 对方的选发」分类排队（`segoc_sorted`）；
  「这回合不能发动同名卡」限制的卡不能发动（`State.locked_no_activate`、`State.activateFrom_locked`）；
  「这个卡名的卡 1 回合只能发动 1 张」的魔法陷阱卡（篝火）发动时就记下卡名（`State.activateFrom_once`），
  发动被无效的话这次不算，那一环离开连锁时去掉记下的卡名（`State.resolveBody_negated_once`），
  别的卡发动时不记（`State.activateFrom_not_once`）；「发动的回合，自己不能特殊召唤（不能进行战斗阶段、不能通常召唤·盖放）」
  的卡（`Card.oath`）：这回合已经做过那件事的话不能发动（`State.oathOk_iff`、`State.activateFrom_oath`），
  发动时记下誓约（`State.activateFrom_swear`），之后不能同调·超量·连接召唤（`State.extraSummon_maySpecial`）、
  效果不能特殊召唤（`State.choiceRef_noSpecial`、`State.reborn_oath`、`State.pickMonster_oath`、`State.pickGrave_oath`）、
  不能进入战斗阶段（`State.toBattle_noBattle`）、不能通常召唤和盖放（`State.normalSummon_noNormal`），
  发动被无效的话去掉记下的誓约（`State.resolveBody_negated_oath`）；誓约带例外（`Oath.spExcept`）的话，例外的怪兽
  照样能特殊召唤（`Oath.forbids_except`），这回合特殊召唤过的怪兽全是例外的话照样能发动（`State.oathOk_except`）；
  例外按召唤方法算（`Oath.spHows`，「不能作超量召唤以外的特殊召唤」）的话，用例外的方法照样能特殊召唤
  （`Oath.forbids_how`），这回合的特殊召唤都用了例外的方法的话照样能发动（`State.oathOk_hows`）；「不能从额外卡组
  特殊召唤」（`Oath.spExtra`）不管效果从卡组、手卡、墓地的特殊召唤（`Oath.forbids_effect`、`State.oathOk_extra`、
  `ExtraKind.spHow_fromExtra`）；「这张卡的效果以外」（`Oath.spSelf`）：结算时暂时去掉这次发动记下的誓约
  （`State.lift_oaths`、`State.unlift_oaths`），只有它禁止的话这一环照样能特殊召唤（`State.lift_maySpecial`），
  另一次发动记下的同样的誓约照样禁止（`State.lift_other_copy`）；
  怪兽的起动效果的誓约（`IgnAbility.oath`）在效果发动时记下（`State.ignite_swear`），这回合做过那件事的话
  不能发动（`State.ignite_oath`），发动被无效的话也去掉（`State.resolveBody_negated_oath_effect`）；
  「自己场上没有怪兽的场合才能发动」的卡场上有怪兽时不能发动（`State.cond_no_activate`、`State.activateFrom_cond`），
  「对方场上有怪兽的场合」的卡对方场上没有怪兽时不能发动（`State.cond_no_activate_opp`），
  「自己场上有「黑魔术师」存在的场合」的卡（千把刀）自己场上没有表侧表示的那种怪兽时不能发动（`State.cond_no_activate_ctl`），
  「自己手卡 0 张的时候」的卡（魔力爆发）自己有手卡时不能发动（`State.cond_no_activate_hand`）；
  「1 回合只能使用 1 次」的效果发动过一次就记下来
  （`State.once_used`），这回合不能再发动（`State.once_per_turn`），即使是必发效果也可以不发动（`State.once_skip`）。
* **结算时选卡**：连锁结算到检索、从卡组（手卡）特殊召唤的一环时，有可以选的卡的话，结算停下来，
  轮到那一环的控制者（`State.resolveFrom_stops`），这时只能选卡（`State.step_resolving`）；
  选的必须是**现在**卡组（手卡）里满足条件的卡（`State.choose_forced`），有可以选的卡时不能不选（`State.choose_none`）。
  所以同一个连锁上先结算的效果拿走的卡不能再选，也不能靠「选一张会被拿走的卡」躲开强制检索。
  条件是怪兽的（增援、古之规则……）只有怪兽卡满足（`CardFilter.matches_monster`），「通常怪兽」只有通常怪兽满足
  （`CardFilter.matches_normal`），「某个系列的卡」只有这个系列的卡满足，怪兽卡、魔法陷阱卡都一样
  （`CardFilter.matches_series`、`CardFilter.matches_not_series`），「场地魔法」「装备魔法」只有这种魔法卡满足
  （`CardFilter.matches_spell`），「通常陷阱」这样的条件只有这种陷阱卡满足（`CardFilter.matches_trap_type`），
  陷阱卡、魔法陷阱卡的条件选不到怪兽（`CardFilter.matches_trap`、`CardFilter.matches_not_monster`），
  「「卡通」卡」这样哪种卡都可以的条件也选得到这个系列的魔法陷阱卡（`CardFilter.matches_any_spellTrap`），
  「除了……以外」的卡名一定选不了（`CardFilter.matches_except`）；魔法卡不能被效果特殊召唤（`State.pickMonster_spell`）。
  「从手卡」特殊召唤的效果选不到卡组的卡，「从卡组」的选不到手卡（`State.choiceRef_wrong_zone`）；
  「从手卡或卡组」（网络小龙、三轮车人、紧急瞬间移动）能选的正好是两边能选的合起来（`State.choiceRef_handOrDeck`），
  哪一边有可以选的卡就必须选（`State.canChoose_handOrDeck`）；选了手卡的那张离开手卡、卡组不变，
  选了卡组的那张离开卡组、手卡不变（`State.resolve_summonCard`）。
  写着「墓地」的（迅捷河狸「从卡组或墓地」、黑魔术的帷幕「从手卡或墓地」）才能选自己墓地的怪兽（`State.choiceRef_gy`），
  没写的选不到；「从卡组或墓地」选不到手卡，「从手卡或墓地」选不到卡组（`State.choiceRef_grave_zone`）；
  选到的墓地的卡满足条件、能特殊召唤、不是连接怪兽（`State.pickGrave_spec`、`State.pickGrave_link`），
  结算时离开墓地，卡组、手卡不变（`State.resolve_summonGrave`）。会从墓地特殊召唤的诱发效果、起动效果每发动一次
  用掉 1 次 `Player.effectsLeft`（`State.trigger_spends`、`State.ignite_spends`；诱发即时效果：`State.quickEffect_spends`）。
  检索的效果也是写着「墓地」的（龙破坏之证「从卡组或墓地加入手卡」）才能选自己墓地的卡
  （`State.choiceRef_search_no_gy`），卡组的卡照常选（`State.choiceRef_search_deck`）；墓地里能选的正好是满足条件的卡
  （`State.choiceRef_search_gy`、`State.choiceRef_search_gy_ok`；龙破坏之证这样条件是怪兽的选不到魔法陷阱卡），
  结算时离开墓地加入手卡，卡组不变（`State.resolve_searchGrave`）。
* **以墓地的卡为对象加入手卡**（魔法石采掘、魔法再生、死者转生、战士生还、古代的整备场）：对象只能是自己墓地里
  满足条件的卡（`State.refFor_recover`，对方墓地的卡选不到：`State.refFor_recover_opp`），结算时它还在墓地里的话
  离开墓地加入手卡（`State.resolve_recover`），已经不在了的话什么都不做（`State.resolve_recover_gone`）。
  连锁上以墓地的卡为对象的环记的是位置：先结算的环让墓地前面的卡离开了的话，对象往前挪一格（`graveIdx_before`），
  后面的卡离开不影响（`graveIdx_after`、`graveIdx_other`），对象自己离开了的话失去对象（`graveIdx_self`）。
  「丢弃……，然后以……为对象」先支付代价再选对象，作为代价丢弃的卡已经接在墓地后面，可以选
  （`State.targetState_recover`），不过支付代价之前墓地里就要有可以选的卡（`State.recover_needs_target`）；
  能把魔法陷阱卡加入手卡的卡一定有丢弃手卡的代价（`Card.effect?_recover_cost`、
  `Effect.growth_recover`）。代价是丢弃 `n` 张手卡的卡发动时正好选 `n` 张（`State.activateFrom_discard`），
  都满足条件（`State.activateFrom_discard_filter`，魔法再生「2 张魔法卡」），手卡不够就不能发动
  （`State.no_discard_no_activate`），丢弃的卡送去墓地（`State.activateSet_discard`）。
  代价是解放怪兽的卡（高等抽卡、超进化药、火灵术-「红」）发动时选的正好是自己场上满足条件的 `n` 只
  （`State.activateFrom_tribute`），它们在发动时就离开了怪兽区（`State.activateFrom_tribute_monsters`），
  对象和效果的条件按解放之后的局面判断（`State.targetState_tribute`：解放空出来的格子可以特殊召唤怪兽），
  火灵术-「红」的伤害是解放的怪兽原本的攻击力（`Cost.effectOf_atkDamage`）。
  手坑（丢弃手卡里的怪兽发动的效果）只能是不会让局面「变大」的效果（`Card.effect?_safe`）。
* **错过时点**：错过时点的只有「……时，可以……」的选发效果（`State.mem_missTiming`），必发效果不会错过时点
  （`State.mandatory_no_miss`）；解放召唤时解放的怪兽送去墓地之后才召唤，它们的「……时，可以……」错过时点，
  之后还能错过时点的只有召唤的怪兽自己的「召唤成功时，可以……」（`State.normalSummon_misses`）。
* **起动效果**：只能在自己的主要阶段、开放状态下发动表侧表示的怪兽的起动效果，代价必须合法；
  发动之后它是连锁 1、咒文速度 1，对方先得到优先权，作为代价解放的怪兽的「……时，可以……」错过时点
  （`State.step_ignite`）；「1 回合 1 次」的发动之后记下来（`State.ignite_marks`），这回合不能再发动
  （`State.ignite_once`）；「这个卡名的效果 1 回合只能使用 1 次」的发动之后按卡名记下来（`State.ignite_nameOnce`，
  别的效果不记：`State.ignite_not_nameOnce`），这回合同名的哪一只都不能再发动（`State.ignite_nameOnce_used`）；
  「发动的回合不能攻击」的攻击过就不能发动（`State.ignite_attacked`），发动之后也不能再攻击（`State.ignite_marks`）。
* **诱发即时效果**：有优先权的一方（哪一方的回合都可以，开放状态下只有回合玩家）发动自己场上表侧表示的怪兽的
  诱发即时效果，必须满足时点，不能连锁到反击陷阱上，加入连锁之后另一方得到优先权（`State.step_quick`）；
  「1 回合 1 次」的这回合不能再发动（`State.quickEffect_once`，发动之后记下来：`State.quickEffect_marks`），
  「这个卡名的效果 1 回合只能使用 1 次」的按发动的一方和卡名记下来（`State.quickEffect_nameOnce`），
  这回合这一方的同名卡都不能再发动（`State.quickEffect_nameOnce_used`），
  「对方回合才能发动」的回合玩家不能发动（`State.quickEffect_oppTurn`），「这张卡被攻击时」只有这只怪兽被攻击时
  才能发动（`State.quickEffect_attacked`）；代价是解放这张卡的，发动之后它离开了怪兽区（`State.quickEffect_marks`）。
* **取除超量素材作为代价**（手甲射手、龙卷龙、风纪宫司 祝词「把这张卡 1 个超量素材取除才能发动」）：
  超量素材不够的话不能发动（`State.ignite_detach_short`、`State.quickEffect_detach_short`）；发动的话正好取除那么多个，
  取除哪几个由发动的一方选（`State.step_ignite_detach`、`State.quickEffect_detach`）。取除之后超量怪兽还在原来的位置，
  少了取除的素材，取除的素材送去**持有者**的墓地（`State.detachMats_spec`）；这不是「从场上送去墓地」，
  什么都不诱发：起动效果的连锁 1 上没有别的效果（`State.step_ignite_detach`）。
  雷魔神-桑迦的效果让攻击的怪兽这次伤害计算时攻击力变成 0（`State.resolve_zeroAttacker`、`State.battleAtk_zero`），
  之后再结算的攻击力修正照样加减（`State.battleAtk_some`），于是它攻击攻击表示的怪兽时通常被反杀
  （`State.fight_attack_lose`）。
* **怪兽效果的发动无效**（死灵骑士、无偿交换）：「怪兽的效果发动时」就是连锁上最后一环是怪兽的效果
  （`State.triggerOk_monsterEffect`）。在场上发动的怪兽效果的一环记住那只怪兽（`State.quickEffect_mon`、
  `State.ignite_mon`、`Monster.fires_field_mon`；在墓地里发动的不记：`Monster.fires_grave_mon`）；
  发动无效时那一环不再处理，那只怪兽还表侧表示在场上的话被破坏（`State.resolveBody_negate`），
  已经变成里侧表示的是另一张卡了，不会被破坏（`State.destroyFaceUp_faceDown`）。
  死灵骑士的效果是必发的：有优先权的一方能发动它的话，只能发动它（`State.must_quick`）。
  魔宫的贿赂、无偿交换让对方抽 1 张，对方卡组没有卡的话不能发动（`State.refFor_bribe_empty`）。
  别的「……发动时」（`Trigger.chaining`）：没有连锁时不满足（`State.triggerOk_chaining_nil`），连锁上最后一环是
  卡的发动时看那张卡满足不满足条件（`State.triggerOk_chaining_card`；铠甲破坏不响应装备魔法以外的魔法卡
  `State.triggerOk_chaining_spell`），是怪兽的效果时看响应不响应怪兽的效果（`State.triggerOk_chaining_monster`）；
  威风堂堂、猛力反击只在战斗阶段（`State.triggerOk_chaining_battle`），陷阱干扰阵伤害计算时不能发动
  （`State.triggerOk_chaining_calc`）。
  「不能特殊召唤」的怪兽不能被效果从墓地、卡组、手卡特殊召唤（`State.refFor_reborn_noSpecial`、
  `State.pickMonster_noSpecial`）。苏生纹章、银龙的轰咆这类卡只能以自己墓地里满足条件的怪兽为对象
  （`State.refFor_reborn_filter`、`State.refFor_reborn_own`）。
  战士抹杀、神之息吹这类「破坏全部满足条件的怪兽」的卡，范围里没有满足条件的怪兽的话不能发动
  （`State.refFor_destroyMonsters_none`）；雷破、龙卷、地帝 格兰玛格这类以场上的卡为对象破坏的效果，
  只能以条件里那一方、那种表示形式、那种卡为对象（`State.refFor_destroyCard_side`、`State.refFor_destroyCard_face`、
  `State.refFor_destroyCard_kind`），结算时对象的表示形式变了的话不破坏（`State.resolve_destroyCard_monsters`、
  `State.resolve_destroyCard_flipped`）。
* **以有表示形式、种类的条件的怪兽为对象破坏**（盾碎、白衣忍者的「守备表示的怪兽」，电子化体操员的「攻击表示的怪兽」：
  `MonsterFilter.defense`；融合体驱除装置、仪式降临封印之书、银河风暴的「融合怪兽」「仪式怪兽」「没有超量素材的超量怪兽」：
  `MonsterFilter.type`、`MonsterFilter.noMats`）：别的怪兽不能作为对象（`MonsterFilter.matches_defense`、
  `MonsterFilter.matches_type`、`MonsterFilter.matches_noMats`）；结算时对象还是那种表示形式、还是表侧表示的话才破坏
  （`MonsterFilter.stillOk`、`State.resolve_destroyMonster_monsters`、`State.resolve_destroyMonster_kept`），
  没有这些条件的卡（雷击、地割）结算时不再看对象（`MonsterFilter.stillOk_plain`）。
* **除外**：以场上的卡为对象除外（黑核）和破坏一样选对象，只是离场的卡不进墓地，「送去墓地时」的效果不诱发
  （`State.resolve_destroyCard_banish_pending`；连着它的装备卡被破坏送去墓地，诱发的只有魔法·陷阱卡离场时的效果）。以墓地的卡为对象除外（D.D.乌鸦、卡片除外士）只能选对方墓地里的卡
  （`State.refFor_banishGrave`、`State.refFor_banishGrave_own`），没有的话不能发动（`State.refFor_banishGrave_none`）；
  结算时那张卡还在的话离开墓地除外（`State.resolve_banishGrave`），已经不在了的话什么都不做
  （`State.resolve_banishGrave_gone`）。对着以墓地的怪兽为对象的特殊召唤（死者苏生、活死人的呼声）连锁 D.D.乌鸦
  除外那只怪兽，特殊召唤就什么都不做（`State.reborn_after_banishGrave`）；这时活死人的呼声不连着怪兽留在场上
  （`State.attachTo_reborn_trap`）。活死人的呼声特殊召唤的怪兽被除外（黑核）的话，活死人的呼声也留在场上
  （`State.removeMonsters_banish_staysOn`），被破坏的话才一起送去墓地；怪兽被解放、作为素材离场时也一样
  （`State.normalSummon_staysOn`、`State.payCost_staysOn`、`State.releaseToGrave_staysOn`）。六芒星之咒缚
  （「选择的怪兽破坏时，这张卡破坏」，`Card.staysOnLeave`）也是这样；暗之咒缚（「那只怪兽离场时」）照样送去墓地，
  正统的血统、天使升降术（`Bond.strict`）也是（`State.bounceMonster_strict`）。
* **以墓地的复数的卡为对象除外**（魂之解放「双方的墓地合计最多 5 张」、掘墓的食尸鬼「对方墓地最多 2 只怪兽」、夜尽巫师、
  正义盟军 周期解读虫、魔弹-舞动之针：`Effect.banishGraves`）：至少 1 张、最多写着的张数，都要满足条件，同一张卡不能选两次
  （`State.refFor_banishGraves_spec`）；「对方墓地」的话自己墓地的卡不能选（`State.refFor_banishGraves_own`），没有能选的卡
  的话不能发动（`State.refFor_banishGraves_none`）。结算时还在墓地里的对象一起除外，已经不在了的不管
  （`State.resolve_banishGraves`、`State.resolve_banishGraves_count`、`State.resolve_banishGraves_gone`；发动之后没有卡离开
  墓地的话就是全部对象：`State.stillIn_fresh`）。对着死者苏生连锁它除外那只怪兽的话，特殊召唤什么都不做
  （`State.reborn_after_banishGraves`）。
* **以除外的怪兽为对象特殊召唤**（奇迹之光临、化石岩之解放、暗次元之解放、异次元复活：`Effect.reborn` 的 `pile` 是
  `Pile.banished`）：
  只能以除外状态里满足条件的怪兽为对象（`State.refFor_reborn_ban_filter`、`State.refFor_reborn_ban_own`），
  不能以墓地的怪兽为对象，死者苏生这类以墓地为对象的卡也不能以除外的怪兽为对象（`State.refFor_reborn_ban_grave`）。
  结算时对象还在除外状态的话离开除外状态，表侧攻击表示特殊召唤（`State.resolve_reborn_ban`）；连锁上的位置和墓地
  一样换算（`State.banOut`），对象已经不在了的话什么都不做（`State.resolve_reborn_ban_gone`）。
* **以墓地或除外状态的怪兽为对象特殊召唤**（紧急物体显形、超越天翔：`Pile.both`）：墓地的怪兽和死者苏生一样，
  除外的怪兽和奇迹之光临一样（`State.refFor_reborn_both`）；结算和对象在哪里有关，和 `pile` 无关
  （`State.resolve_reborn_pile`）。
* **以除外的怪兽为对象加入手卡**（牙龙转生、救援光、混沌之种：`Effect.recover` 的 `pile`）：只能以自己除外状态里
  满足条件的卡为对象（`State.refFor_recover_ban`），墓地的卡不能选，以墓地为对象的卡也不能选除外的卡
  （`State.refFor_recover_ban_grave`）；结算时对象还在除外状态的话加入手卡（`State.resolve_recover_ban`）。
* **回到手卡**：以场上的卡为对象回到手卡（强制脱出装置）和破坏一样选对象（`State.refFor_bounce_kind`、
  `State.refFor_bounce_side`、`State.refFor_bounce_monster`）。结算时对象还在、还是条件里的表示形式的话回到手卡
  （`State.resolve_bounce_monster`），否则什么都不做（`State.resolve_bounce_gone`）。只拿走这一只
  （`State.bounceMonster_monsters`），回到持有者的手卡（`State.bounceMonster_hand`），额外卡组的怪兽回到额外卡组
  （`State.bounceMonster_extra`）；不是送去墓地，「送去墓地时」的效果不诱发（`State.bounceMonster_pending`；
  诱发的只有连着它的装备卡离场时的效果）。
  连着它的装备卡送去墓地（`State.bounceMonster_detach`），活死人的呼声、六芒星之咒缚不连着怪兽留在场上
  （`State.bounceMonster_staysOn`）；活死人的呼声自己回到手卡的话，它的怪兽被破坏（`State.bounceSpellTrap_binds`），
  被王宫的通告无效了的话不破坏，苏生之魂这样 `Bond.always` 的卡照样破坏（`State.bounceSpellTrap_always`）；
  过早的埋葬这样只在被破坏时才让怪兽离场的卡（`Bond.destroyed`）回到手卡、被除外（宇宙旋风）的话怪兽不动
  （`State.bounceSpellTrap_destroyed`、`State.removeSpellTraps_banish_destroyed`）。魔法与陷阱区的卡被破坏、除外
  时连着的怪兽离场（`State.removeSpellTraps_takes`；再融合、契约履行 `Bond.banish` 的卡让怪兽除外）。
  魔法与陷阱区的卡回到手卡（`State.bounceSpellTrap_hand`）。回到手卡会让局面「变大」：结算最多让预算增加
  `Effect.growth`（`State.bounce_core`：怪兽 82，表侧表示的魔法陷阱卡 86，盖放的卡 0）。
* **得到控制权**（心变、洗脑、恶魔驯服者、No.11 巨眼）：只能以对方场上满足条件、自己的怪兽区放得下的怪兽为对象
  （`State.refFor_control`、`State.refFor_control_own`；紫炎的间者反过来，把自己的怪兽交给对方，`State.refFor_give`）。
  结算时它从对方的怪兽区移到自己的怪兽区（`State.resolve_control`、`State.handOver_room`），
  不是召唤，编号、表示形式、攻击次数都不变，持有者不变（`Monster.taken_keeps`）；对象已经不在对方场上、不再满足条件的话
  什么都不做（`State.resolve_control_gone`、`State.resolve_control_unmatched`），放不下的话那只怪兽破坏
  （`State.handOver_full`）。装备在它身上的卡还连着它（`State.takeMonster_spellTraps`、`State.ZonesOk.takeMonster`）。
  潜力不分是哪一方的，所以这是「安全」的效果（`Effect.control_safe`、`State.takeMonster_core`）。
  * 控制权不能变更的怪兽（植物狮子、奇袭的又佐）不能成为对象，结算时也不动
    （`State.refFor_control_steady`、`State.handOver_steady`）；里侧表示、效果被无效的话能变更
    （`Monster.steady_iff`、`Monster.negate_steady`）。
  * 灵使、强夺「只要这张卡在场上」的控制权（`Monster.grips`）：灵使还表侧表示在场上的话不变（`State.loosen_held`），
    离场、变成里侧表示的话回到原来的控制者（`State.loosen_lost`）；结算时灵使已经不在了的话得不到
    （`State.resolve_control_unheld`）。每个动作之后检查（`State.adjust`、`State.regrip`），不改变阶段、连锁、窗口
    （`State.adjust_keeps`、`State.adjust_chain`、`State.adjust_window`），还有连锁的话不会诱发效果
    （`State.adjust_pending`），不让预算增加（`State.adjust_budget`）。
  * 精神操作得到的怪兽不能宣言攻击、不能解放（`Take.mark_bound`、`State.noRelease_cost`、`State.noRelease_self`、
    `State.noRelease_ritual`），外界异物得到的可以直接攻击（`Take.mark_direct`、`State.canDirect_direct`）。
  * 凭依的血魂得到全部 3 星以下的怪兽，要全部放得下（`State.refFor_controlAll`）；异次元的案内人把自己交给对方，
    已经不在场上的话什么都不做（`State.resolve_giveSelf_gone`）；强夺只能装备给放得下的怪兽（`State.refFor_grab`）。
* **交换控制权**（强制切断、TG1-EM1、超量逆转、念力跳跃者、薰风的疾风 莉兹、王座侵略者）：对象是双方场上满足条件、控制权能变更的
  怪兽各 1 只，两只各自离开之后双方的怪兽区都放得下（`State.swapRef_spec`）。结算时两只同时换过去，别的怪兽都不动
  （`State.swapMonsters_room`）；有一边放不下的话整个不处理（`State.swapMonsters_full`），有一只的控制权不能变更、不受影响的话
  也是（`State.swapMonsters_unable`）；有一只不在场上了、两只已经是同一方的（`State.swapPair_gone`），或者念力跳跃者的对象变成了
  里侧表示（`State.swapPair_faceDown`）的话什么都不做。不是召唤，编号、表示形式、攻击次数都不变（`Monster.swapped_keeps`）。
  * 对调英雄：双方怪兽的数量相同、全部能变更控制权才能发动（`State.refFor_swapAll`），整个互换（`State.swapAll_ids`），
    结算时条件不成立了的话一只都不换（`State.swapAll_none`）。
  * 所有者的刻印：场上有控制者不是持有者的怪兽才能发动（`State.refFor_returnAll`）；不靠卡的控制权的记录都变成持有者的，
    灵使、强夺的还算（`Monster.homeward_grips`）。
  * 这些都是「安全」的效果（`Effect.swap_safe`、`State.swapMonsters_core`、`State.swapAll_core`、`State.returnAll_core`）。
* **结算时由对方选、双方都选**（强制转移、虏获装置、替身石人、暗黑界的取引、手札断杀、武器库盗贼、黑蝎盗掘团、电气金鱼、礼物卡）：都不取
  对象。要对方选的话，连锁停在这一环时行动的是对方（`Link.chooser_foe`、`State.actor_choosing`）；双方都要选的分两步，第一步选完场面
  什么都没有变，换另一方选（`State.goOn_trade`、`State.goOn_deal`），先选的是发动的一方，手札断杀是回合玩家（`Link.chooser_deal`）。
  强制转移选的 2 只都要能变更控制权、离开之后放得下 1 只（`State.tradable_iff`、`State.choiceRef_trade`、`State.choiceRef_cede`），
  双方都有这样的怪兽才能发动（`State.refFor_trade`）；替身石人自己不在场上、被战斗破坏了的话对方不选（`State.canChoose_cede_gone`）。
  暗黑界的取引抽不到卡的一方不丢弃（`Player.dealOk_short`），对方的卡是被对方的效果丢弃的（`State.resolve_dealt_pending`）；
  手札断杀不是丢弃（`State.resolve_dealt_send`）。连锁上那只怪兽的效果已经无效的话不停下来选卡（`State.needsChoice_monNegated`）。
* **把场上的卡送去墓地**（马骨的对价、继承之力、非常食、魔法花盆、即神佛、暗黑终结龙、No.50 黑玉米号、地磅计量、深渊激流、陷阱吞噬者……）：
  不是破坏，也不是解放，「从场上送去墓地时」的效果诱发，「被破坏送去墓地时」「被解放时」的不诱发（`TrigWhen.sent_firesOn`）。
  * 作为代价：衍生物、灵摆怪兽不可以，「不能解放」的怪兽可以（`Monster.payable_send`、`Monster.payable_noRelease`）；选的是自己场上满足条件的
    怪兽（`Cost.ok_tribute_send`）、魔法·陷阱卡（`Cost.ok_sendST`，发动的卡已经离开）；非常食回复的基本分看送去墓地的张数，继承之力看送去
    墓地的怪兽原本的攻击力（`Cost.effectOf_send`）；陷阱吞噬者送去墓地的是对方场上的（`State.procCostOk_send`、`State.payProc_send`）；
    六武众之理发动时墓地里就要有可以选的怪兽，不能只靠送去墓地的那只（`State.reborn_needs_target`）。
  * 作为效果：双方场上少了的只有那只怪兽（`State.sendOff_monsters`），「不会被效果破坏」的怪兽、深渊激流也一样（`State.sendOff_spares`、
    `Sweep.send_not_destroy`），只有不受影响的怪兽留在场上（`State.sendOff_immune`）。暗黑终结龙的数值不够下降了、不在场上了的话那只怪兽
    也留在场上（`State.resolve_sendMonster_toll`）；No.50 黑玉米号只能选攻击力不超过它的（`IgnEffect.eval_sendBelow`）。
  * 地磅计量：对方场上的怪兽多 2 只以上才能发动（`State.refFor_foeKeep`），留下哪只由对方选（`Link.chooser_foeKeep`），剩下的都送去墓地
    （`State.resolve_foeKeep`）。
* **攻击停止**（`State.stopAttack`）：伤害步骤之前，连锁的每一环结算完的时候，攻击的怪兽不在自己场上了（控制权变了也是）、或者不能
  进行攻击了（变成守备表示、里侧表示，被六芒星之咒缚束缚）的话，这次攻击停止（`State.stopAttack_marks`、
  `State.attackable_position`），能进行攻击的话不停止（`State.stopAttack_able`），进入伤害步骤之后不看（`State.stopAttack_later`）。
  停止了的攻击不再继续，怪兽恢复了也一样（`State.attackValid_stopped`）；次元幽闭、炸裂装甲对停止了的、无效了的攻击什么都不做
  （`State.resolve_removeAttacker_stopped`），魔法筒、攻击无力化在攻击的怪兽现在不能进行攻击的时候什么都不做
  （`State.resolve_negateAttack_gone`）。
* **支付基本分、手卡回到卡组最下面的起动效果**（力量注射师、莉兹）：`State.ignTributesOk_payLP`、`Cost.pay_bottom`；
  「可以直接攻击」（机动城的齿轮巨人）：`State.resolve_direct`；「自己场上没有同调怪兽」（同调控制）：`Control.holds_no`。
* **衍生物**（替罪羊、迷途的羔羊、动态密码、竹头木屑）：特殊召唤到的那一方的主要怪兽区放得下、这回合能特殊召唤才能发动
  （`State.refFor_tokens`）；结算时还满足的话，衍生物放在那一方的怪兽区最后（`State.resolve_tokens`、
  `State.addTokens_monsters`），否则一只都不特殊召唤（`State.resolve_tokens_none`）。衍生物是表侧守备表示的通常怪兽
  （`TokenSpec.monster_facts`），离场时消失，不进墓地、不进除外、不回到手卡（`State.toGrave_tokens`、`State.toHand_tokens`），
  不能作为超量素材（`State.xyz_not_token`），不能变成里侧表示（`State.toFaceDown_not_link`）；
  「不能为上级召唤而解放」的不能作为通常召唤的解放（`State.summon_noTribute`）。替罪羊的誓约「不能把怪兽召唤·反转召唤」：
  不能通常召唤（盖放可以）、反转召唤（`State.noSummon_no_summon`、`State.noSummon_no_flip`），
  这回合已经通常召唤（表侧表示）或反转召唤过的话不能发动（`State.normalSummon_summonedUp`、`State.oathOk_iff`）。
  会让局面「变大」：结算最多让预算增加 82（`Effect.tokens_growth`、`State.tokens_core`）。
* **召唤规则的特殊召唤**（电子龙、诡术师、触腕鲨）：只能在自己的主要阶段、开放状态下，条件成立、代价付得起、
  主要怪兽区放得下、这回合能这样特殊召唤（誓约）才行（`State.procSummon_cond`、`State.procSummon_open`）；
  这张卡表侧表示放在自己场上最后，记作召唤规则的特殊召唤，通常召唤的次数不变（`State.procSummon_monster`）。
  「1 回合只能有 1 次」的记下卡名，这回合不能再这样特殊召唤同名卡（`State.procSummon_once`、`State.procSummon_once_used`）。
  电子龙的「只有对方场上有怪兽」数的怪兽包括里侧表示的（`State.procCond_noMonsters`），
  「自己场上有……怪兽」只数表侧表示的（`State.procCond_control`）。
  从墓地除外作为代价的（因菲尔诺、恶魔铲土虫、混沌巫师）：选的墓地的卡和条件一一对上，张数等于条件的个数
  （`State.procCostOk_banish`、`CardFilter.cover_length`、`CardFilter.cover_all`），召唤之后它们从墓地除外
  （`State.procSummon_banish`）。「这张卡不能通常召唤」的怪兽不能通常召唤、盖放（`State.normalSummon_nomi`），
  没有正规召唤过的不能用效果特殊召唤（`Card.canSpecial_nomi`），不能作为洗脑的对象（`MonsterSpec.summonable_nomi`）；
  召唤规则的特殊召唤不看这些（`State.procSummon_cond` 里没有 `Card.canSpecial`）。
* **把自己特殊召唤的效果**（`Rise`，`Action.rise`；银河战士、僵尸带菌者、亚马逊灵术师）：从手卡或者墓地发动，要在自己的
  主要阶段、开放状态下，条件成立，对象合法，代价付得起，放得下（`State.rise_card`、`State.riseOk_spec`）；这张卡自己不能
  当代价，支付之后还在原来的地方（`Player.risePaid_mem`），「1 回合只能使用 1 次」的用过就不行（`State.riseOk_used`），
  这回合不能特殊召唤也不行（`State.riseOk_noSpecial`）。结算时还在原来的地方才特殊召唤（`State.canRise_hand`、
  `State.riseUp_gone`、`State.riseUp_monsters`），主要怪兽区满了就不行（`State.canRise_full`）；先处理别的效果的，没有处理成
  就不特殊召唤（`State.riseBody_cannot`、`State.riseBody_first`），誓约照样适用（`State.riseBody_oath`），效果被无效的话什么也
  不做（`State.riseBody_negated`）；发动被无效时手卡的这张卡送去墓地，墓地的留在墓地（`State.riseOff_hand`、
  `State.riseOff_grave`）。「从场上离开的场合除外」的怪兽（`Monster.outcast`）不算送去墓地（`Monster.goesToGrave_outcast`），
  离场的卡在这次行动结束时除外（`Player.outcast_clean`、`State.step_outcast`），变成里侧表示之后不再这样
  （`Monster.turnSet_outcast`）。
* **二重怪兽**（`MonsterSpec.gemini`）：刚出现在场上时是没有效果的通常怪兽（`Monster.doze_gemini`、
  `State.normalSummon_gemini`、`State.ignite_dozing`），里侧表示的不算通常怪兽（`Monster.isType_normal_asleep`），
  墓地里的也当作通常怪兽（`Card.lying_gemini`）。再度召唤要在自己的主要阶段、开放状态下，这回合还没有通常召唤过，
  怪兽表侧表示、还没有再度召唤（`State.again_spec`、`State.again_used`、`State.again_faceDown`、`State.again_awake`），
  用掉这回合的通常召唤，手卡、墓地不变（`State.again_me`），得到写着的效果，表示形式不变（`Monster.again_facts`），
  这回合不能手动改变表示形式（`State.again_no_change`）；对方能无效通常召唤的话先打开召唤之际的窗口
  （`State.again_window`）。变成里侧表示、效果被无效就回不来了：要再召唤一次（`Monster.turnSet_gemini`），
  或者不能再度召唤（`Monster.negate_gemini`）。力量解放让发动时在场的二重怪兽一起变成再度召唤的状态
  （`State.refFor_rouse`）。从自己墓地除外怪兽作为代价的起动效果（未来侍、宝石骑士·堇青）正好除外 `n` 只满足条件的，
  墓地不够不能发动（`State.step_ignite_banish`）。
* **召唤无效**（神之宣告、升天之角笛、反冲、混沌落穴）：召唤之后，对方盖放着能无效这种召唤的卡时先打开召唤之际的窗口
  （表侧表示的卡不算：`State.negatable_faceUp`），只有对方能行动、放弃一次就关上，这回合召唤过、特殊召唤过的记录
  先回到召唤之前（`State.beginSummon_window`、`State.beginSummon_me`）；窗口里只能发动召唤之际的卡
  （`State.triggerOk_free_summoning`），而且连锁上没有别的卡（`State.triggerOk_summoning`），效果不取对象
  （`State.refFor_negateSummon`）。召唤被无效的怪兽离开场上（`State.negateSummon_gone`），送去墓地或者除外的
  不算正规召唤过（`State.negateSummon_grave`、`State.negateSummon_banished`），反冲让它回到手卡
  （`State.negateSummon_hand`），通常召唤照样用掉（`State.negateSummon_normalSummoned`），「从场上送去墓地时」的效果
  不诱发，只有被破坏的怪兽的不看位置的「被破坏送去墓地时」诱发（`State.negateSummon_pending`）。召唤之际的窗口结束时：一只都没有留下的话，「1 回合 1 次」的召唤规则的特殊召唤的
  记录撤回（`State.finishSummon_refund`），自己的局面不变、只处理解放的怪兽诱发的效果（`State.finishSummon_negated`）；
  留下的话记作召唤过，召唤成功时诱发的效果排上去，打开召唤成功的窗口（`State.finishSummon_normal`）。
  额外卡组的怪兽和仪式怪兽一样，没有正规召唤过的话不能用效果特殊召唤（`Card.canSpecial_extra`）。
  「必须融合召唤」的怪兽正规召唤过也不行（`Card.canSpecial_noSpecial`、`State.refFor_reborn_mustSummon`）。
* **改变表示形式**（伊塔库亚的暴风、重力解除、地震、进入禁止！No Entry！！、卡片反转者、沙漠之光、『攻击』封禁、
  太阳之书；`PosMap`）：全部改变的效果要范围内有会改变表示形式的怪兽才能发动（`State.refFor_positions`），
  以 1 只为对象的效果的对象在范围内、会改变表示形式（`State.refFor_repos`）。连接怪兽不能改变表示形式
  （`State.reposAt_link`）；改变表示形式只会变成表侧表示（`PosMap.apply_ne`），只改变那只怪兽的表示形式，攻击次数、
  手动改变过表示形式的记录都不变，里侧表示的翻开时反转效果诱发（`State.reposAt_monster`、`State.flipTo_monster`）。
  预算不会增加（`State.reposAt_core`、`State.reposAll_core`）。
* **抽卡和丢弃**（天使的施舍、成金哥布林、强欲的赠物、手札抹杀、变形壶）：发动时卡组要够（`State.refFor_drawDiscard`、
  `State.refFor_draws`、`State.refFor_handReset`；手札抹杀这张卡不算在手卡里：`Effect.costFirst_handReset`；
  变形壶总能发动：`State.refFor_handReset_some`）。天使的施舍抽 3 张、丢弃 2 张，丢弃的卡在结算时从抽卡之后的
  手卡里选（`Player.drawDiscard_spec`），卡组不够 3 张的话只抽不丢弃（`State.resolve_drawDiscard_short`）；
  成金哥布林的对手只在自己抽到卡时回复基本分（`State.resolve_draws`）；手札抹杀、变形壶让双方的手卡全部送去墓地，
  再抽那么多张（`State.resolve_handReset`）。这些效果都不会让预算增加（`Effect.draw_family_safe`）。
* **战斗伤害**（攻击力、守备力是伤害计算时的数值 `State.atkOf`、`State.defOf`，包括装备卡、场地魔法的修正，
  按张数上升的攻击力、怪兽的持续效果和只在伤害步骤内的变化（见下一条）；
  攻击的怪兽的攻击力是 `State.battleAtk`，通常就是 `State.atkOf`：`State.battleAtk_eq`）：
  攻击表示之间，攻击力高的一方破坏对方并造成差值的伤害（`State.fight_attack`），低的话自己的怪兽被破坏、
  自己受到差值的伤害（`State.fight_attack_lose`）；
  攻击守备表示的怪兽，没有贯穿（自己的能力或者装备卡给的）就不给对方造成战斗伤害（`State.fight_defense_no_damage`），
  有贯穿时造成攻击力超过守备力的数值（`State.fight_piercing`），攻击力低于守备力时自己受到差值的伤害
  （`State.fight_rebound`；这两条说的是攻击力不看对方场上的怪兽的怪兽：里侧的怪兽先翻开，破坏之剑士会把它算进去）；
  对方场上有怪兽时，只有能直接攻击的怪兽（「……的场合，这张卡可以直接攻击」的条件满足的也算）才能直接攻击
  （`State.direct_attack_cond`）。
* **攻击力·守备力的变化**（`State.atkOf`、`State.defOf`）：原本的数值，加上直到回合结束的上升（突进、盾矛），
  按张数上升的数值（`State.atkOf_atkPer`：破坏之剑士数对方场上表侧表示的和墓地里的卡 `State.perCount_opp`；
  完美机械王、机械王-原型不数自己 `State.perCount_other`；朱罗纪原角龙也数里侧表示的 `State.perCount_faceDown`；
  深海之怒、机械王-原型的守备力也上升 `State.defPerBonus_eq`；姆卡姆卡数自己的手卡 `State.perCount_hand`；
  新空间侠·火焰甲虫数对方的魔法与陷阱区的卡，盖放的和连锁上的也数 `State.perCount_oppSpellTraps`；
  龙脉栖息者数自己的魔法与陷阱区的表侧表示的卡 `State.perCount_mySpellTraps`），魔法陷阱卡和怪兽的持续效果的上升，
  再减去下降的数值（弱体化之假面、超级流星；秒杀之暗杀者按手卡的张数下降 `State.atkOf_atkPer_down`、
  `State.defPerLoss_eq`；最低为 0，全部加起来之后才取 0）。「只在伤害步骤内」的变化（`State.battleMod`）只算进行中的
  战斗里的两只怪兽：宣言攻击时、没有战斗时、不在这次战斗里的怪兽都没有（`State.battleMod_declared`、
  `State.battleMod_noBattle`、`State.battleMod_bystander`）；冲刺战士攻击时上升（`State.battleMod_attacks`），
  电子化明星只在直接攻击时（`State.battleMod_direct`），蒸汽机人被攻击时下降（`State.battleMod_attacked`），
  月之女战士、正义盟军 风哮怪看战斗的对方怪兽是不是表侧表示的那些属性（`State.battleMod_attr`、
  `State.battleMod_attr_attacked`）。场地魔法、永续魔法的「只在伤害计算时」的变化（`State.clashMods`）只在伤害计算
  （`AttackStep.damageCalc`）攻击怪兽的战斗里：没有战斗、还没到伤害计算、直接攻击、不在这次战斗里的怪兽都没有
  （`State.clashMods_noBattle`、`State.clashMods_notCalc`、`State.clashMods_direct`、`State.clashMods_bystander`）；
  摩天楼要攻击力比对方低（`Clash.mods_not_weaker`，比的是不算这种变化的攻击力 `State.atkNoClash`），
  紫炎的霞城只降攻击的怪兽（`Clash.mods_role`），异界空间-A地带要另一只是自己的「外星」怪兽（`Clash.mods_foe`）。
  怪兽的持续效果（总剑司令 加特姆士、超级流星）只在这只怪兽
  表侧表示时适用（`Monster.boostMods_faceDown`）；改变、翻开一只没有这种效果的怪兽不改变它们
  （`State.boost_updateMonster_nil`、`State.boost_flipTo`）。弱体化之假面只能在战斗中以攻击的怪兽为对象
  （`State.refFor_pump_noBattle`）；结算时对象已经变成里侧表示的话不变化（`State.resolve_pump_faceDown`）。
* **不会被战斗破坏**（`State.battleGuard`）：怪兽自己的效果或者场上的怪兽的持续效果让它这次不会被战斗破坏的话，
  战斗破坏什么也不改变（`State.battleDestroy_guarded`）；亚马逊女王、武神器-足保护着的怪兽总是不会被破坏
  （`State.battleGuard_shielded`）；翻弄敌人的精灵剑士只在对方怪兽的攻击力够高时（`State.battleGuard_weak_foe`），
  隆隆隆石人、再生僵尸只在对的表示形式时（`State.battleGuard_wrong_pos`）不会被破坏；
  旋翼机人、盾翼怪鸟这样「每回合 n 次」的用掉 1 次，怪兽留在场上（`State.battleDestroy_count`），用完了就照样被破坏
  （`State.battleGuard_used_up`）。重型战士、亚马逊格斗战士进行的战斗中它的控制者不受战斗伤害
  （`State.fight_noBattleDamage_opp`、`State.fight_noBattleDamage_me`）。
* **战斗破坏对方怪兽时**（死魔袋獾、长毛兽化石）：真的被战斗破坏的怪兽不在场上了（`State.battleDestroy_kills`）；
  破坏了对方怪兽、自己还在场上的怪兽的效果诱发，和被破坏的怪兽诱发的效果一起处理（`State.fight_destroys`）；
  已经不在场上的怪兽不诱发（`State.destroying_gone`），两只怪兽互相破坏的话都不诱发（`State.fight_mutual`）；
  「送去墓地时」的效果在被破坏的是衍生物、灵摆怪兽时不诱发（`Monster.fires_destroysByBattle_noGrave`、
  `Monster.goesToGrave_token`、`Monster.goesToGrave_pendulum`）。
  「给与（回复）被破坏的怪兽的攻击力（守备力、等级 × n）」的效果在诱发时按被破坏的怪兽算好（`State.fight_destroys_foe`、
  `TrigEffect.withFoe_damage`、`TrigEffect.withFoe_gain`；别的效果不变：`TrigEffect.withFoe_other`、`Pend.withFoe_eq`），
  用的是卡上写的数值（`FoeStat.of_temp`），一半的话小数舍去（`FoeStat.of_half`），超量、连接怪兽按等级算是 0
  （`FoeStat.of_level_zero`）。
* **给与对方战斗伤害时**（假面魔道士、天空骑士 珀耳修斯、电气眼镜王蛇、古代鲨 超巨齿鲨、恶魔烹调师、炎狱恶魔）：
  对方受到的战斗伤害真的让基本分减少了的话，给与伤害的怪兽的效果诱发（`State.hurtBy_opp_fires`；
  直接攻击：`State.damageCalc_direct_fires`），伤害变成 0 的话不诱发（`State.hurtBy_noDamage`、`State.hurtBy_zero`）；
  没有这种效果的怪兽给与伤害不改变待处理的效果（`State.hurtBy_pending_none`）；已经不在场上的不诱发
  （`State.dealing_gone`）；诱发过就记下来（`State.dealing_fires`），这回合不再诱发（`State.dealing_once`、
  `State.dealing_twice`）；「直接攻击给与伤害时」的效果在攻击怪兽时不诱发（`Monster.fires_battleDamage_direct`）。
  按自己墓地的张数给与伤害（炎狱恶魔、魔力爆发）数的是自己墓地里满足条件的卡（`State.tally_myGrave`）。
* **特殊召唤成功时**（圣鸟 仙鹤、绿色零件、星因士 天津四、守墓的咒术师）：什么时候诱发（`TrigWhen.spSummoned_firesOn`；
  只写「通常召唤成功时」的特殊召唤时不诱发：`Monster.fires_summoned_special`），诱发的效果由控制者在场上发动
  （`Monster.fires_specialSummon`）；效果的特殊召唤结算时
  （`State.resolve_summonCard_pending`、`State.resolve_reborn_pending`）、规则上的特殊召唤召唤成功时
  （`State.finishSummon_special_pending`；不能被无效的话马上：`State.extraSummon_post`、`State.procSummon_post`）
  加入待处理的队列。
* **栗子球、和睦的使者**：栗子球只能在自己要受到这次战斗的伤害时发动（`State.refFor_noBattleDamage`）；
  这次战斗不受伤害，或者对方这回合不受战斗伤害的话，伤害计算不改变对方的基本分
  （`State.damageCalc_no_damage`）；对方的怪兽这回合不会被战斗破坏的话，伤害计算之后一只也不少
  （`State.damageCalc_protected`）。
* **灵摆召唤**（`State.pendulum_spec`）：只能在自己的主要阶段、开放状态下进行，每回合一次（`State.pendulum_once`）；
  灵摆区要正好有两张卡（`Player.pendRange_isSome`、`State.pendulum_noScales`）；从手卡召唤的是主卡组的怪兽，
  等级在两个刻度之间（不含两端，`Card.pendOk_iff`），这回合可以用灵摆召唤特殊召唤；从额外卡组召唤的只能是
  表侧表示的灵摆怪兽，放在额外怪兽区或者连接标记指着的一格（`State.pendulum_extra`）。召唤的怪兽都记下召唤方法
  `.pendulum`（`State.pendulum_specials`）。**灵摆怪兽离场**时不进墓地，表侧表示加入额外卡组
  （`Player.put_pendulum`、`State.toGrave_extraUp`；墓地里新的灵摆怪兽只会是超量素材：`State.toGrave_grave_pendulum`）。
  **金满之壶**：发动要卡组 2 张以上、墓地和额外卡组里表侧表示的灵摆怪兽合计 3 只以上（`State.refFor_refill`），
  结算时 3 只回到卡组再抽 2 张（`Player.refill_spec`），每回合只结算一次（`State.resolve_refill_once`）；
  它的「灵摆召唤以外不能特殊召唤」不禁止灵摆召唤，禁止别的特殊召唤（`Oath.forbids_exceptPendulum`）。
* **仪式召唤**（混沌的仪式、与奈落的契约）：仪式怪兽不能通常召唤、盖放（`State.normalSummon_ritual`）；
  结算时选手卡里满足条件的仪式怪兽和解放的手卡·场上的怪兽（`State.choiceRef_ritual`），解放的怪兽不包括它自己、
  至少 1 只、都有等级，等级合计在仪式怪兽的等级以上而且没有多余的怪兽（`ritualSum_greater`；与奈落的契约这样的是
  正好等于，`ritualSum_exact`），这回合能仪式召唤这张卡（`State.ritualOk_spec`）。结算后仪式怪兽和解放的怪兽离开手卡、
  怪兽区，仪式怪兽放在自己场上最后，记作仪式召唤（`State.resolve_ritual`）。没有正规召唤过的仪式怪兽（在手卡、卡组里，
  或者没有在场上出现过就进了墓地）不能用效果特殊召唤（`Card.canSpecial_ritual`、`State.pickMonster_ritual`、
  `State.pickGrave_ritual`）；在场上出现过、之后送去墓地或除外的可以（`Monster.toCard_canSpecial`），
  回到手卡就又不行了（`Card.reset_proper`）。
* **效果无效**（废品同调士、黑色炸弹球、缔结契约的龙之战士、禁忌的圣杯）：效果无效的怪兽没有贯穿、直接攻击、攻击两次、
  攻击力上升的效果、持续效果、不会被战斗破坏；起动效果、诱发即时效果、诱发效果留着，照样能发动（`Monster.negate_spec`）；
  等级、攻击力、守备力、种族、属性这些不变（`Monster.negate_stats`）；离场之后是原本的卡（`Monster.negate_toCard`）。
  「特殊召唤成功时」这些效果照样诱发（`Monster.negate_fires`、`State.resolve_reborn_negate`、
  `State.resolve_summonCard_negate_pending`），在场上诱发的记着那只怪兽（`Monster.fires_mon`）。
  禁忌的圣杯的对象还表侧表示在场上的话效果无效（`State.resolve_pump_negate`）。效果无效的怪兽发动起动效果时
  连锁上记下来（`State.ignite_negated`），这一环什么都不做，离场了也一样（`State.resolveBody_linkNegated`）；
  发动之后效果才被无效的话，结算时它还在场上就什么都不做（`State.resolveBody_monNegated`）。效果无效的怪兽潜力不变多（`Monster.negate_pot_le`），
  一回合还是会结束。
* **「被丢弃时」的效果**（魔轰神兽 凯希、暗黑界的刺客 卡其、暗黑界的策士 格林、电蛇）：什么时候诱发
  （`Card.discardFires_spec`；作为代价丢弃的只诱发「被丢弃时」都诱发的，被自己的效果丢弃的不诱发「被对方的效果丢弃时」的：
  `Card.discardFires_when`），由持有者在墓地里发动（`discardFires_mem`）。天使的施舍
  （`State.resolve_drawDiscard_pending`）、手札抹杀和变形壶（`State.resolve_handReset_pending`，对方的卡是被对方的效果丢弃的）
  结算时加入待处理的队列；作为发动的代价丢弃的（`State.pushLink_after`、起动效果：`State.ignite_after`、
  `State.step_ignite_discard`）和解放的怪兽诱发的效果一起放在连锁的这一环上；「从手卡送去墓地」的代价什么都不诱发
  （`State.pushLink_after_send`）。
* **诱发效果的全部破坏**（狂怒大地、电磁蚊、死之四星瓢虫）：`TrigEffect.destroyMonsters` 结算之后范围内一方场上没有满足条件的
  怪兽（`State.resolve_trig_destroyMonsters`），别的怪兽留在原来的位置（`State.resolve_trig_destroyMonsters_keep`），
  不会让局面「变大」（`TrigEffect.destroyMonsters_safe`）；「里侧表示的怪兽和某种属性以外的怪兽」
  （`MonsterFilter.matches_notAttrs`、`MonsterFilter.matches_faceDown_notAttrs`）、「N 星怪兽」（`MonsterFilter.matches_level`）。
* **诱发效果的发动条件**（国王骑士、机甲士兵、自然南瓜、锁链共鸣者）：诱发的效果带着怪兽的发动条件（`Monster.fires_cond`），
  在发动的时候检查：条件不成立的话以任何对象发动都不合法（`State.trigRef_cond`、`State.canTrigger_cond`、`State.trigger_cond`），
  必发效果也可以不发动（`State.cond_skip`）；没有条件的效果照旧（`State.trigRef_free`）。「自己场上没有别的怪兽」
  （`State.trigCond_alone`）、「对方场上有怪兽」（`State.trigCond_oppHas`）、「自己场上有……存在」（`State.trigCond_control`）、
  「场上有同调怪兽存在」（`State.trigCond_synchro`）。
* **战斗的三个时点**：伤害步骤开始时（一刀两断侍、忍者头领 佐助、正义盟军 核灭虫）、伤害计算后（异次元的战士、
  圣导骑士 伊什扎克）、伤害步骤结束时（龙骨鬼、三千根针）。这些效果（`TrigWhen.clash`）只在那个时点诱发
  （`TrigWhen.firesOn_clash`），攻击的怪兽和被攻击的怪兽都可以；没有这样的效果的怪兽不诱发
  （`Monster.fires_clash_none`、`State.clashFires_none`），还没有翻开的怪兽也不诱发（`State.clashFires_faceDown`）。
  战斗的怪兽是哪两只：`State.fighter_mine`、`State.fighter_opp`、`State.foe_mine`、`State.foe_opp`。
  * **伤害步骤开始时**：攻击宣言的窗口关上之后。诱发的话攻击进入「伤害步骤开始时」这一步，先处理诱发的效果
    （`State.battleStart_fires`）；不诱发的话直接进入伤害计算前的窗口（`State.battleStart_quiet`）。发动条件看和这张卡战斗的
    怪兽（`State.trigCond_foe`；直接攻击时不成立：`State.trigCond_foe_direct`），发动时记住它
    （`State.refFor_destroyFoe`，不取对象），结算时它还满足条件就破坏（`State.resolve_destroyFoe`），自己的怪兽不受影响
    （`State.resolve_destroyFoe_mine`）；之后攻击对象不在了的话这次攻击结束，不进行伤害计算、不翻开攻击对象
    （`State.afterChain_started`、`State.afterChain_started_gone`）。
  * **伤害计算后**：战斗伤害给与了，要被战斗破坏的怪兽还留在场上（`State.strike_ids`、`Monster.doomed`），先处理诱发的
    效果，反转效果、「给与对方战斗伤害时」的效果也是这时处理（`State.afterChain_damageCalc_fires`）；处理完了要被
    战斗破坏的怪兽才离场（`State.afterChain_battled`、`State.fall_monsters`、`State.battleBreak_opp`、
    `State.battleBreak_me`：已经离场的不会再被破坏）。离场之前不能成为效果的对象（`State.unaimable_doomed`），不能发动
    诱发即时效果（`State.quickOk_doomed`），先被效果破坏的话是被效果破坏（`Monster.gone_doomed`）。没有诱发的话伤害计算
    和战斗破坏一起处理（`State.afterChain_damageCalc_quiet`）。除外和这张卡战斗的怪兽：`State.refFor_banishFoe`、
    `State.resolve_banishFoe`。
  * **伤害步骤结束时**：还在场上的话是场上的那只怪兽的效果（`State.stopFire_field`），被战斗破坏了的话在墓地里诱发
    （`State.stopFire_gone`）；诱发的话战斗留到它们处理完（`State.concludes_fires`、`State.afterChain_ended`），不然马上结束
    （`State.concludes_quiet`）。和这张卡战斗的怪兽变成守备表示：`State.resolve_tireFoe`。
  * 发动条件：那只怪兽（这张卡）被战斗破坏的场合（`State.trigCond_felled`）、里侧表示的这张卡被攻击
    （`State.trigCond_hidden`）、这张卡还在场上（`State.trigCond_standing`）、攻击力低于这张卡的守备力
    （`State.trigCond_outlasts`）、守备力在这张卡的攻击力以下（`State.trigCond_overpowers`）、自己场上有这张卡以外的……
    （`State.trigCond_ally`），两个条件都要成立（`State.trigCond_and`）。
  预算：每次攻击留着 30，每个时点最多诱发 2 个，一个 4（`State.clashFires_weight`、`State.battleStart_budget`、
  `State.afterBattle_budget`、`TrigEffect.foe_safe`）。
* **从手卡发动的起动效果**（守墓的司令官、电虫、傀儡植物、傀儡虫、嗜杀恐龙、垃圾食人魔）：把这张卡从手卡丢弃
  （或者送去墓地）发动，只能是自己在自己的主要阶段、开放状态下（`State.triggerOk_main`、`State.timingOk_main`），
  速度 1（`CardKind.speed_main`；手坑是 2：`CardKind.speed_handTrap`），所以只能作为连锁的第 1 环
  （`State.canActivate_main`）。那一环是怪兽的效果的发动，对手可以用「怪兽的效果发动时」的卡连锁
  （`State.pushLink_monster`）。「这个卡名的效果 1 回合只能使用 1 次」被无效也算用过
  （`State.resolveBody_negated_monster_locked`；魔法陷阱卡的「1 回合只能发动 1 张」被无效不算）。
* **破坏攻击力最高（最低）的 1 只怪兽**（槌击、万能地雷 阔剑式、地碎、地割）：不取对象，候选至少有 1 只才能发动
  （`State.refFor_destroyTop`）；有候选就一定有最高的（`State.topCount_pos`），最高的不比任何候选低
  （`State.isTop_le`、`State.isTop_of_le`）。结算时最高的有 2 只以上才停下来让发动的一方选
  （`State.canChoose_destroyTop`、`State.needsChoice_destroyTop`），只能选最高的其中 1 只（`State.choiceRef_destroyTop`），
  破坏选的那只（`State.resolve_destroyTop_chosen`）；只有 1 只的话直接破坏它，别的怪兽留在场上
  （`State.resolve_destroyTop`、`State.resolve_destroyTop_count`）。
* **从卡组送去墓地**（愚蠢的埋葬、终末之骑士）：选的方式和从卡组检索一样（`State.choiceRef_dump`），
  自己卡组里有满足条件的卡才能发动（`State.canChoose_dump`、`State.refFor_dump`），结算时卡组里还有的话停下来选
  （`State.needsChoice_dump`）；选的卡离开卡组放在墓地的最后，手卡、怪兽、对方的卡都不变
  （`State.resolve_dump`、`State.resolve_dump_count`、`State.resolve_dump_other`）。不取对象，结算时预算不增加
  （`TrigEffect.dump_safe`、`State.dump_core`：卡组的卡计入预算，墓地的卡不计入）。
* **基本分**（死亡流星、古之叶、身份转换、英豪礼物、生命转换、伤停补时、对活路的希望）：「基本分……的场合才能发动」的卡
  在支付代价之前看双方现在的基本分，不满足的话不能发动（`State.cond_no_activate_lp`；生命转换哪一方多都可以：
  `LPCond.holds_gap`，`LPCond.holds_opp`）。基本分「变成」某个数的效果不是伤害也不是回复，结算时按那时的基本分改变、
  再抽卡（`State.refFor_lp`、`State.resolve_lp`）：身份转换只在自己多的时候交换（`LPFx.swap_spec`），同一方连锁两张
  也只交换一次（`LPFx.swap_twice`）；生命转换双方都变成 3000（`LPFx.both_spec`）；英豪礼物在对方已经是 8000 时什么都
  不做（`LPFx.reset_spec`）；伤停补时变成比对方少 1000，已经是的话不能发动（`LPFx.trail_spec`）；对活路的希望每相差
  2000 抽 1 张，支付了代价之后再看卡组够不够（`LPFx.drawGap_spec`）。都不会让预算增加（`Effect.lp_safe`）。
* **召唤成功时发动的陷阱**（落穴、奈落的落穴、激流葬、伏兵）：只在召唤成功的响应窗口里，只有对方（激流葬哪一方都可以），
  攻击力有要求的话召唤的怪兽里要有还表侧表示在场上、攻击力够的（`State.triggerOk_summon`、`State.triggerOk_summon_any`）。
  通常召唤、反转召唤的窗口里看的是那 1 只（`State.summonedNow_summoned`）；规则上的特殊召唤的窗口里是这次召唤的全部怪兽，
  落穴、伏兵不能响应（`State.summonedNow_special`、`State.triggerOk_summon_special`）。奈落的落穴以召唤的怪兽全部为对象
  （`State.refFor_destroySummoned`），结算时只破坏其中还表侧表示、攻击力还够的，变成里侧表示了的、攻击力下降了的留在场上，
  别的怪兽不变（`State.resolve_destroySummoned`、`State.resolve_destroySummoned_mine`、`State.destroySummoned_keeps`）；不让预算增加
  （`Effect.destroySummoned_safe`）。
* **「从以下效果选择 1 个发动」**（隐居者的猛毒药、闪电风暴、治安战警队对决）：动作的对象不是 `Target.alt`、
  `Target.altAt` 的话发动第 1 个效果，`.alt k`、`.altAt k t` 是第 `k + 2` 个效果（`Card.pick_spec`）；能不能发动、
  对象都按选的效果判断，加入连锁的也是它（`State.activateCard_pick`、`State.activateCard_alt`）；没有那个效果的话
  不能这样发动（`State.activateCard_no_alt`，怪兽卡没有别的效果：`Card.altEffect_monster`）。闪电风暴在自己场上有
  表侧表示的卡时不能发动（`State.cond_no_activate_faceUp`）。
* **「1 回合 1 次：可以把这张卡变成里侧守备表示」**（死亡骆驼、圣甲虫群、蝗虫的军势、隐形鸟、美杜莎蠕虫、石像迎击炮）：
  起动效果这一环记着发动的怪兽自己（`State.ignite_turnSet_ref`），结算时它还表侧表示的话变成里侧守备表示，攻击力、
  守备力的变化消失，「1 回合 1 次」不重置，召唤过、改变过表示形式、攻击过这些不变（`Monster.turnSet_spec`），所以这回合
  没有召唤、没有改变过表示形式、没有攻击的话之后还能反转召唤（`State.changePosition_turnSet`）。反转时会诱发效果的怪兽
  不能发动（`State.ignite_turnSet_onFlip`）。「反转召唤成功时」的效果只在反转召唤成功时诱发
  （`TrigWhen.flipSummoned_firesOn`、`Monster.fires_flipSummoned`），被攻击翻开、被效果变成表侧表示都不诱发。
* **「可以作为 2 只的数量解放」**（帝王海马、双价体、圣构体、蔷薇之魔女）：要召唤、盖放的卡满足条件的话这只怪兽算作 2 只
  （`Monster.tributeWeight_eq_two`；效果无效的话只算 1 只：`Monster.tributeWeight_negate`），只解放它就能上级召唤
  7 星以上的怪兽（`State.tributeOk_double`）；解放的只数比 `tributesFor L` 少的话，里面一定有这样的怪兽、要召唤的卡
  满足它的条件（`State.summon_fewer_double`）；没有算作 2 只的怪兽的话正好解放 `tributesFor L` 只
  （`State.summon_tributes_exact`）。
* **「可以不用解放作召唤」**（电子鲨、强力侵略者、疾风之暗黑骑士 盖亚）：5 星以上的怪兽不解放就通常召唤了的话，它有
  这个效果、条件成立（`State.summon_free`）；反过来条件成立、这回合还能通常召唤的话就能不解放召唤
  （`State.normalSummon_free_isSome`）；不能不解放地盖放（`State.set_not_free`）。「唯一的手卡」数这张卡自己
  （`State.procCond_handOnly`），「对方场上有 2 只以上怪兽」里侧表示的也算（`State.procCond_oppAtLeast`）。
* **「可以把 1 只……怪兽解放作上级召唤」**（光神机-轰龙、堕天使 迪赛尔、异虫王；永续魔法上级召唤力）：7 星以上的怪兽有一种
  条件成立的方法、场上有 1 只满足它的条件的怪兽的话，只解放它就能通常召唤（`State.summonOk_one`、`State.oneWays_own`、
  `State.oneWays_aura`）；6 星以下的怪兽没有这种方法（`State.oneTributeOk_low`），只写着「上级召唤」的不能这样盖放
  （`State.oneTributeOk_attackOnly`）。鲛颚人不能解放水属性以外的怪兽（`State.normalSummon_tributeAttr`）。「把……怪兽解放作
  上级召唤成功时」的效果只在解放的怪兽里有满足条件的时诱发（`TrigWhen.firesOn_raised`）；邪帝 盖乌斯除外的不是暗属性怪兽的话
  没有伤害（`State.burnIf_lp`），战甲机人 铠电合的除外不是破坏（`Sweep.ban_not_destroy`、`State.dropSpellTraps_banish`），
  虎龙不能选场地区的卡（`State.spotId_noField`），投人的巨魔不能解放衍生物（`MonsterFilter.matches_noToken`）。
* **「不能发动……」**（暗黑之侵略者、真空鼬鼠、电气长颈鹿、魔法族之里、魔钟洞、超次元机器人 银河破坏王）：这一方现在不能
  发动的（`State.gagged`：这回合的限制、对方怪兽的持续效果、场上的魔法·陷阱卡、连锁的最后一环的限制），卡、墓地的效果、
  诱发效果、起动效果、诱发即时效果各有一条定理说明发动不了（`State.canActivate_gagged`、`State.graveOk_gagged`、
  `State.canTrigger_gagged`、`State.ignite_gagged`、`State.quickOk_gagged`）。这回合的限制只会增加
  （`State.resolve_gag`、`Player.silence_blocks`），「不能对应……」只管下一环（`State.gagged_chain`、`State.chainGag_free`），
  持续效果随着怪兽离场、变成里侧表示、效果无效而消失（`State.monGag_none`），「进行战斗的场合」到战斗阶段结束为止
  （`State.holds_endBattlePhase`）。魔法族之里不会让双方同时不能发动（`State.gagFor_only`），魔钟洞只限制怪兽多的一方
  （`State.gagFor_more`）。躲避龙的召唤没有召唤之际的窗口（`State.negatable_sure`），雪暴公主召唤成功时对方就不能发动
  （`State.summonSuccess_gagged`），惩罚游戏！要对方手卡正好 4 张（`State.condOk_oppHand`）。
* **封锁陷阱卡**（人造人-念力震慑者、王宫的通告、漆黑的战士 狼人、幻影之龙）：场上有表侧表示的人造人-念力震慑者
  （召唤的响应窗口里的不算：`State.jinzoOn_of`）的话双方都不能发动陷阱卡；战斗阶段中对方场上有表侧表示的漆黑的战士 狼人
  的话自己不能发动（`State.trapLock_jinzo`、`State.trapLock_warwolf`、`State.trapLock_not_battle`、
  `State.canActivate_trapLock`）。人造人-念力震慑者让场上的陷阱卡的效果全部无效，王宫的通告让其他的陷阱卡的效果无效
  （`State.auraOff_jinzo`、`State.auraOff_decree`；魔法卡不受影响：`State.auraOff_spell`）：持续效果不适用
  （超重力网、六芒星之咒缚：`State.auraBlocked_jinzo`、`State.positionLocked_jinzo`），陷阱卡的一环结算时效果不处理，
  永续陷阱留在场上（`State.resolveBody_trapNegated`、`State.settleOff_persistent`、`State.settleOff_once`、
  `State.needsChoice_trapNegated`；暗之咒缚照样连着对象：`State.trapNegated_keepsTarget`）。效果被无效的陷阱卡连着的
  怪兽离场的话它留在场上（`State.removeMonsters_auraOff`；解放、作为素材的话看离场之前的局面：`State.release_eq`、
  `State.releaseWith_off`），被无效的活死人的呼声离场时怪兽不被破坏（`State.bounceSpellTrap_auraOff`；苏生之魂这样
  `Bond.always` 的卡照样破坏：`State.bounceSpellTrap_always`）。翻开人造人-念力震慑者会改变陷阱卡给的修正，所以「翻开不改变攻击力」这些定理
  要求翻开的不是它（`State.mods_flipTo`、`State.mods_updateMonster`）。
* **封锁特殊召唤**（结界像、虚无魔人、虚无之统括者、曾被称为神的龟、后被称为龟的神、正义盟军 D.D.阻隔虫）：所有的特殊召唤都看
  `State.maySpecial`，发动过的卡的誓约之外再看场上的封锁（`State.maySpecial_iff`、`State.maySpecial_player`）。封锁来自
  双方场上表侧表示、不在召唤之际的怪兽，虚无之统括者只封锁对方（`State.mem_spLocks`）；封锁禁止的特殊召唤哪一种都不行
  （`State.maySpecial_lock`），没有封锁的话和以前一样（`State.maySpecial_noLocks`、`State.spLocks_eq_nil`；效果被无效的
  怪兽没有封锁：`MonsterSpec.strip_spLock`）。结界像只让那个属性的怪兽特殊召唤（`Oath.forbids_attrs`），D.D.阻隔虫禁止光属性
  （`Oath.forbids_notAttrs`），两只龟按攻击力（`Oath.forbids_minAtk`、`Oath.forbids_maxAtk`）。誓约禁止的话场上没有封锁也不行
  （`State.maySpecial_of_player`）。
* **召唤成功时陷阱卡不能发动**（鹰眼、华丽的潜入工作员、侵略之炎、偷偷靠近的恶魔蝠鲼）：这种怪兽通常召唤成功的话记下
  `State.noTrapChain`（`State.summonSuccess_lock`；别的怪兽不记：`State.summonSuccess_noLock`），直到这次连锁结束双方都不能
  发动陷阱卡（`State.trapLock_noTrapChain`、`State.canActivate_trapLock`）；召唤成功的窗口照常打开
  （`State.summonSuccess_window`）。
* **攻击之后变成守备表示**（长枪龙、巨斧龙人、光子粉碎者；哥布林突击部队、哥布林精英部队）：伤害步骤结束时
  （`State.endDamageStep`：伤害计算之后，或者攻击对象在伤害步骤开始时不在了）攻击的怪兽记下这回合进入过伤害步骤，
  长枪龙这样的变成表侧守备表示（`State.endDamageStep_monster`、`State.afterChain_started`）；战斗阶段结束时
  （`State.endBattlePhase`：`.toMain2` 或者攻击无力化）哥布林突击部队这样的变成表侧守备表示
  （`State.endBattlePhase_monsters`、`State.turnAction_toMain2`）。效果被无效的怪兽没有这些效果
  （`MonsterSpec.strip_sumNoTraps`）。
* **从卡组最上面送去墓地**（针虫的巢窟、针虫、吸血者；光之援军的代价）：不用选，卡组最上面的几张按顺序接在墓地的最后
  （`Player.mill_spec`、`Player.mill_count`），卡组不够的话送到没有为止（`Player.mill_all`）；结算时发动的一方和对方的
  卡组各送几张（`State.resolve_mill`）。针虫的巢窟要卡组有那么多张才能发动（`State.refFor_mill`、
  `State.refFor_mill_short`），诱发效果卡组不够也能发动（`State.refFor_mill_free`）。作为代价（光之援军）卡组要有那么多张
  （`State.activateFrom_mill`、`State.no_mill_no_activate`），检索的发动条件按支付代价之前的局面判断
  （`State.targetState_mill`）。不取对象，预算只会变少（`TrigEffect.mill_safe`、`State.mill_core`）。
* **任意数量特殊召唤同名卡**（鬣狗、突击枪犬、英雄小子、D少年组、巨型病毒、迅捷鼯鼠从卡组，首领龟从手卡）：怪兽区有空位、
  卡组（手卡）里有那种卡才能发动（`State.refFor_swarm`；巨型病毒、迅捷鼯鼠是强制发动，总能发动）。结算时选几张：
  编号从小到大，都能特殊召唤，只数不超过主要怪兽区的空位（`State.swarmOk_room`），至少选 1 张；巨型病毒、迅捷鼯鼠
  先给与伤害、回复基本分，然后可以一张都不选（`State.choiceRef_swarm`、`State.choiceRef_swarm_nil`）。选了几张就
  特殊召唤几只（`State.swarmOk_count`），放在怪兽区最后，离开卡组（手卡）（`State.resolve_swarm`、`State.swarmIn_player`、
  `State.swarmIn_other_src`），迅捷鼯鼠是里侧守备表示，别的是表侧表示（`swarmMonsters_spec`）；D少年组之后受到
  只数 × 1000 的伤害。预算不会增加（`TrigEffect.swarm_safe`、`State.swarm_core`），场上的位置都合规
  （`State.Frame.swarmIn`、`State.ZonesOk.swarmIn`）。
* **场上的这张卡被破坏送去墓地时**（水精鳞-深渊琳德；被卡的效果破坏：杀人马铃薯、暗海救生圈、XX-剑士 加尔塞姆）：
  从场上送去墓地时记着原因（`Monster.gone_spec`）。「被破坏」的效果被战斗破坏、被卡的效果破坏、
  被规则破坏都诱发，被解放、作为素材不诱发；「被卡的效果破坏」的效果只在被卡的效果破坏时诱发，别的时候都不诱发
  （`TrigWhen.destroyed_firesOn`、`TrigWhen.destroyed_firesOn_other`、`Monster.fires_destroyed_no`）。诱发的话
  由持有者在墓地里发动（`Monster.fires_destroyed`）。卡的效果破坏场上的怪兽时，它们诱发的效果都排进队列
  （`State.dropMonsters_fires`）；得到控制权的怪兽放不下被规则破坏（`State.handOver_full`、`Monster.gone_byRule`），
  「被卡的效果破坏」的效果不诱发。
* **这张卡被破坏送去墓地时（不限场上）**（小角龙、死之花、薰风松鼠、重装机甲 装甲车龙）：通常召唤、特殊召唤
  被神之宣告、升天之角笛无效并破坏的怪兽不是从场上送去墓地，「场上的这张卡」的效果不诱发，不看位置的诱发
  （`TrigWhen.destroyed_firesOn_negated`、`TrigWhen.firesOn_negated`、`Monster.fires_negated_eq`、
  `Monster.fires_negated_nil`），排进待处理的队列（`State.negateSummon_pending`、`State.negateSummon_fires`）；
  除外、回到手卡的不诱发（`State.negateSummon_pending_of_ne`；怪兽诱发的效果都不是魔法·陷阱卡的，
  `Monster.fires_spellFx`）。在墓地里发动，不记着怪兽（`Monster.fires_mon`、
  `Monster.fires_field_mon` 也不算它）。
* **被对方怪兽的攻击破坏时**（魔装战士 火鸟、朱雀召唤士）：条件是发动的一方不是回合玩家（`State.trigCond_attacked`）。
  **墓地里卡名不同的怪兽**（熔岩焚烧者、熔岩风神翼龙）：同名的卡只算 1 种（`State.procCond_grave`）。
* **连击**（连击战士、连击大师）：自己的主要阶段 1 里 2 环以上的连锁开始结算时，自己场上表侧表示的「连击」怪兽记下
  （`State.markCombo_eq_map`；别的时候什么也不记：`State.markCombo_of_not`），这回合可以攻击 2 次，没有记下的话
  只能攻击 1 次（`Monster.maxAttacks_combo`、`State.attack_lt`、`State.attack_combo_once`；别的怪兽不变：
  `Monster.maxAttacks_not_combo`）。效果无效的话只能攻击 1 次（`Monster.negate_maxAttacks`），变成里侧表示的话
  记下的连锁消失（`Monster.turnSet_comboed`）。
* **攻击 2 次**（`State.maxAttacks`）：效果给的（奇异三叶草、灰翼龙：`State.maxAttacks_twice`）、
  装备卡的（闪光之双剑-雷震：`State.maxAttacks_aura`）、「只要场上有『海』存在」的（人鱼骑士：
  `State.maxAttacks_environment`）都是 2 次，都没有的话和以前一样（`State.maxAttacks_of`），有几个也不叠加
  （`State.maxAttacks_le`）。魔法卡只能以还不能攻击 2 次的怪兽为对象（`State.refFor_pump_twice_already`）、
  只能在还能进入战斗阶段时发动（`State.refFor_pump_twice_noBP`），结算时对象还在场上的话记下
  （`State.resolve_pump_twice`，变成里侧表示的也是）；奇异三叶草记下对象（`State.resolve_pump_solo`），
  之后别的怪兽不能宣言攻击（`State.attackBlocked_only`）。灰翼龙的起动效果记着自己（`State.ignite_twice_ref`），已经能攻击 2 次、
  不能进入战斗阶段的话不能发动（`State.ignite_twice_none`），结算时还表侧表示的话记下（`State.resolve_twice`）。
  变成里侧表示的话消失（`Monster.turnSet_twice`），效果被无效也不消失（`Monster.negate_twice`）。
* **自己场上的怪兽被战斗破坏时**（英雄标记、命运标记、子机猎手、黑翼雷电、小道里的牲祭）：只在伤害计算之后的
  战斗破坏之后的窗口里，被破坏的怪兽里有自己的、满足条件的（`State.triggerOk_battleDestroyed`）；这个窗口里不能
  发动「没有条件」的卡（`State.triggerOk_free_lost`）。衍生物不算送去了墓地（`Lost.when_token`）。子机猎手回复
  窗口记着的怪兽的原本攻击力（`State.resolve_lost`、`State.lostValue_none`）。
* **伤害计算时的陷阱**（护卫防壁、体力增强剂 超级Z、半反击）：体力增强剂 超级Z 只在伤害计算时的窗口里、自己要受到
  `n` 以上的战斗伤害时（`State.triggerOk_hurt`，没有进行中的战斗的话不行：`State.hurtAtLeast_noBattle`；
  先加上 `n` 基本分再算，基本分不够扣也一样：`State.hurtAtLeast_of`）。护卫防壁和栗子球一样，自己要受到这次战斗的
  伤害时才能发动（`State.refFor_shieldDraw`），卡组不够抽也不行（`State.refFor_shieldDraw_deck`），结算时这次战斗
  不受伤害、之后抽卡（`State.resolve_shieldDraw`）。半反击只能以被攻击的自己的怪兽为对象
  （`State.refFor_pump_attacked_side`、`State.refFor_pump_attacked`），上升的数值是攻击怪兽的原本攻击力的一半、
  小数进位（`State.pumpBy_half`；没有 `half` 的话就是 `n`：`State.pumpBy_of`）。
* **墓地发动的效果**（银河旋风、疾行再生、月华香、技能继承、马头鬼、幻影骑士团 无声靴）：把墓地的这张卡除外发动
  （`State.activateGrave_facts`）。「这张卡送去墓地的回合不能发动」的只能是一开始就在墓地的卡（`Card.old`），
  「1 回合 1 次」的这回合没用过、用了之后记下，自己的回合才能发动的只能在自己的回合，主要阶段发动的（咒文速度 1）
  只能在自己的主要阶段、开放状态下发动（所以只能是连锁 1：`State.activateGrave_spec`）。发动的卡已经除外了，
  连锁上的这一环没有发动的卡；魔法·陷阱卡的效果不是「怪兽的效果」，不能用「怪兽的效果发动时」的卡无效
  （`State.activateGrave_monsterEffect`、`State.triggerOk_monsterEffect`）。连锁上记着的墓地的卡的位置跟着变
  （`Link.leaveGrave`），连锁的咒文速度还是合法的（`State.activateGrave_WF`）。每发动一次用掉一次「还能发动的次数」
  （`Player.effectsLeft`），所以回合还是有限的（`State.activateGrave_budget`）。
* **魔法·陷阱卡离场时的效果**（黑项链、风魔手里剑、魔术咒文书、古代的机械战车、大日素材）：有离场时诱发的效果的
  魔法·陷阱卡离场，「被破坏的场合」的是被破坏的、「表侧表示的这张卡」的是表侧表示的话，诱发那个效果
  （`Card.leaveFires_of`）；不是被破坏的（结算完送去墓地、被新的场地魔法替换）、里侧表示的不诱发
  （`Card.leaveFires_notDestroyed`、`Card.leaveFires_faceDown`），怪兽卡没有这种效果（`Card.leaveFires_monster`）。
  魔法与陷阱区的卡被破坏送去墓地的话排进待处理的队列（`State.dropSpellTraps_fires`），被除外的话不诱发
  （`State.dropSpellTraps_banish_pending`），别的效果不变（`State.dropSpellTraps_pending`）；发动的卡结算完送去墓地
  也诱发（`State.finishLink_pending`），发动被无效的卡不当作在场上的卡，不诱发（`State.skipLink_pending`、
  `State.skipLink_negated_pending`；差分测试找到的，ygopro 也是这样）。这些效果记着 `spellFx`
  （`Card.leaveFires_spellFx`），组成的一环不是怪兽的效果（`State.spellFx_not_monsterEffect`）；离场时的效果和
  发动时的效果都不会让局面「变大」（`Card.leaveAbility_safe`、`Card.leaveAbility_kind`），在场上的时候就先留好了
  预算（`leaveUps`、`Link.leaveRes`），所以回合还是有限的。
* **场上符合条件的卡全部破坏、盖放的卡全部回到手卡**（扰乱三角飓风！！、最终战争、武装解除、局部性飓风……：
  `Effect.sweep`、`Effect.bounceSets`）：不取对象，范围里一张卡都没有的话不能发动（`State.refFor_sweep`），盖放的卡发动时
  不算它自己（`State.onlySelf_sweep`）。结算之后范围里的怪兽、魔法与陷阱区的卡都不在了（`State.resolve_sweep_monsters`、
  `State.resolve_sweep_spellTraps`），「场上的卡全部破坏」的话双方场上都是空的（`State.resolve_sweep_all`）；灵摆区的卡
  当作魔法卡，但不是永续魔法（`Sweep.hits_pendulum`）；狮鹫的羽毛扫回复破坏的张数 × 500（`State.resolve_sweep_lp`）。
  盖放的魔法·陷阱卡回到手卡的话，表侧表示的、怪兽、墓地和另一方都不变（`State.bounceSets_field`、
  `State.bounceSets_hand`）。发动条件里「攻击力 2500 以上」看现在的攻击力（`Player.ctlCount_minAtk`），「6 阶以上的超量
  怪兽」只有阶级够高的超量怪兽满足（`CardFilter.matches_rank`）。
* **特殊召唤，但不能攻击**（简易融合、电子革命、限定解除、沉默的死者、铠龙-武装龙-……：`AtkLimit`、`Effect.fromExtra`、
  `SummonFrom.ritual`）：效果写着「不能攻击」的话，这样特殊召唤的怪兽不能宣言攻击（`State.attackBlocked_noAttack`）；
  「不能直接攻击」的话对方场上没有怪兽也不能直接攻击（`State.canDirect_noDirect`），攻击怪兽不受影响
  （`State.attackBlocked_noDirect`）。这是让它特殊召唤的卡的效果：怪兽的效果无效了还在（`Monster.negate_limit`），
  变成里侧表示就没有了（`Monster.turnSet_limit`）。不用素材从额外卡组特殊召唤的只能是满足条件的融合怪兽
  （`State.callOk_spec`、`State.choiceRef_fromExtra`），没有的话不能发动（`State.refFor_fromExtra`），结算只动额外卡组和
  怪兽区（`State.resolve_fromExtra`）；当作融合召唤的离场之后还能特殊召唤，不当作的不行（`Monster.toCard_improper`），
  两种都算从额外卡组特殊召唤（`callHow_fromExtra`）。「无视召唤条件」的能选没有正规召唤过的仪式怪兽
  （`Card.canCall_ritual`），别的效果不行（`Card.canCall_false`）。
* **灵魂怪兽和一起收录的效果**（龙宫之姬、沙尘之恶灵、八俣大蛇、不死之炎鸟、雷帝神、因幡之白兔、雷霆终结龙……）：「召唤·反转时」的
  效果在通常召唤、反转召唤成功时和被翻开时诱发，特殊召唤成功时不诱发（`TrigWhen.summonedOrFlip_firesOn`、
  `Monster.fires_summonedOrFlip`）。「破坏这张卡以外的怪兽」留下发动效果的那只（`State.resolve_destroyOthers_self`、
  `TrigEffect.selfRef_others`），范围里满足条件的别的怪兽都不在了（`State.resolve_destroyOthers_rest`）；雷霆终结龙没有别的
  怪兽的话不能发动（`State.ignite_destroyOthers_none`）。「抽到手卡变成 N 张」少几张抽几张（`State.resolve_drawTo`、
  `State.resolve_drawTo_hand`；发动的条件：`State.refFor_drawTo`、`Effect.costFirst_drawTo`）。「回复给与的战斗伤害的数值」在诱发时算好
  （`State.dealing_hurtGain`；别的效果不变：`TrigEffect.withHurt_other`），吸血树熊直接攻击的话不诱发
  （`Monster.fires_clashDamage_direct`）。战斗伤害变成一半的（`Monster.takes_halfDeals`、`Monster.takes_halfTakes`）
  直接攻击也算（`State.damageCalc_direct_lp`），两只都有也只减一半，效果无效了就照原来的（`Monster.deals_negate`），不会让伤害
  变多（`Monster.takes_le`）。因幡之白兔只能直接攻击（`State.attack_onlyDirect`）。只影响之后的回合的效果照样诱发、发动，
  这一个回合里什么也不改变（`State.resolve_later`）。
* **召唤成功时的效果看召唤方法、攻击力变化**（废品战士、大薰风飞隼、XX-剑士 迅雷、东方龙、炎龙、No.17 海恶龙、百兽大行进……）：
  「这张卡同调召唤成功时」只在同调召唤成功时诱发，特殊召唤成功的别的方法（死者苏生、融合召唤……）不诱发
  （`TrigWhen.summonedBy_firesOn`、`Monster.fires_summonedBy`）。「这张卡的攻击力上升」记着发动效果的怪兽自己
  （`TrigEffect.selfRef_grow`），结算时只改变它（`State.resolve_grow_other`），攻击力正好上升那么多（`Monster.grown_atk`）；
  它的效果无效了，这部分就消失（`Monster.negate_grown`），别的卡给的攻击力变化还在（`Monster.negate_raised`）。
  「……怪兽全部攻击力上升」不取对象，数值在变化之前算好（`State.resolve_raise_monsters`、`Monster.raised_atk`），魔法卡没有
  满足条件的怪兽的话不能发动（`State.refFor_raise_none`），怪兽的必发效果照样发动（`State.refFor_raise_forced`）。
  「把这张卡以外的……解放」不能解放自己（`State.ignTributesOk_others`）。「这张卡不能直接攻击」的话对方场上没有怪兽也不行
  （`State.canDirect_barred`），No.17 海恶龙有素材的时候可以（`Monster.directBarred_mats`），效果无效了也可以
  （`Monster.directBarred_negate`）。
* **「攻击力变成……」**（收缩、限制解除、英豪冠军 断钢剑王、暗叛逆超量龙、黑羽-龙卷之哈里肯……）：变成某个数值以后，
  以前的上升下降都不算了（`Monster.fixAtk_start`），再变一次以后面的为准（`Monster.fixAtk_fixAtk`），之后的上升照样加上去
  （`Monster.raised_fixAtk`）。一半是小数进位的一半（`State.setVals_half`），2 倍按现在的数值算（`State.setVals_double`），
  「原本攻击力的 2 倍」和现在的数值没有关系（`State.setVals_orig`），攻守交换换的是现在的数值（`State.setVals_swap`）。
  只改原本数值的（`State.setVals_halfOrig`、`State.setVals_swapOrig`）不动上升下降，但是以前「变成……」的数值不再算；
  右手持盾左手持剑用两次就换回来了（`State.setVals_swapOrig_twice`）。自己的效果给自己的变化在效果无效时消失
  （`Monster.negate_fixAtk_own`），别的卡给的还在（`Monster.negate_fixAtk`）；电控魔术师以自己为对象的话是自己给自己的
  （`State.applySet_own`）。里侧表示的怪兽不变（`State.setMon_faceDown`），连接怪兽没有守备力可以换（`State.setMon_link`）；
  「变成 0」不能以攻击力是 0 的怪兽为对象（`State.setHits_zero`），对象离场了什么也不变（`State.applySet_gone`）。
  哈里肯变成对象的攻击力，对象不变（`State.applySet_copy`、`State.setSelf_copy`）；暗叛逆超量龙上升对象失去的数值
  （`State.setSelf_gain`）。狡猾的落穴、墓地墓地的怨恨看墓地的卡（`State.condOk_graveNone`、`GraveCond.holds_least`），
  上弦式神的墓地里只能有机械族怪兽（`State.procCond_graveOnly_empty`、`State.procCond_graveOnly_other`），娱乐伙伴 鞭子蛇
  在战斗阶段不能发动（`State.quickOk_mainOnly`）。
* **出场方法决定的原本数值、写着「?」的攻击力·守备力**：可变机兽 炮手龙、地狱大百足、深夜急行骑士不解放就召唤的话原本的
  攻击力·守备力变成卡上写的数值（`State.normalSummon_made`、`Monster.origAtk_made`），解放得够的话不变
  （`State.madeBy_tribute`），效果无效、变成里侧表示的话变回去（`Monster.negate_made`、`Monster.turnSet_made`）；炮手龙
  也可以不解放地盖放（`State.summonOk_freeSet`），恶龙用召唤规则特殊召唤的话减半（`State.procSummon_monster`）。
  命运女郎数自己的等级（`State.perCount_me`），计算器人数等级合计（`State.perCount_levels`），寄生体 壁虱只数衍生物
  （`State.perCount_tokens`）。无限恐龙、失落守护者变的是原本的数值（`State.origAtkOf_base`、`State.atkPerBonus_noAtk`），
  已经被收缩变了的话不再算张数（`State.origAtkOf_batk`）。写着「?」的怪兽在场外不满足「攻击力（守备力）……以下」
  （`CardFilter.monsterOk_anyAtk`、`CardFilter.monsterOk_anyDfn`），两只龟也不禁止它。紫炎把原本的攻击力变成 2000
  （`State.setVals_origTo`），对象的攻击力已经有 2000 的话不处理（`State.setMon_below`）；茫漠的死者看自己的基本分
  （`State.procCond_lpAtMost`）；猫鲨要有水属性的素材（`BattleProof.holds_matAttr`）；深夜急行骑士不能从卡组特殊召唤
  （`State.pickMonster_noSpDeck`），从手卡可以（`State.pickMonster_hand`）；多样进化从两个系列里选
  （`CardFilter.matches_orSeries`）。
* **不能成为效果的对象、不会被效果破坏**（龙魔人 龙骑士之王、威风妖怪·狸、荷鲁斯的仆人、超量遮护罩、海龙神的加护、我我我防御、
  半封……）：保护写在一个 `Ward` 里，只对对方的效果的挡不住自己的（`Ward.stops_own`），只对几种卡的挡不住别的卡的
  （`Ward.stops_kind`），异次元龙只挡不取对象的（`Ward.stops_loose`）。没有保护的话结算和以前一样（`State.resolve_unwarded`、
  `State.warded_none`）。不会被破坏的怪兽在黑洞、地割、鱼弹突击、神圣防护罩 -反射镜力-、落穴之后还在场上（`State.resolve_destroyMonsters_spared`、
  `State.resolve_destroyMonster_spared`、`State.resolve_destroyCard_spared`、`State.resolve_massRemoval_spared`、
  `State.resolve_destroySummoned_spared`），炸裂装甲什么也不做（`State.resolve_removeAttacker_spared`）；除外不是破坏，挡不住
  （`State.resolve_destroyCard_banish`、`State.resolve_destroyMonster_banish`）；活死人的呼声离场时也留在场上
  （`State.bounceSpellTrap_safe`、`State.removeSpellTraps_safe`）。不能成为对象的怪兽不能选
  （`State.aimOk_monster`、`State.activateCard_aims`、`State.trigRef_unaimable`），攻击的怪兽是这样的话炸裂装甲不能发动
  （`State.aimOk_attacker`），毒蝎的陷阱、速攻稻草人不取对象，照样能发动（`State.aimOk_loose`）；没有对象的效果不受影响
  （`State.aimOk_none`）；代价是取除超量素材的效果，支付代价之前就要有可以选的对象（`State.aimPaid_noAim`，
  超量遮护罩在场时只有一个素材的机装天使 引擎天兵不能以自己为对象）。保护来自怪兽的持续效果（`State.warded_shield`，条件：`Shield.on_noHand`、`Shield.on_main2`、
  `Shield.on_pos`；管得到谁：`Shield.covers_others`、`Shield.covers_me`、`Shield.covers_maxAtk`）、超量遮护罩这样的
  魔法·陷阱卡（`State.warded_equip`）、「这回合自己场上的……」（`State.warded_shelter`，之后上场的也算：
  `State.resolve_ward_field`；亚马逊童军只给现在有的：`State.resolve_ward_now`）和效果给这只怪兽的（`State.warded_own`、
  `State.resolve_ward_one`）；效果无效了自己的保护消失、别的卡给的还在（`Monster.negate_wards`），变成里侧表示的话都消失
  （`Monster.turnSet_wards`）。海龙神的加护保护的怪兽也不会被战斗破坏（`State.battleGuard_warded`），异次元龙只在和攻击力
  1900 以下的怪兽战斗时不会（`State.battleGuard_strong_foe`）；极弱音不能对同一只怪兽适用两次（`State.setHits_fresh`）；
  暗之侯爵 彼列同名的怪兽照样能被选择为攻击对象（`Monster.screens_unlike`）；红莲守卫者也能响应对方从墓地发动的魔法·陷阱卡的
  效果（`State.triggerOk_chaining_other`）。
* **不受……的效果影响**（天下人 紫炎、深海战士、绝对魔法禁止区域、暴君的威压、禁忌的圣枪、神龙骑士 闪耀……）：照样能成为对象
  （`State.deafTo_aim`），但是效果对它什么也不做：不破坏、不除外（`State.spares_immune`、`State.spares_immune_killer`），只对
  这一只怪兽做什么的效果结算之后局面不变（`State.resolveOn_immune`），影响很多怪兽的效果跳过它（`State.reach_immune`），
  留在场上的卡和别的怪兽的持续效果也不适用（`State.deaf_spellTrap`、`State.deaf_monster`），和睦的使者保护不了它
  （`State.protects_immune`），不能作为融合、仪式召唤的素材（`State.canMelt_immune`、`State.fusionOk_immune`、
  `State.ritualOk_immune`）。挡得住谁的什么效果看 `Immune.stops`：自己的效果总是适用（`Immune.stops_self`），别的种类的卡
  （`Immune.stops_kind`）、「对方的」时自己这一方的（`Immune.stops_own`）照样适用。来自怪兽的持续效果
  （`State.immuneTo_exempt`，管得到谁：`Exempt.covers_me`、`Exempt.covers_others`、`Exempt.covers_owned`、
  `Exempt.covers_plain`、`Exempt.covers_when`）、魔法·陷阱卡（`State.immuneTo_aura`）和这回合的效果（`State.immuneTo_given`、
  `State.resolve_pump_immune`）；里侧表示的怪兽没有（`State.immuneTo_faceDown`），效果被无效的话自己的消失、别的卡给的还在
  （`Monster.negate_exempts`），变成里侧表示的话都消失（`Monster.turnSet_immunes`）。
* **不能通常召唤，可以盖放**的怪兽（怒怒怒机器人）不能表侧表示通常召唤（`State.normalSummon_setOnly`）；**解放的怪兽必须是……**
  （对流气圈鸟）的怪兽上级召唤时解放的都是那个种族的怪兽（`State.normalSummon_tributeRace`）。
* **作为同调·连接素材送去墓地、为上级召唤而解放时诱发的效果**（氮素同调士、阳光妖精、电子界白帽客、骷髅骑士……）：等到召唤成功
  才诱发（`State.extraSummon_matFires`、`State.normalSummon_matFires`），召唤方法和召唤的怪兽都要对得上
  （`TrigWhen.material_firesOn`、`Monster.matFires_other`），由持有者在墓地里发动（`Monster.matFires_spec`）；离场时不诱发
  （`Monster.fires_material_toGrave`），召唤被无效的话不诱发（`State.finishSummon_negated`），盖放
  （`State.normalSummon_set_noMat`）、超量召唤（`ExtraKind.matFires_xyz`）也不诱发。「那只怪兽的攻击力上升」（高超同调士）说的是
  召唤的怪兽（`Pend.self_spec`、`Monster.matFires_grow`），它的效果无效了上升的也还在（`Monster.negate_grown_mat`）。
* **场上的这张卡被解放时**（进化虫·圣诱蛇、念力王牌机师）：上级召唤、盖放、仪式召唤、代价的解放都诱发（`Monster.fires_tributed`），
  被破坏、作为素材离场的不是被解放（`Monster.gone_released`、`Monster.fires_tributed_no`）。「被破坏送去墓地时」的效果相反。
* **召唤规则的一般条件**（暗黑武装龙、裁决之龙、五灵神、正义盟军 宇宙封闭机……）：数某些地方的卡
  （`State.procCond_count`），「正好 3 只」多一只也不行（`State.procCond_exactly`、`State.procCond_exactly_over`），
  「而且」「或者」（`State.procCond_both`、`State.procCond_either`），「自己场上的怪兽全部是……」没有怪兽也可以
  （`State.procCond_onlyMine`），「2 星或者 2 阶」（`SpecCond.ok_levelRank`）；条件不成立就不能这样特殊召唤
  （`State.procSummon_cond_false`）。「这个方法特殊召唤之后，这回合自己不能……」召唤之后才限制（`State.procSummon_oath`）。
* **等级变化**（波动共鸣、骚骚虫、复制植物、光子卫星……）：「变成 `n` 星」之前的上升下降不再算（`Monster.relevel_to`），
  之后的照样加（`Monster.relevel_to_up`），最少是 1（`Monster.level_pos`、`Monster.relevel_down`、
  `Monster.relevel_down_up`）；没有等级的怪兽不变（`Monster.relevel_noLevel`）。自己的效果给自己的在效果被无效时消失
  （`Monster.negate_relevel_own`），别的卡给的还在（`Monster.negate_relevel`），变成里侧表示、离场就没有了
  （`Monster.turnSet_lvs`、`Monster.relevel_toCard`）。同调、超量、仪式召唤的素材看现在的等级（`State.synchro_materials`、
  `State.xyz_materials`、`Monster.seen_level`）。复制植物变成对象的等级（`State.setSelf_level`），光子卫星要两只都还表侧
  表示在场上（`State.setBoth_gone`、`State.setBoth_faceDown`），波动共鸣不能选已经是 4 星的（`State.setHits_level`），
  幻木龙不能选和自己等级一样的（`State.selfAim_same`），「另外 1 只」不能选自己（`State.selfAim_others`）。
* **场上的其他卡全部破坏**（裁决之龙、终焉之王 迪米斯）：不破坏自己（`Sweep.strikes_self`、`TrigEffect.selfRef_sweep`），
  其他的卡都不在了（`State.resolve_sweep_others`）；场上没有其他卡就不能发动（`State.ignite_sweepOthers_none`）。
-/

namespace YuGiOh

/-! ## 列表小引理 -/

theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have := length_filter_add_not p xs
    cases h : p x <;> simp [h] <;> omega


/-! ## 效果结算不改变什么 -/

/-- 一名玩家的怪兽区放得下：主要怪兽区最多 5 只，额外怪兽区最多用 1 个 -/
def Player.Fits (p : Player) : Prop := mainCount p.monsters ≤ maxMonsters ∧ emzCount p.monsters ≤ 1

/-- 一名玩家在一次操作前后：这回合有没有通常召唤过不变，「不能宣言攻击」不会解除，
怪兽不会变多，留下来的怪兽还在原来的位置（按顺序看各只怪兽的位置，之后的是之前的子列） -/
structure Player.Le (p q : Player) : Prop where
  normalSummoned : q.normalSummoned = p.normalSummoned
  cannotAttack : p.cannotAttack = true → q.cannotAttack = true
  monsters : (q.monsters.map Monster.zone).Sublist (p.monsters.map Monster.zone)

theorem Player.Le.refl (p : Player) : p.Le p := ⟨rfl, id, List.Sublist.refl _⟩

/-- 怪兽少了（留下来的位置不变）的话，还是放得下 -/
theorem fits_of_sublist {ms ns : List Monster} (h : (ns.map Monster.zone).Sublist (ms.map Monster.zone))
    (hf : mainCount ms ≤ maxMonsters ∧ emzCount ms ≤ 1) : mainCount ns ≤ maxMonsters ∧ emzCount ns ≤ 1 :=
  ⟨Nat.le_trans h.countP_le hf.1, Nat.le_trans h.countP_le hf.2⟩

theorem mainCount_le_of_sublist {ms ns : List Monster} (h : (ns.map Monster.zone).Sublist (ms.map Monster.zone)) :
    mainCount ns ≤ mainCount ms := h.countP_le

theorem Player.Fits.mono {p q : Player} (h : (q.monsters.map Monster.zone).Sublist (p.monsters.map Monster.zone))
    (hp : p.Fits) : q.Fits :=
  fits_of_sublist h hp

/-- 不改变格子的修改（`List.map`）保持 `Player.Fits` -/
theorem Player.Fits.map {p q : Player} (g : Monster → Monster) (hg : ∀ m, (g m).zone = m.zone)
    (hq : q.monsters = p.monsters.map g) (h : p.Fits) : q.Fits := by
  refine Player.Fits.mono ?_ h
  rw [hq]
  simp only [List.map_map, Function.comp_def, hg]
  exact List.Sublist.refl _

theorem mainCount_append (ms : List Monster) (m : Monster) :
    mainCount (ms ++ [m]) = mainCount ms + (if m.zone.isEmz then 0 else 1) := by
  unfold mainCount
  cases h : m.zone.isEmz <;> simp [List.countP_append, h]

theorem emzCount_append (ms : List Monster) (m : Monster) :
    emzCount (ms ++ [m]) = emzCount ms + (if m.zone.isEmz then 1 else 0) := by
  unfold emzCount
  cases h : m.zone.isEmz <;> simp [List.countP_append, h]

/-- 放得下的位置：加上这只怪兽之后，主要怪兽区最多 5 只，额外怪兽区最多用 1 个 -/
theorem fits_append_of_placeOk {side : Side} {ms os : List Monster} {link extra : Bool} {m : Monster}
    (h : placeOk side ms os link extra m.zone = true) (hf : mainCount ms ≤ maxMonsters ∧ emzCount ms ≤ 1) :
    mainCount (ms ++ [m]) ≤ maxMonsters ∧ emzCount (ms ++ [m]) ≤ 1 := by
  rw [mainCount_append, emzCount_append]
  revert h
  cases m.zone with
  | main =>
    simp only [placeOk, Bool.and_eq_true, decide_eq_true_eq, Zone.isEmz]
    intro h; simp; omega
  | col c =>
    simp only [placeOk, Bool.and_eq_true, decide_eq_true_eq, Zone.isEmz]
    intro h; simp; omega
  | emz r =>
    simp only [placeOk, Bool.and_eq_true, beq_iff_eq, Zone.isEmz]
    intro h; simp; omega

theorem fits_append_main {ms : List Monster} {m : Monster} (hz : m.zone.isEmz = false)
    (hlt : mainCount ms < maxMonsters) (hf : mainCount ms ≤ maxMonsters ∧ emzCount ms ≤ 1) :
    mainCount (ms ++ [m]) ≤ maxMonsters ∧ emzCount (ms ++ [m]) ≤ 1 := by
  rw [mainCount_append, emzCount_append, hz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- 去掉一些元素之后是原来的子列 -/
theorem dropIdxs_sublist {α : Type} (idxs : List Nat) : ∀ (l : List α) (b : Nat), (dropIdxs idxs l b).Sublist l
  | [], _ => by simp [dropIdxs]
  | x :: xs, b => by
    simp only [dropIdxs]
    split
    · exact List.Sublist.cons x (dropIdxs_sublist idxs xs (b + 1))
    · exact List.Sublist.cons_cons x (dropIdxs_sublist idxs xs (b + 1))

/-- 改变怪兽（不改变位置）之后各只怪兽的位置不变 -/
theorem map_zone_updateAt {f : Monster → Monster} (hf : ∀ m, (f m).zone = m.zone) :
    ∀ (l : List Monster) (i : Nat), (updateAt f l i).map Monster.zone = l.map Monster.zone
  | [], _ => rfl
  | x :: xs, 0 => by simp [updateAt, hf]
  | x :: xs, n + 1 => by simp [updateAt, map_zone_updateAt hf xs n]

theorem map_zone_map_if {f : Monster → Monster} (hf : ∀ m, (f m).zone = m.zone) (id : Nat) (l : List Monster) :
    (l.map fun m => if m.id == id then f m else m).map Monster.zone = l.map Monster.zone := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    split <;> simp [hf]

theorem map_zone_map_pred {f : Monster → Monster} (hf : ∀ m, (f m).zone = m.zone) (pred : Monster → Bool)
    (l : List Monster) : (l.map fun m => if pred m then f m else m).map Monster.zone = l.map Monster.zone := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    split <;> simp [hf]

/-- 改变怪兽的函数不改变位置（`{ m with … }` 这样的） -/
syntax "zone_tac" : tactic
macro_rules
  | `(tactic| zone_tac) => `(tactic|
      (intro m; (try dsimp only); (try unfold Monster.turnSet);
        repeat (first | rfl | split | simp only [Monster.exempted_zone, Monster.negateIf_zone])))

theorem sublist_zone_updateAt {f : Monster → Monster} (l : List Monster) (i : Nat)
    (hf : ∀ m, (f m).zone = m.zone := by zone_tac) :
    ((updateAt f l i).map Monster.zone).Sublist (l.map Monster.zone) := by
  rw [map_zone_updateAt hf]
  exact List.Sublist.refl _

/-- 每一步（除了通常召唤和进入战斗阶段）都保持的性质 -/
structure State.Keeps (s t : State) : Prop where
  firstTurn : t.firstTurn = s.firstTurn
  phase : t.phase = s.phase ∨ t.phase = .main2
  normalSummoned : t.me.normalSummoned = s.me.normalSummoned
  cannotAttack : s.me.cannotAttack = true → t.me.cannotAttack = true
  meMonsters : s.me.Fits → t.me.Fits
  oppMonsters : s.opp.Fits → t.opp.Fits

/-- 效果结算、伤害计算还保持响应窗口、连锁和优先权 -/
structure State.Frame (s t : State) : Prop extends s.Keeps t where
  window : t.window = s.window
  chain : t.chain = s.chain
  priority : t.priority = s.priority
  passes : t.passes = s.passes
  resolving : t.resolving = s.resolving

theorem State.Keeps.refl (s : State) : s.Keeps s := ⟨rfl, Or.inl rfl, rfl, id, id, id⟩

theorem State.Keeps.trans {s t u : State} (h1 : s.Keeps t) (h2 : t.Keeps u) : s.Keeps u where
  firstTurn := h2.firstTurn.trans h1.firstTurn
  phase := by
    rcases h2.phase with h | h
    · rw [h]; exact h1.phase
    · exact Or.inr h
  normalSummoned := h2.normalSummoned.trans h1.normalSummoned
  cannotAttack := fun h => h2.cannotAttack (h1.cannotAttack h)
  meMonsters := fun h => h2.meMonsters (h1.meMonsters h)
  oppMonsters := fun h => h2.oppMonsters (h1.oppMonsters h)

theorem State.Frame.refl (s : State) : s.Frame s := ⟨State.Keeps.refl s, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.trans {s t u : State} (h1 : s.Frame t) (h2 : t.Frame u) : s.Frame u :=
  ⟨h1.toKeeps.trans h2.toKeeps, h2.window.trans h1.window, h2.chain.trans h1.chain,
    h2.priority.trans h1.priority, h2.passes.trans h1.passes, h2.resolving.trans h1.resolving⟩

/-! 下面这些引理的形式都是「`s.Frame t` 推出 `s.Frame (操作 t)`」，用来一层层剥开（`frame_tac`）。 -/

theorem State.Frame.modifyPlayer {s t : State} {side : Side} {f : Player → Player}
    (hf : ∀ p : Player, p.Le (f p)) (h : s.Frame t) : s.Frame (t.modifyPlayer side f) := by
  refine h.trans ?_
  cases side with
  | mine =>
    exact ⟨⟨rfl, Or.inl rfl, (hf t.me).normalSummoned, (hf t.me).cannotAttack,
      Player.Fits.mono (hf t.me).monsters, id⟩, rfl, rfl, rfl, rfl, rfl⟩
  | opp =>
    exact ⟨⟨rfl, Or.inl rfl, rfl, id, id, Player.Fits.mono (hf t.opp).monsters⟩,
      rfl, rfl, rfl, rfl, rfl⟩

/-- 「这张卡的效果」的例外只动誓约：框架不变 -/
theorem State.Frame.lift (s : State) (l : Link) : s.Frame (s.lift l) := by
  unfold State.lift
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)
  · exact State.Frame.refl s

theorem State.Frame.unlift (t s : State) (l : Link) : t.Frame (t.unlift s l) := by
  unfold State.unlift
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl t)
  · exact State.Frame.refl t

theorem Player.put_le (p : Player) (b : Bool) (cs : List Card) : p.Le (p.put b cs) := by
  unfold Player.put
  split
  · exact ⟨rfl, id, List.Sublist.refl _⟩
  · exact ⟨rfl, id, List.Sublist.refl _⟩

theorem Player.Le.put {p q : Player} (b : Bool) (cs : List Card) (h : p.Le q) : p.Le (q.put b cs) := by
  unfold Player.put
  split
  · exact ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩
  · exact ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩

theorem Player.Le.bury {p q : Player} (cs : List Card) (h : p.Le q) : p.Le (q.bury cs) :=
  ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩

/-- 诱发的效果加入待处理的队列：框架不变 -/
theorem State.Frame.addPending {s t : State} {ps : List Pend} (h : s.Frame t) : s.Frame (t.addPending ps) :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 错过时点只丢掉待处理的诱发效果：框架不变 -/
theorem State.Frame.missTiming {s t : State} (h : s.Frame t) : s.Frame t.missTiming :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.toGrave {s t : State} {side : Side} {ms : List Monster} {b d : Bool} {why : Gone}
    (h : s.Frame t) : s.Frame (t.toGrave side ms b d why) :=
  State.Frame.addPending (State.Frame.modifyPlayer (fun p => Player.Le.bury _ (Player.put_le p _ _))
    (State.Frame.modifyPlayer (fun p => Player.Le.bury _ (Player.put_le p _ _)) h))

theorem State.Frame.dropMonsters {s t : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    (h : s.Frame t) : s.Frame (t.dropMonsters side pred b g) :=
  State.Frame.toGrave (State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.map _ List.filter_sublist⟩) h)

theorem State.Frame.dropSpellTraps {s t : State} {side : Side} {pred : SetCard → Bool} {b d : Bool}
    (h : s.Frame t) : s.Frame (t.dropSpellTraps side pred b d) :=
  State.Frame.addPending
    (State.Frame.modifyPlayer (fun _ => Player.Le.put _ _ ⟨rfl, fun h => h, List.Sublist.refl _⟩) h)

theorem State.Frame.detach {s t : State} {pred : SetCard → Bool} (h : s.Frame t) :
    s.Frame (t.detach pred) :=
  State.Frame.dropSpellTraps (State.Frame.dropSpellTraps h)

/-- 解放、破坏时按当时的局面判断无效：`State.release` 就是用自己的 `State.auraOff` 的 `State.releaseWith` -/
theorem State.release_eq (s : State) (ids : List Nat) (b : Bool) : s.release ids b = s.releaseWith ids b s.auraOff :=
  rfl

theorem State.Frame.releaseWith {s t : State} {ids : List Nat} {b : Bool} {off : SetCard → Bool} (h : s.Frame t) :
    s.Frame (t.releaseWith ids b off) := by
  unfold State.releaseWith
  exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩)
    (State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h)

theorem State.Frame.release {s t : State} {ids : List Nat} {b : Bool} (h : s.Frame t) :
    s.Frame (t.release ids b) :=
  State.Frame.releaseWith (off := t.auraOff) h

theorem State.Frame.removeMonsters {s t : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    (h : s.Frame t) : s.Frame (t.removeMonsters side pred b g) :=
  State.Frame.detach (State.Frame.dropMonsters (State.Frame.release h))

theorem State.Frame.dropBound {s t : State} {gone : List SetCard} (h : s.Frame t) : s.Frame (t.dropBound gone) :=
  State.Frame.removeMonsters (State.Frame.removeMonsters (State.Frame.removeMonsters (State.Frame.removeMonsters h)))

theorem State.Frame.removeSpellTraps {s t : State} {side : Side} {pred : SetCard → Bool} {b g : Bool}
    (h : s.Frame t) : s.Frame (t.removeSpellTraps side pred b g) :=
  State.Frame.dropBound (State.Frame.dropSpellTraps h)

theorem Player.Le.takeBack {p q : Player} (cs : List Card) (h : p.Le q) : p.Le (q.takeBack cs) :=
  ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩

theorem State.Frame.toHand {s t : State} {side : Side} {ms : List Monster} (h : s.Frame t) :
    s.Frame (t.toHand side ms) :=
  State.Frame.modifyPlayer (fun p => Player.Le.bury _ (Player.Le.takeBack _ (Player.Le.refl p)))
    (State.Frame.modifyPlayer (fun p => Player.Le.bury _ (Player.Le.takeBack _ (Player.Le.refl p))) h)

theorem State.Frame.bounceMonster {s t : State} {side : Side} {m : Monster} (h : s.Frame t) :
    s.Frame (t.bounceMonster side m) :=
  State.Frame.detach (State.Frame.toHand (State.Frame.modifyPlayer
    (fun _ => ⟨rfl, fun h => h, List.Sublist.map _ List.erase_sublist⟩) (State.Frame.release h)))

/-- 召唤无效：召唤的怪兽离场（回到手卡、破坏、除外），框架不变 -/
theorem State.Frame.negateSummon {s t : State} {who : Side} {ids : List Nat} {flip : Bool} {f : MonsterFilter}
    {fate : Fate} (h : s.Frame t) : s.Frame (t.negateSummon who ids flip f fate) := by
  unfold State.negateSummon
  split
  · dsimp only
    split
    · exact State.Frame.bounceMonster h
    · exact h
  · dsimp only
    split
    · exact State.Frame.removeMonsters h
    refine State.Frame.addPending (State.Frame.detach (State.Frame.modifyPlayer
      (fun p => Player.Le.bury _ (Player.Le.refl p)) (State.Frame.modifyPlayer (fun p => ?_) h)))
    refine Player.Le.bury _ ?_
    split
    · exact ⟨rfl, fun h => h, List.Sublist.map _ List.filter_sublist⟩
    · exact Player.Le.bury _ ⟨rfl, fun h => h, List.Sublist.map _ List.filter_sublist⟩

theorem State.Frame.bounceSpellTrap {s t : State} {side : Side} {c : SetCard} (h : s.Frame t) :
    s.Frame (t.bounceSpellTrap side c) := by
  have h1 := State.Frame.modifyPlayer (side := side)
    (f := fun p => { p with spellTraps := p.spellTraps.erase c }.takeBack [c.card])
    (fun p => Player.Le.takeBack (p := p) (q := { p with spellTraps := p.spellTraps.erase c }) _
      ⟨rfl, fun h => h, List.Sublist.refl _⟩) h
  unfold State.bounceSpellTrap
  exact State.Frame.dropBound h1

/-- 复数的卡一起回到手卡（`State.bounceAll`），框架不变 -/
theorem State.Frame.bounceAll {s t : State} {src : Option Source} {xs : List (FieldFilter × Nat)} (h : s.Frame t) :
    s.Frame (t.bounceAll src xs) := by
  have h1 : ∀ (cs : List (Side × SetCard)) (u : State), s.Frame u →
      s.Frame (cs.foldl (fun t (y : Side × SetCard) =>
        t.modifyPlayer y.1 fun p => { p with spellTraps := p.spellTraps.erase y.2 }.takeBack [y.2.card]) u) := by
    intro cs
    induction cs with
    | nil => intro u hu; exact hu
    | cons y cs ih =>
      intro u hu
      exact ih _ (State.Frame.modifyPlayer
        (fun p => Player.Le.takeBack (p := p) (q := { p with spellTraps := p.spellTraps.erase y.2 }) _
          ⟨rfl, fun h => h, List.Sublist.refl _⟩) hu)
  have h2 : ∀ (ys : List (FieldFilter × Nat)) (u : State), s.Frame u →
      s.Frame (ys.foldl (fun u x => t.bounceOf src u x) u) := by
    intro ys
    induction ys with
    | nil => intro u hu; exact hu
    | cons y ys ih =>
      intro u hu
      refine ih _ ?_
      unfold State.bounceOf
      dsimp only
      split
      · exact State.Frame.bounceMonster hu
      · exact State.Frame.bounceMonster hu
      · exact hu
  exact State.Frame.dropBound (h2 _ _ (h1 _ _ h))

theorem State.Frame.bounceSets {s t : State} {side : Side} (h : s.Frame t) : s.Frame (t.bounceSets side) :=
  State.Frame.modifyPlayer
    (fun p => Player.Le.takeBack (p := p) (q := { p with spellTraps := p.spellTraps.filter (·.faceUp) }) _
      ⟨rfl, fun h => h, List.Sublist.refl _⟩) h

theorem State.Frame.updateMonster {s t : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (h : s.Frame t) (hf : ∀ m, (f m).zone = m.zone := by zone_tac) : s.Frame (t.updateMonster side id f) :=
  State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, by rw [map_zone_map_if hf]; exact List.Sublist.refl _⟩) h

theorem State.Frame.updateMonsters {s t : State} {side : Side} {pred : Monster → Bool} {f : Monster → Monster}
    (h : s.Frame t) (hf : ∀ m, (f m).zone = m.zone := by zone_tac) : s.Frame (t.updateMonsters side pred f) :=
  State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, by rw [map_zone_map_pred hf]; exact List.Sublist.refl _⟩) h

/-- 等级变化（`Monster.relevel`）、攻击力另外的上升（`Monster.plus`）不改变怪兽在哪个区域、编号 -/
@[simp] theorem Monster.relevel_zone (m : Monster) (o : Option LvOp) (own : Bool) :
    (m.relevel o own).zone = m.zone := by
  unfold Monster.relevel; split <;> rfl

@[simp] theorem Monster.relevel_id (m : Monster) (o : Option LvOp) (own : Bool) : (m.relevel o own).id = m.id := by
  unfold Monster.relevel; split <;> rfl

@[simp] theorem Monster.plus_zone (m : Monster) (n : Nat) (own : Bool) : (m.plus n own).zone = m.zone := rfl

@[simp] theorem Monster.plus_id (m : Monster) (n : Nat) (own : Bool) : (m.plus n own).id = m.id := rfl

/-- 「攻击力变成……」（`Effect.setStat`）不改变怪兽在哪个区域 -/
theorem State.setMon_zone (s : State) (who side : Side) (z : SetStat) (m : Monster) :
    (s.setMon who side z m).zone = m.zone := by
  have h : ∀ x : Monster, (x.negateIf z.negate).zone = x.zone := fun x => by cases z.negate <;> rfl
  unfold State.setMon
  split
  · dsimp only
    rw [h]
    dsimp only
    rw [Monster.relevel_zone, Monster.plus_zone]
    unfold State.setVals
    dsimp only
    split
    · rfl
    · rfl
    · rfl
    · rfl
    · cases z.atk <;> cases z.dfn <;> rfl
  · rfl

theorem State.setSelf_zone (s : State) (side : Side) (z : SetStat) (m x : Monster) :
    (s.setSelf side z m x).zone = x.zone := by
  unfold State.setSelf
  dsimp only
  split
  · rfl
  · split
    · rw [Monster.relevel_zone]
      repeat' split
      all_goals rfl
    · rfl

/-- 两只怪兽的等级都变成合计（`State.setBoth`），框架不变 -/
theorem State.Frame.setBoth {s : State} {z : SetStat} {t : Nat} {m : Monster} {x : Nat} :
    s.Frame (s.setBoth z t m x) := by
  have hg : ∀ (o : Option LvOp) (own : Bool) (a : Monster), (a.relevel o own).zone = a.zone := fun o own a =>
    Monster.relevel_zone a o own
  unfold State.setBoth
  split
  · split
    · exact State.Frame.updateMonster (State.Frame.updateMonster (State.Frame.updateMonster
        (State.Frame.updateMonster (State.Frame.refl s) (hg _ _)) (hg _ _)) (hg _ _)) (hg _ _)
    · exact State.Frame.refl s
  · exact State.Frame.refl s

theorem State.Frame.applySet {s : State} {who : Side} {z : SetStat} {r : Option Ref} {x : Option Source} :
    s.Frame (s.applySet who z r x) := by
  have h0 := State.Frame.refl s
  have hm := fun side => State.setMon_zone s who side z
  have hx := fun side m => State.setSelf_zone s side z m
  unfold State.applySet
  split
  · rename_i mine opp f _ _
    cases mine <;> cases opp <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact h0
    · exact State.Frame.updateMonsters h0 (hm _)
    · exact State.Frame.updateMonsters h0 (hm _)
    · exact State.Frame.updateMonsters (State.Frame.updateMonsters h0 (hm _)) (hm _)
  · exact State.Frame.updateMonster (State.Frame.updateMonster h0 (hm _)) (hm _)
  · rename_i t x _
    split
    · rename_i side m _
      split
      · exact State.Frame.setBoth
      split
      · dsimp only
        have h1 : s.Frame (if z.copy then s else
            s.updateMonster side t (s.setMon who side { z with own := z.own && t == x })) := by
          split
          · exact h0
          · exact State.Frame.updateMonster h0 (State.setMon_zone s _ _ _)
        split
        · exact State.Frame.updateMonster (State.Frame.updateMonster h1 (hx _ _)) (hx _ _)
        · exact h1
      · exact h0
    · exact h0
  · exact h0

theorem State.Frame.updateFirst {s t : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (h : s.Frame t) (hf : ∀ m, (f m).zone = m.zone := by zone_tac) : s.Frame (t.updateFirst side id f) := by
  unfold State.updateFirst
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, by rw [map_zone_updateAt hf]; exact List.Sublist.refl _⟩) h
  · exact h

/-- 力量解放（`Effect.rouse`）让几只怪兽变成再度召唤的状态（`Monster.wake`），框架不变 -/
theorem State.Frame.rouse {s t : State} {src : Option Source} {who : Side} {ids : List Nat} (h : s.Frame t) :
    s.Frame (ids.foldl (fun u id => u.updateFirst who id fun m => m.wake (m.faceUp && !t.immune src who m)) t) := by
  have h1 : ∀ (g : Monster → Bool) (ids : List Nat) (u : State), s.Frame u →
      s.Frame (ids.foldl (fun u id => u.updateFirst who id fun m => m.wake (g m)) u) := by
    intro g ids
    induction ids with
    | nil => intro u hu; exact hu
    | cons id ids ih => intro u hu; exact ih _ (State.Frame.updateFirst hu fun m => rfl)
  exact h1 _ ids t h

/-- 翻开：怪兽的表示形式改变，反转效果诱发；框架不变 -/
theorem State.Frame.flipTo {s t : State} {side : Side} {id : Nat} {pos : Position}
    (h : s.Frame t) : s.Frame (t.flipTo side id pos) := by
  unfold State.flipTo
  split
  · dsimp only
    split
    · exact State.Frame.addPending (State.Frame.updateMonster h)
    · exact State.Frame.updateMonster h
  · exact h

/-- 改变表示形式（`State.reposAt`、`State.reposAll`）：框架不变 -/
theorem State.Frame.reposAt {s t : State} {p : PosMap} {side : Side} {id : Nat}
    (h : s.Frame t) : s.Frame (t.reposAt p side id) :=
  State.reposAt_induct (fun u => s.Frame u) t p side id h fun _ _ => State.Frame.flipTo h

theorem State.Frame.reposAll {s t : State} {p : PosMap} {side : Side} {hit : Monster → Bool}
    (h : s.Frame t) : s.Frame (t.reposAll p side hit) :=
  State.reposAll_induct (fun u => s.Frame u) t p side h (fun _ _ _ hu _ => State.Frame.flipTo hu) hit

theorem State.Frame.hurt {s t : State} {side : Side} {b : Attack} {n : Nat}
    (h : s.Frame t) : s.Frame (t.hurt side b n) := by
  unfold State.hurt
  split
  · exact h
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h

theorem State.Frame.battleDestroy {s t : State} {side : Side} {id foe : Nat}
    (h : s.Frame t) : s.Frame (t.battleDestroy side id foe) := by
  unfold State.battleDestroy
  split
  · exact h
  · split
    · exact h
    · exact State.Frame.updateMonster h
    · exact State.Frame.removeMonsters (State.Frame.updateMonster h)

/-- 要被战斗破坏的怪兽先留在场上，只记下（`State.battleMark`）：框架不变 -/
theorem State.Frame.battleMark {s t : State} {side : Side} {id foe : Nat}
    (h : s.Frame t) : s.Frame (t.battleMark side id foe) := by
  unfold State.battleMark
  split
  · exact h
  · split
    · exact h
    · exact State.Frame.updateMonster h
    · exact State.Frame.updateMonster h

theorem State.Frame.destroying {s t : State} {kill : Bool} {side : Side} {m foe : Monster}
    (h : s.Frame t) : s.Frame (t.destroying kill side m foe) := by
  unfold State.destroying
  split
  · exact State.Frame.addPending h
  · exact h

theorem State.Frame.dealing {s t : State} {side : Side} {id : Nat} {d : Bool} {n : Nat}
    (h : s.Frame t) : s.Frame (t.dealing side id d n) := by
  unfold State.dealing
  split
  · dsimp only
    split
    · exact h
    · exact State.Frame.addPending h
  · exact h

theorem State.Frame.hurtBy {s t : State} {side : Side} {b : Attack} {n id : Nat} {d : Bool}
    (h : s.Frame t) : s.Frame (t.hurtBy side b n id d) := by
  unfold State.hurtBy
  dsimp only
  split
  · exact State.Frame.dealing (State.Frame.hurt h)
  · exact State.Frame.hurt h

theorem State.Frame.setLeaving {s t : State} {xs : List (Side × Card)} (h : s.Frame t) :
    s.Frame { t with leaving := xs } :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.finishLink {s t : State} {l : Link} (h : s.Frame t) : s.Frame (t.finishLink l) := by
  unfold State.finishLink
  split
  · rename_i c _
    exact State.Frame.addPending (State.Frame.setLeaving
      (State.Frame.modifyPlayer (side := l.who) (f := fun p => { p with grave := p.grave ++ [c] })
        (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h))
  · exact h

theorem State.Frame.skipLink {s t : State} {negated : Bool} {l : Link} (h : s.Frame t) :
    s.Frame (t.skipLink negated l) := by
  unfold State.skipLink
  split
  · rename_i c _
    exact State.Frame.addPending (State.Frame.setLeaving
      (State.Frame.modifyPlayer (side := l.who) (f := fun p =>
        { p with grave := p.grave ++ [c], locked := if negated && c.once then p.locked.erase c.name else p.locked,
                 oaths := if negated then p.oaths.erase c.oath else p.oaths })
        (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h))
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h

theorem State.Frame.setBattle {s t : State} {b : Option Attack} (h : s.Frame t) :
    s.Frame { t with battle := b } :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.setNextId {s t : State} {n : Nat} (h : s.Frame t) :
    s.Frame { t with nextId := n } :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.destroyFaceUp {s t : State} {id : Nat} {src : Option Source} (h : s.Frame t) :
    s.Frame (t.destroyFaceUp id src) :=
  State.Frame.removeMonsters (State.Frame.removeMonsters h)

theorem State.Frame.burnIf {s t : State} {side : Side} {q : Option (CardFilter × Nat)} {cs : List Card}
    (h : s.Frame t) : s.Frame (t.burnIf side q cs) := by
  unfold State.burnIf
  split
  · split
    · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h
    · exact h
  · exact h

/-- 把 `s.Frame (f (g s))` 这样的目标一层层拆开 -/
syntax "frame_tac" : tactic
macro_rules
  | `(tactic| frame_tac) => `(tactic| (
    repeat (first
      | with_reducible exact State.Frame.refl _
      | with_reducible refine State.Frame.modifyPlayer (fun _ => by
          with_unfolding_all first
            | exact ⟨rfl, fun h => h, List.Sublist.refl _⟩
            | exact ⟨rfl, fun _ => rfl, List.Sublist.refl _⟩
            | exact Player.put_le _ _ _) ?_
      | with_reducible refine State.Frame.toGrave ?_
      | with_reducible refine State.Frame.removeMonsters ?_
      | with_reducible refine State.Frame.removeSpellTraps ?_
      | with_reducible refine State.Frame.dropSpellTraps ?_
      | with_reducible refine State.Frame.detach ?_
      | with_reducible refine State.Frame.updateMonster ?_ ?_
      | with_reducible refine State.Frame.updateMonsters ?_ ?_
      | with_reducible refine State.Frame.hurtBy ?_
      | with_reducible refine State.Frame.hurt ?_
      | with_reducible refine State.Frame.battleDestroy ?_
      | with_reducible refine State.Frame.battleMark ?_
      | with_reducible refine State.Frame.destroying ?_
      | with_reducible refine State.Frame.flipTo ?_
      | with_reducible refine State.Frame.reposAt ?_
      | with_reducible refine State.Frame.reposAll ?_
      | with_reducible refine State.Frame.updateFirst ?_ ?_
      | with_reducible refine State.Frame.addPending ?_
      | with_reducible refine State.Frame.missTiming ?_
      | with_reducible refine State.Frame.finishLink ?_
      | with_reducible refine State.Frame.destroyFaceUp ?_
      | with_reducible refine State.Frame.burnIf ?_
      | focus (zone_tac; done))))

/-- 记下离开墓地的卡（`State.noteGrave`）：框架不变 -/
theorem State.Frame.noteGrave {s t : State} {side : Side} {gs : List Nat} (h : s.Frame t) :
    s.Frame (t.noteGrave side gs) :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 墓地的卡一起除外（`State.exile`）：框架不变 -/
theorem State.Frame.exile {s t : State} {side : Side} {xs : List (Nat × Card)} (h : s.Frame t) :
    s.Frame (t.exile side xs) :=
  State.Frame.noteGrave (State.Frame.modifyPlayer (fun _ => ⟨rfl, id, List.Sublist.refl _⟩) h)

/-- 记下离开除外状态的卡（`State.noteBan`）：框架不变 -/
theorem State.Frame.noteBan {s t : State} {side : Side} {gs : List Nat} (h : s.Frame t) :
    s.Frame (t.noteBan side gs) :=
  h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 改变怪兽的函数不改变位置的话，怪兽区的位置不变 -/
theorem map_zone_map {f : Monster → Monster} (l : List Monster) (hf : ∀ m, (f m).zone = m.zone := by zone_tac) :
    (l.map f).map Monster.zone = l.map Monster.zone := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih, hf]

/-- 战斗阶段结束（`State.endBattlePhase`）：哥布林突击部队变成守备表示，进入主要阶段 2 -/
theorem State.Frame.endBattlePhase {s t : State} (h : s.Frame t) : s.Frame t.endBattlePhase := by
  have h1 := State.Frame.modifyPlayer (side := .mine) (f := fun p => { p with monsters := p.monsters.map fun m =>
      if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then ({ m with pos := .defense } : Monster) else m })
    (fun _ => ⟨rfl, fun h => h, by rw [map_zone_map _ (by zone_tac)]; exact List.Sublist.refl _⟩) h
  exact h1.trans ⟨⟨rfl, Or.inr rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 伤害步骤结束（`State.endDamageStep`）：攻击的怪兽记下进入过伤害步骤、长枪龙变成守备表示，框架不变 -/
theorem State.Frame.endDamageStep {s t : State} {b : Attack} (h : s.Frame t) : s.Frame (t.endDamageStep b) :=
  (State.Frame.updateMonster (side := .mine) (id := b.attacker) (f := fun m =>
      { m with battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos })
      h).trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem State.Frame.endAttack {s t : State} {endBattle : Bool} (h : s.Frame t) :
    s.Frame (if endBattle then ({ t with battle := none } : State).endBattlePhase else { t with battle := none }) := by
  have h1 : s.Frame ({ t with battle := none } : State) :=
    h.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩
  cases endBattle
  · exact h1
  · exact State.Frame.endBattlePhase h1

/-- 素材离场之后召唤一只怪兽：放得下的话，框架不变 -/
theorem State.Frame.addMonster {s t : State} {who : Side} {m : Monster} {n : Nat} {os : List Monster}
    {link extra : Bool} (h : s.Frame t) (hok : placeOk who (t.player who).monsters os link extra m.zone = true) :
    s.Frame { t.modifyPlayer who (fun p => { p with monsters := p.monsters ++ [m] }) with nextId := n } := by
  refine h.trans ?_
  cases who
  · exact ⟨⟨rfl, Or.inl rfl, rfl, id, fun hf => fits_append_of_placeOk hok hf, id⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨rfl, Or.inl rfl, rfl, id, id, fun hf => fits_append_of_placeOk hok hf⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 特殊召唤（记下这回合特殊召唤过）：和 `State.Frame.addMonster` 一样 -/
theorem State.Frame.addSpecial {how : SpHow} {s t : State} {who : Side} {m : Monster} {n : Nat} {os : List Monster}
    {link extra : Bool} (h : s.Frame t) (hok : placeOk who (t.player who).monsters os link extra m.zone = true) :
    s.Frame { t.modifyPlayer who (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with nextId := n } := by
  refine h.trans ?_
  cases who
  · exact ⟨⟨rfl, Or.inl rfl, rfl, id, fun hf => fits_append_of_placeOk hok hf, id⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨rfl, Or.inl rfl, rfl, id, id, fun hf => fits_append_of_placeOk hok hf⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 得到对方场上的怪兽的控制权（自己的怪兽区放得下）：框架不变 -/
theorem State.Frame.takeMonster {s : State} {who : Side} {m : Monster} {z : Zone} {os : List Monster}
    (hok : placeOk who (s.player who).monsters os m.spec.isLink false z = true) :
    s.Frame (s.takeMonster who m z) := by
  have h1 : s.Frame (s.modifyPlayer who.other fun p => { p with monsters := p.monsters.filter (·.id != m.id) }) :=
    State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.map _ (List.filter_sublist)⟩) (State.Frame.refl s)
  unfold State.takeMonster
  cases who
  · exact h1.trans ⟨⟨rfl, Or.inl rfl, rfl, id, fun hf => fits_append_of_placeOk (m := m.taken z) hok hf, id⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · exact h1.trans ⟨⟨rfl, Or.inl rfl, rfl, id, id, fun hf => fits_append_of_placeOk (m := m.taken z) hok hf⟩,
      rfl, rfl, rfl, rfl, rfl⟩

theorem Take.mark_zone (h : Take) (to old : Side) (n : Option Nat) (m : Monster) :
    (h.mark to old n m).zone = m.zone := by
  unfold Take.mark
  split <;> rfl

theorem Monster.tidy_zone (m : Monster) : m.tidy.zone = m.zone := by
  unfold Monster.tidy
  split <;> rfl

theorem State.loosen_zone (s : State) (side : Side) (m : Monster) : (s.loosen side m).zone = m.zone := by
  unfold State.loosen
  dsimp only
  split
  · exact Monster.tidy_zone _
  · rfl

/-- 控制权转移（`State.handOver`）：移到放得下的位置，或者离场，框架不变 -/
theorem State.Frame.handOver {s t : State} {to : Side} {id : Nat} {z : Option Zone} {w : Bool} (h : s.Frame t) :
    s.Frame (t.handOver to id z w) := by
  refine h.trans ?_
  unfold State.handOver
  split
  · split
    · exact State.Frame.refl _
    · split
      · rename_i z' hz
        exact State.Frame.takeMonster (List.find?_some (p := t.roomFor to _) hz)
      · split
        · exact State.Frame.refl _
        · exact State.Frame.removeMonsters (State.Frame.updateMonster (State.Frame.refl _))
  · exact State.Frame.refl _

theorem State.Frame.handAll {to : Side} {f : Monster → Monster} {w : Bool} (hf : ∀ m, (f m).zone = m.zone)
    (ids : List Nat) : ∀ {s t : State}, s.Frame t → s.Frame (t.handAll to f ids w) := by
  induction ids with
  | nil => exact fun h => h
  | cons id ids ih => exact fun h => ih (State.Frame.updateMonster (State.Frame.handOver h) hf)

/-- 恢复控制权（`State.regrip`）：框架不变 -/
theorem State.Frame.regrip {s t : State} {w : Bool} (h : s.Frame t) : s.Frame (t.regrip w) := by
  unfold State.regrip
  split
  · exact h
  · exact State.Frame.handAll Monster.tidy_zone _ (State.Frame.handAll Monster.tidy_zone _
      (State.Frame.updateMonsters (State.Frame.updateMonsters h (State.loosen_zone _ _)) (State.loosen_zone _ _)))

/-- 交换控制权（`State.swapMonsters`）：各自放得下才换，框架不变 -/
theorem State.Frame.swapMonsters {s : State} {m n : Monster} {z w : Zone} {b : Bool} {x : Option Source} :
    s.Frame (s.swapMonsters m z n w b x) := by
  unfold State.swapMonsters
  split
  · exact State.Frame.refl s
  · split
    · rename_i z' w' hz hw
      have h1 := List.find?_some hz
      have h2 := List.find?_some hw
      refine State.Frame.updateMonster (State.Frame.updateMonster ?_ (fun _ => rfl)) (fun _ => rfl)
      refine ⟨⟨rfl, Or.inl rfl, rfl, id, fun hf => ?_, fun hf => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
      · have h3 := fits_append_of_placeOk (m := n.taken w') h2
          (fits_of_sublist (List.Sublist.map _ List.filter_sublist) hf)
        refine fits_of_sublist ?_ h3
        show (((s.me.monsters ++ [n.taken w']).filter (·.id != m.id)).map Monster.zone).Sublist _
        rw [List.filter_append]
        exact List.Sublist.map _ (List.Sublist.append (List.Sublist.refl _) List.filter_sublist)
      · exact fits_append_of_placeOk (m := m.taken z') h1
          (fits_of_sublist (List.Sublist.map _ List.filter_sublist) hf)
    · exact State.Frame.refl s

theorem State.Frame.swapPair {s : State} {a b : Nat} {z w : Zone} {up stuck : Bool} {x : Option Source} :
    s.Frame (s.swapPair a z b w up stuck x) := by
  unfold State.swapPair
  repeat' split
  all_goals first
    | exact State.Frame.refl s
    | exact State.Frame.swapMonsters

/-- 全部换到对方那边之后都在主要怪兽区 -/
theorem crossed_zone {ms : List Monster} {m : Monster} (h : m ∈ crossed ms) : m.zone.isEmz = false := by
  obtain ⟨⟨m', i⟩, -, rfl⟩ := List.mem_map.1 h
  show (if m'.spec.isLink then Zone.col i else Zone.main).isEmz = false
  split <;> rfl

theorem crossed_length (ms : List Monster) : (crossed ms).length = ms.length := by
  simp [crossed]

theorem crossed_fits {ms : List Monster} (h : ms.length ≤ maxMonsters) :
    mainCount (crossed ms) ≤ maxMonsters ∧ emzCount (crossed ms) ≤ 1 := by
  have h1 : emzCount (crossed ms) = 0 := by
    unfold emzCount
    rw [List.countP_eq_zero]
    intro z hz
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    simp [crossed_zone hm]
  have h2 : mainCount (crossed ms) ≤ ms.length := by
    unfold mainCount
    refine Nat.le_trans List.countP_le_length ?_
    rw [List.length_map, crossed_length]
    exact Nat.le_refl _
  omega

/-- 双方的怪兽全部交换（`State.swapAll`）：数量相同、最多 5 只，框架不变 -/
theorem State.Frame.swapAll {s : State} {x : Option Source} : s.Frame (s.swapAll x) := by
  unfold State.swapAll
  split
  · rename_i h
    simp only [Bool.and_eq_true, State.swapAllOk, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩ := h
    exact ⟨⟨rfl, Or.inl rfl, rfl, id, fun _ => crossed_fits (h1 ▸ h2), fun _ => crossed_fits h2⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · exact State.Frame.refl s

/-- 全部回到持有者（`State.returnAll`）：框架不变 -/
theorem State.Frame.returnAll {s : State} {x : Option Source} : s.Frame (s.returnAll x) := by
  unfold State.returnAll
  exact State.Frame.handAll (fun _ => rfl) _ (State.Frame.handAll (fun _ => rfl) _
    (State.Frame.updateMonsters (State.Frame.updateMonsters (State.Frame.refl s) (fun _ => rfl)) (fun _ => rfl)))

theorem State.Frame.grab {s t : State} {who : Side} {a : Option Nat} {n : Nat} {x : Source} (h : s.Frame t) :
    s.Frame (t.grab who a n x) := by
  unfold State.grab
  split
  · split
    · exact h
    · exact State.Frame.updateMonster h (fun _ => rfl)
  · exact h

theorem mainCount_append' (ms ns : List Monster) : mainCount (ms ++ ns) = mainCount ms + mainCount ns := by
  simp [mainCount, List.countP_append]

theorem emzCount_append' (ms ns : List Monster) : emzCount (ms ++ ns) = emzCount ms + emzCount ns := by
  simp [emzCount, List.countP_append]

/-- 衍生物都放在主要怪兽区（`.main`） -/
theorem mainCount_tokens (t : TokenSpec) (k : Nat) (f : Bool) (l : List Nat) :
    mainCount (l.map fun i => t.monster (k + i) f) = l.length ∧
      emzCount (l.map fun i => t.monster (k + i) f) = 0 := by
  unfold mainCount emzCount
  simp [TokenSpec.monster, Zone.isEmz]

theorem fits_append_tokens {ms : List Monster} {t : TokenSpec} {k n : Nat} {f : Bool}
    (hn : mainCount ms + n ≤ maxMonsters) (hf : mainCount ms ≤ maxMonsters ∧ emzCount ms ≤ 1) :
    mainCount (ms ++ (List.range n).map fun i => t.monster (k + i) f) ≤ maxMonsters ∧
      emzCount (ms ++ (List.range n).map fun i => t.monster (k + i) f) ≤ 1 := by
  obtain ⟨h1, h2⟩ := mainCount_tokens t k f (List.range n)
  rw [List.length_range] at h1
  rw [mainCount_append', emzCount_append', h1, h2]
  omega

/-- 特殊召唤衍生物（那一方的主要怪兽区放得下）：框架不变 -/
theorem State.Frame.addTokens {s : State} {who side : Side} {t : TokenSpec} {n : Nat}
    (hok : mainCount (s.player side).monsters + n ≤ maxMonsters) : s.Frame (s.addTokens who side t n) := by
  unfold State.addTokens
  cases side <;> cases who <;>
    exact ⟨⟨rfl, Or.inl rfl, rfl, id, fun hf => by first | exact fits_append_tokens hok hf | exact hf,
      fun hf => by first | exact fits_append_tokens hok hf | exact hf⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 衍生物的效果的发动条件和结算条件：那一方的主要怪兽区放得下 -/
theorem State.tokensOk_room {s : State} {who : Side} {t : TokenSpec} {n : Nat} {opp : Bool}
    (h : s.tokensOk who t n opp = true) :
    mainCount (s.player (if opp then who.other else who)).monsters + n ≤ maxMonsters := by
  simp only [State.tokensOk, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- 死者苏生：放得下的话才特殊召唤 -/
theorem State.Frame.reborn {how : SpHow} {s : State} {who side : Side} {i : Nat} {m : Monster} {os : List Monster}
    {link extra : Bool} (hok : placeOk who (s.player who).monsters os link extra m.zone = true) :
    s.Frame { (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).modifyPlayer who
      (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with nextId := s.nextId + 1 } := by
  have h1 : s.Frame (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }) := by
    frame_tac
  exact State.Frame.addSpecial (os := os) (link := link) (extra := extra) h1
    (by cases side <;> cases who <;> exact hok)

/-- 从除外状态特殊召唤（`Effect.reborn` 的 `pile`）：和 `State.Frame.reborn` 一样 -/
theorem State.Frame.rebornBan {how : SpHow} {s : State} {who side : Side} {i : Nat} {m : Monster}
    {os : List Monster} {link extra : Bool} (hok : placeOk who (s.player who).monsters os link extra m.zone = true) :
    s.Frame { (s.modifyPlayer side fun p => { p with banished := p.banished.eraseIdx i }).modifyPlayer who
      (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] })
      with nextId := s.nextId + 1 } := by
  have h1 : s.Frame (s.modifyPlayer side fun p => { p with banished := p.banished.eraseIdx i }) := by
    frame_tac
  exact State.Frame.addSpecial (os := os) (link := link) (extra := extra) h1
    (by cases side <;> cases who <;> exact hok)

/-- 从卡组、手卡特殊召唤：只有主要怪兽区有空位时才特殊召唤 -/
theorem State.Frame.summonCard {s : State} {who : Side} {g : Player → Player} {m : Monster}
    (hlt : mainCount (s.player who).monsters < maxMonsters) (hz : m.zone.isEmz = false)
    (hg : ∀ p, (g p).monsters = p.monsters ++ [m] ∧ (g p).normalSummoned = p.normalSummoned ∧
      (g p).cannotAttack = p.cannotAttack) :
    s.Frame { s.modifyPlayer who g with nextId := s.nextId + 1 } := by
  cases who
  · refine ⟨⟨rfl, Or.inl rfl, (hg s.me).2.1, fun h => ?_, fun hf => ?_, id⟩, rfl, rfl, rfl, rfl, rfl⟩
    · show (g s.me).cannotAttack = true
      rw [(hg s.me).2.2]
      exact h
    show mainCount (g s.me).monsters ≤ maxMonsters ∧ emzCount (g s.me).monsters ≤ 1
    rw [(hg _).1]
    exact fits_append_main hz hlt hf
  · refine ⟨⟨rfl, Or.inl rfl, rfl, id, id, fun hf => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    show mainCount (g s.opp).monsters ≤ maxMonsters ∧ emzCount (g s.opp).monsters ≤ 1
    rw [(hg _).1]
    exact fits_append_main hz hlt hf

/-- 任意数量特殊召唤上场的怪兽都在主要怪兽区 -/
theorem swarmMonsters_zone (w : Swarm) (id : Nat) (cds : List (Card × Bool)) :
    mainCount (swarmMonsters w id cds) = (swarmMonsters w id cds).length ∧ emzCount (swarmMonsters w id cds) = 0 := by
  induction cds generalizing id with
  | nil => simp [swarmMonsters, mainCount, emzCount]
  | cons x rest ih =>
    obtain ⟨c, d⟩ := x
    simp only [swarmMonsters]
    split
    · obtain ⟨h1, h2⟩ := ih (id + 1)
      simp only [mainCount, emzCount] at h1 h2 ⊢
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.countP_cons, h1, List.length_cons]; rfl
      · rw [List.map_cons, List.countP_cons, h2]; rfl
    · exact ih id

/-- 任意数量特殊召唤的结算条件：特殊召唤的只数不超过主要怪兽区的空位 -/
theorem State.swarmOk_room {s : State} {who : Side} {w : Swarm} {ps : List (Nat × Bool)}
    (h : s.swarmOk who w ps = true) : mainCount (s.player who).monsters + ps.length ≤ maxMonsters := by
  simp only [State.swarmOk, Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

/-- 任意数量特殊召唤（选法合法的话）：框架不变 -/
theorem State.Frame.swarmIn {s : State} {who : Side} {w : Swarm} {ps : List (Nat × Bool)}
    (hok : s.swarmOk who w ps = true) : s.Frame (s.swarmIn who w ps) := by
  have hroom := State.swarmOk_room hok
  unfold State.swarmIn
  dsimp only
  have hl := swarmMonsters_length w s.nextId
    ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd))
  have hz := swarmMonsters_zone w s.nextId
    ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd))
  have hzl := List.length_zip (l₁ := pickIdxs (ps.map Prod.fst) (w.src (s.player who))) (l₂ := ps.map Prod.snd)
  generalize swarmMonsters w s.nextId _ = ms at hl hz ⊢
  rw [hzl, List.length_map] at hl
  have hfit : ∀ ns : List Monster, mainCount ns + ps.length ≤ maxMonsters →
      mainCount ns ≤ maxMonsters ∧ emzCount ns ≤ 1 →
      mainCount (ns ++ ms) ≤ maxMonsters ∧ emzCount (ns ++ ms) ≤ 1 := by
    intro ns h1 h2
    rw [mainCount_append', emzCount_append', hz.1, hz.2]
    omega
  refine State.Frame.addPending ?_
  cases who <;> cases hf : w.fromHand <;>
    exact ⟨⟨rfl, Or.inl rfl, rfl, id, fun h => by first | exact hfit _ hroom h | exact h,
      fun h => by first | exact hfit _ hroom h | exact h⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- 检索：卡从卡组（或者墓地）加入手卡（可能加上「这回合不能发动同名卡」的限制） -/
theorem State.Frame.search {s : State} {who : Side} {f : Player → Player}
    (hf : ∀ p, (f p).monsters = p.monsters ∧ (f p).normalSummoned = p.normalSummoned ∧
      (f p).cannotAttack = p.cannotAttack) :
    s.Frame (s.modifyPlayer who f) :=
  State.Frame.modifyPlayer (fun p => ⟨(hf p).2.1, fun h => (hf p).2.2 ▸ h, by rw [(hf p).1]; exact List.Sublist.refl _⟩)
    (State.Frame.refl s)

/-- 编号严格递增、都在范围里的话，去掉的正好是 `ts.length` 个 -/
theorem length_dropIdxs_of {α : Type} {l : List α} {ts : List Nat} (hinc : strictlyIncreasing ts = true)
    (hall : ts.all (· < l.length) = true) : (dropIdxs ts l).length = l.length - ts.length := by
  have h1 := length_pickIdxs l ts 0 hinc fun t ht => ⟨Nat.zero_le _, by simpa using List.all_eq_true.1 hall t ht⟩
  have h2 := length_pickIdxs_add_dropIdxs ts l 0
  omega

/-- 不用素材从额外卡组特殊召唤合法的话，放得下 -/
theorem State.callOk_room {s : State} {who : Side} {f : CardFilter} {fus : Bool} {i : Nat} {z : Zone}
    (hok : s.callOk who f fus i z = true) :
    placeOk who (s.player who).monsters (s.player who.other).monsters false true z = true := by
  unfold State.callOk at hok
  split at hok
  · split at hok
    · simp only [Bool.and_eq_true] at hok
      exact hok.1.2
    · contradiction
  · contradiction

/-- 融合召唤合法的话，场上的素材离场之后放得下 -/
theorem State.fusionOk_room {s : State} {who : Side} {f : CardFilter} {h : Bool} {i : Nat} {hs fs : List Nat}
    {z : Zone} (hok : s.fusionOk who f h i hs fs z = true) :
    placeOk who (dropIdxs fs (s.player who).monsters) (s.player who.other).monsters false true z = true := by
  unfold State.fusionOk at hok
  dsimp only at hok
  split at hok
  · split at hok
    · split at hok
      · simp only [Bool.and_eq_true] at hok
        exact hok.1.1.2
      · contradiction
    · contradiction
  · contradiction

/-- 仪式召唤合法的话，场上的素材离场之后主要怪兽区放得下 -/
theorem State.ritualOk_room {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {hs fs : List Nat}
    (hok : s.ritualOk who f e i hs fs = true) :
    placeOk who (dropIdxs fs (s.player who).monsters) (s.player who.other).monsters false false .main = true := by
  unfold State.ritualOk at hok
  dsimp only at hok
  split at hok
  · split at hok
    · simp only [Bool.and_eq_true] at hok
      exact hok.1.1.1.2
    · contradiction
  · contradiction

/-- 把怪兽送去墓地（`State.sendOff`）不改变框架 -/
theorem State.sendOff_frame (s : State) (who : Side) (h : Send) (id : Nat) (x : Option Source) :
    s.Frame (s.sendOff who h id x) := by
  unfold State.sendOff
  dsimp only
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩)
      (State.Frame.removeMonsters (State.Frame.removeMonsters (State.Frame.refl s)))
  · exact State.Frame.removeMonsters (State.Frame.removeMonsters (State.Frame.refl s))

theorem State.sendMonster_frame (s : State) (who : Side) (h : Send) (r : Option Ref) (x : Option Source) :
    s.Frame (s.resolve who (.sendMonster h) r x) := by
  have hg : ∀ (g : Grow) (m : Monster), (m.grown g g.n).zone = m.zone := fun g m => by
    unfold Monster.grown
    dsimp only
    split <;> rfl
  unfold State.resolve
  split <;> try contradiction
  · exact State.sendOff_frame _ _ _ _ _
  · split
    · split
      · exact (State.Frame.updateMonster (State.Frame.updateMonster (State.Frame.refl s) (hg _)) (hg _)).trans
          (State.sendOff_frame _ _ _ _ _)
      · exact State.Frame.refl s
    · exact State.Frame.refl s
  · exact State.Frame.refl s

set_option maxHeartbeats 1000000 in
/-- 效果结算不改变框架 -/
theorem State.resolve_frame (s : State) (who : Side) (e : Effect) (r : Option Ref) (src : Option Source) :
    s.Frame (s.resolve who e r src) := by
  cases e with
  | destroyMonsters a b f burn g =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> split <;> frame_tac
  | destroySpellTraps a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> frame_tac
  | sweep w => simp only [State.resolve]; split <;> frame_tac
  | grow g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.monster =>
      have hf : ∀ m : Monster,
          (if m.faceUp then Monster.exempted who g.immune (m.grown g (s.growBy who g)) else m).zone = m.zone := by
        intro m
        split
        · rw [Monster.exempted_zone]; unfold Monster.grown; dsimp only; split <;> rfl
        · rfl
      exact State.Frame.updateMonster (State.Frame.updateMonster (State.Frame.refl s) hf) hf
    all_goals frame_tac
  | raise q =>
    have hf : ∀ (k : Nat) (m : Monster), (Monster.raisedBy who q k m).zone = m.zone := fun k m => by
      unfold Monster.raisedBy
      rw [Monster.exempted_zone]
      dsimp only
      rw [Monster.negateIf_zone]
      unfold Monster.raised; dsimp only; split <;> rfl
    simp only [State.resolve]
    split <;> split
    · exact State.Frame.updateMonsters (State.Frame.updateMonsters (State.Frame.refl s) (hf _)) (hf _)
    · exact State.Frame.updateMonsters (State.Frame.refl s) (hf _)
    · exact State.Frame.updateMonsters (State.Frame.refl s) (hf _)
    · exact State.Frame.refl s
  | setStat z => exact State.Frame.applySet
  | bounceSets a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true]
    · exact State.Frame.refl s
    · exact State.Frame.bounceSets (State.Frame.refl s)
    · exact State.Frame.bounceSets (State.Frame.refl s)
    · exact State.Frame.bounceSets (State.Frame.bounceSets (State.Frame.refl s))
  | positions a b p =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> frame_tac
  | massRemoval a b n burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> (try split) <;> frame_tac
  | summonCard fd f pos =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    · split
      · cases fromDeck <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> (try frame_tac) <;>
          rename_i hok <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hok <;>
          exact State.Frame.summonCard hok.2 (by rw [Monster.negateIf_zone]; rfl) (fun p => ⟨rfl, rfl, rfl⟩)
      · frame_tac
    · split
      · split
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          refine State.Frame.addPending (State.Frame.noteGrave ?_)
          exact State.Frame.summonCard hok.2 (by rw [Monster.negateIf_zone]; rfl) (fun p => ⟨rfl, rfl, rfl⟩)
        · frame_tac
      · frame_tac
  | search f lock g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    · split
      · exact State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩)
      · frame_tac
    · split
      · split
        · exact State.Frame.noteGrave (State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩))
        · frame_tac
      · frame_tac
  | dump f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · exact State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩)
    · frame_tac
  | recover f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    -- 从墓地（`noteGrave`）和从除外状态（`noteBan`）一样
    all_goals
      split
      · split
        · split
          · first
            | exact State.Frame.noteGrave (State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩))
            | exact State.Frame.noteBan (State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩))
          · frame_tac
        · frame_tac
      · frame_tac
  | banishGraves f n b =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.graves => exact State.Frame.exile (State.Frame.exile (State.Frame.refl s))
    all_goals frame_tac
  | banishGrave f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    split
    · split
      · split
        · exact State.Frame.noteGrave (State.Frame.modifyPlayer (fun _ => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s))
        · frame_tac
      · frame_tac
    · frame_tac
  | reborn own f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    all_goals
      split
      · split
        · split
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            first
            | exact State.Frame.addPending (State.Frame.noteGrave
                (State.Frame.reborn (by rw [Monster.negateIf_zone]; exact hok.1.2)))
            | exact State.Frame.addPending (State.Frame.noteBan
                (State.Frame.rebornBan (by rw [Monster.negateIf_zone]; exact hok.1.2)))
          · frame_tac
        · frame_tac
      · frame_tac
  | negateAttack endBattle reward =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · split
      · cases reward <;> simp only <;> frame_tac <;> exact State.Frame.endAttack (State.Frame.refl _)
      · frame_tac
    · frame_tac
  | noBattleDamage =>
    simp only [State.resolve]
    split
    · exact State.Frame.setBattle (State.Frame.refl _)
    · frame_tac
  | shieldDraw n =>
    simp only [State.resolve]
    frame_tac
    split
    · exact State.Frame.setBattle (State.Frame.refl _)
    · frame_tac
  | zeroAttacker =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    split
    · split
      · exact State.Frame.setBattle (State.Frame.refl _)
      · frame_tac
    · frame_tac
  | removeAttacker banish burn =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · frame_tac
    · split <;> (try split) <;> frame_tac
      split <;> frame_tac
  | destroySummoned k b a =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> frame_tac
  | swap f g up stuck | swapSelf | cede a loose stuck =>
    cases r with
    | none => exact State.Frame.refl _
    | some x =>
      cases x with
      | swap a z b w => exact State.Frame.swapPair
      | _ => exact State.Frame.refl _
  | swapAll => simp only [State.resolve]; exact State.Frame.swapAll
  | returnAll => simp only [State.resolve]; exact State.Frame.returnAll
  | direct =>
    cases r with
    | none => exact State.Frame.refl _
    | some x =>
      cases x with
      | monster id =>
        have h : ∀ m : Monster, (if m.faceUp then { m with direct := true } else m).zone = m.zone := fun m => by
          split <;> rfl
        simp only [State.resolve]
        exact State.Frame.updateMonster (State.Frame.updateMonster (State.Frame.refl _) h) h
      | _ => exact State.Frame.refl _
  | ward to w =>
    cases to with
    | field f => simp only [State.resolve]; frame_tac
    | now f => simp only [State.resolve]; frame_tac
    | one f turn =>
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> cases turn <;>
        simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> frame_tac
  | fusion f h =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨i, hs, fs, d⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · rename_i hok
      split
      · split
        · have hr := State.fusionOk_room hok
          refine State.Frame.addPending <| State.Frame.addSpecial (os := (s.player who.other).monsters)
            (link := false) (extra := true)
            (State.Frame.missTiming (State.Frame.detach (State.Frame.toGrave (State.Frame.releaseWith
            (State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.map _ (dropIdxs_sublist _ _ _)⟩) (State.Frame.refl s)))))) ?_
          cases who <;> exact hr
        · frame_tac
      · frame_tac
    · frame_tac
  | fromExtra f how lim =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨i, hs, fs, d, z⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · rename_i hok
      split
      · split
        · have hr := State.callOk_room hok
          refine State.Frame.addPending <| State.Frame.addSpecial (os := (s.player who.other).monsters)
            (link := false) (extra := true)
            (State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)) ?_
          cases who <;> exact hr
        · frame_tac
      · frame_tac
    · frame_tac
  | ritual f e =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | ⟨fi, fhs, ffs, fdd, fz⟩ |
        ⟨i, hs, fs, d⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · rename_i hok
      split
      · split
        · have hr := State.ritualOk_room hok
          refine State.Frame.addPending <| State.Frame.addSpecial (os := (s.player who.other).monsters) (link := false) (extra := false)
            (State.Frame.missTiming (State.Frame.detach (State.Frame.toGrave (State.Frame.releaseWith
            (State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.map _ (dropIdxs_sublist _ _ _)⟩) (State.Frame.refl s)))))) ?_
          cases who <;> exact hr
        · frame_tac
      · frame_tac
    · frame_tac
  | refill =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c, z⟩ | ⟨n, w, mo⟩ | ⟨fd, c, d⟩ | ⟨i, hs, fs, d, z⟩ | ⟨i, c, d⟩ |
        ⟨gs, us⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · exact State.Frame.noteGrave (State.Frame.modifyPlayer (fun _ => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s))
    · frame_tac
  | control f nd =>
    cases r with
    | none => simp only [State.resolve]; exact State.Frame.refl _
    | some x =>
      cases x with
      | take id z =>
        simp only [State.resolve]
        generalize (if (nd.how == .give) = true then who else who.other) = old
        split
        · split
          · exact State.Frame.updateMonster (State.Frame.handOver (State.Frame.refl _)) (Take.mark_zone _ _ _ _)
          · exact State.Frame.refl _
        · exact State.Frame.refl _
      | _ => simp only [State.resolve]; exact State.Frame.refl _
  | controlAll f =>
    simp only [State.resolve]
    exact State.Frame.handAll (Take.mark_zone _ _ _ _) _ (State.Frame.refl _)
  | giveSelf =>
    cases r with
    | none => simp only [State.resolve]; exact State.Frame.refl _
    | some x =>
      cases x with
      | monster id =>
        simp only [State.resolve]
        split
        · exact State.Frame.updateMonster (State.Frame.handOver (State.Frame.refl _)) (Take.mark_zone _ _ _ _)
        · exact State.Frame.refl _
      | _ => simp only [State.resolve]; exact State.Frame.refl _
  | bounce f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    all_goals split <;> first
      | with_reducible exact State.Frame.bounceMonster (State.Frame.refl s)
      | with_reducible exact State.Frame.bounceSpellTrap (State.Frame.refl s)
      | with_reducible exact State.Frame.refl s
  | tokens t n opp =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> first
        | exact State.Frame.refl s
        | (rename_i hok; exact State.Frame.addTokens (State.tokensOk_room hok))
  | negateSummon f fate =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try frame_tac
    all_goals split <;> first
      | exact State.Frame.negateSummon (State.Frame.refl s)
      | exact State.Frame.refl s
  | drawDiscard n m =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> frame_tac
  | foeDump f need =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try frame_tac
    split
    · exact State.Frame.search (fun p => ⟨rfl, rfl, rfl⟩)
    · frame_tac
  | foeDiscard =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> (try split) <;> frame_tac
  | foeReset n => simp only [State.resolve]; split <;> frame_tac
  | dealt d gs =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> frame_tac
  | draws mine opp gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> frame_tac
  | tally n t gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> frame_tac
  | destroyCard f b n =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      (try split) <;> frame_tac
  | lost st gain =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> frame_tac
  | sendMonster h => exact State.sendMonster_frame s who h r src
  | swarm w =>
    have h0 :
        s.Frame ((s.modifyPlayer who.other fun x => x.damage (s.takes who.other w.burn)).modifyPlayer who
          fun x => x.heal w.heal) := by
      frame_tac
    rcases r with _ | ⟨x⟩
    · exact h0
    cases x <;> simp only [State.resolve] <;> try exact h0
    split
    · rename_i hok
      exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩)
        (h0.trans (State.Frame.swarmIn hok))
    · exact h0
  | bounceCards fs u =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact State.Frame.refl s | exact State.Frame.bounceAll (State.Frame.refl s)
  | relief z =>
    simp only [State.resolve]
    split <;> split <;> frame_tac <;> exact fun m => Monster.relieved_zone m z
  | jam fs hold =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try exact State.Frame.refl s
    split
    · split <;> frame_tac
    · frame_tac
  | halfHurt f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try exact State.Frame.refl s
    split
    · split <;> frame_tac
    · frame_tac
  | rouse =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      first | exact State.Frame.refl s | exact State.Frame.rouse (State.Frame.refl s)
  | _ =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      frame_tac

/-- 对象不受影响（`State.fizzle`）也不改变这些 -/
theorem State.fizzle_frame (s : State) (who : Side) (e : Effect) (r : Option Ref) : s.Frame (s.fizzle who e r) := by
  unfold State.fizzle
  split
  · split
    · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) (State.Frame.refl s)
    · exact State.Frame.refl s
  · exact State.Frame.refl s

theorem State.resolveOn_frame (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source) :
    s.Frame (s.resolveOn who e r x) := by
  unfold State.resolveOn
  split
  · exact State.fizzle_frame s who e r
  · exact State.resolve_frame s who e r x

theorem State.Frame.place {s t : State} {who : Side} {c : Card} {src a : Option Nat} {js : List Nat}
    (h : s.Frame t) : s.Frame (t.place who c src a js) := by
  unfold State.place
  dsimp only
  have h1 : s.Frame (if c.kind.isField = true then
      t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else t) := by
    split
    · exact State.Frame.dropSpellTraps h
    · exact h
  generalize (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else t) = t' at h1
  exact State.Frame.setNextId (State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h1)

/-- 魔法·陷阱卡处理完之后对方不受伤害（`State.spareFoe`）也不改变这些 -/
theorem State.Frame.spareFoe {s t : State} {who : Side} {c : Option Card} (h : s.Frame t) :
    s.Frame (t.spareFoe who c) := by
  unfold State.spareFoe
  split
  · exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) h
  · exact h

theorem State.Frame.settle {s t u : State} {l : Link} (h : s.Frame t) : s.Frame (t.settle u l) := by
  unfold State.settle
  split
  · split
    · split
      · split
        · exact State.Frame.grab (State.Frame.place h)
        · exact State.Frame.place h
      · exact State.Frame.finishLink h
    · exact State.Frame.finishLink h
  · exact h

theorem State.Frame.settleOff {s t : State} {l : Link} (h : s.Frame t) : s.Frame (t.settleOff l) := by
  unfold State.settleOff
  split
  · split
    · exact State.Frame.place h
    · exact State.Frame.finishLink h
  · exact h

theorem State.resolveBody_frame (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    s.Frame (s.resolveBody neg pos l).1 := by
  unfold State.resolveBody
  split
  · exact State.Frame.skipLink (State.Frame.refl _)
  split
  · exact State.Frame.settleOff (State.Frame.refl _)
  · split
    · exact ((State.Frame.lift s l).trans (State.resolveOn_frame _ _ _ _ _)).trans (State.Frame.unlift _ _ _)
    · split
      · refine State.Frame.finishLink ?_
        split
        · refine State.Frame.destroyFaceUp ?_
          split
          · frame_tac
          · exact State.Frame.refl _
        · split
          · frame_tac
          · exact State.Frame.refl _
      · refine State.Frame.finishLink ?_
        split
        · exact State.Frame.destroyFaceUp (State.Frame.refl _)
        · exact State.Frame.refl _
      · exact State.Frame.settle ((State.Frame.spareFoe
          ((State.Frame.lift s l).trans (State.resolveOn_frame _ _ _ _ _))).trans (State.Frame.unlift _ _ _))

/-- 停止攻击（`State.stopAttack`）：框架不变 -/
theorem State.Frame.stopAttack {s t : State} (h : s.Frame t) : s.Frame t.stopAttack := by
  unfold State.stopAttack
  split
  · split
    · exact State.Frame.setBattle h
    · exact h
  · exact h

/-- 「离场的场合除外」的卡除外（`Player.outcast`）不改变怪兽区 -/
theorem Player.outcast_monsters (p : Player) : p.outcast.monsters = p.monsters := by
  unfold Player.outcast
  split <;> rfl

theorem Player.outcast_spellTraps (p : Player) : p.outcast.spellTraps = p.spellTraps := by
  unfold Player.outcast
  split <;> rfl

theorem Player.outcast_le (p : Player) : p.Le p.outcast := by
  unfold Player.outcast
  split
  · exact Player.Le.refl p
  · exact ⟨rfl, id, List.Sublist.refl _⟩

theorem State.Frame.outcast {s t : State} (h : s.Frame t) : s.Frame t.outcast :=
  State.Frame.modifyPlayer Player.outcast_le (State.Frame.modifyPlayer Player.outcast_le h)

/-- 把自己特殊召唤（`State.riseUp`）：放得下才召唤，框架不变 -/
theorem State.riseUp_frame (s : State) (who : Side) (x : Riser) : s.Frame (s.riseUp who x) := by
  unfold State.riseUp
  split
  · rename_i j spec _ _
    split
    · rename_i hok
      simp only [State.canRise, Bool.and_eq_true] at hok
      dsimp only
      refine State.Frame.addPending (State.Frame.noteGrave (State.Frame.addSpecial (how := .effect)
        (os := (s.player who.other).monsters) (link := false) (extra := false)
        (State.Frame.modifyPlayer (fun p => ?_) (State.Frame.refl s)) ?_))
      · unfold Player.release
        split <;> exact ⟨rfl, id, List.Sublist.refl _⟩
      · have h : ((s.modifyPlayer who (·.release x j)).player who).monsters = (s.player who).monsters := by
          cases who <;> simp only [State.modifyPlayer, State.player, Player.release] <;> split <;> rfl
        rw [h]
        exact hok.2
    · exact State.Frame.refl s
  · exact State.Frame.refl s

theorem State.riseOff_frame (s : State) (who : Side) (x : Riser) : s.Frame (s.riseOff who x) := by
  unfold State.riseOff
  split
  · exact State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)
  · exact State.Frame.refl s

theorem State.riseBody_frame (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser) :
    s.Frame (s.riseBody neg pos l x).1 := by
  unfold State.riseBody
  split
  · exact State.Frame.refl s
  · split
    · exact State.riseOff_frame s l.who x
    · dsimp only
      refine State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.refl _⟩) ?_
      split
      · split
        · exact State.Frame.refl s
        · exact (State.resolveBody_frame s neg pos l).trans (State.riseUp_frame _ _ _)
      · split
        · exact (State.riseUp_frame s l.who x).trans (State.resolveBody_frame _ _ _ _)
        · exact State.Frame.refl s

theorem State.linkBody_frame (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    s.Frame (s.linkBody neg pos l).1 := by
  unfold State.linkBody
  split
  · exact State.riseBody_frame s neg pos l _
  · exact State.resolveBody_frame s neg pos l

theorem State.resolveLink_frame (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    s.Frame (s.resolveLink neg pos l).1 :=
  State.Frame.stopAttack <| State.Frame.regrip <| State.Frame.addPending
    ((State.Frame.missTiming (State.Frame.refl s)).trans (State.linkBody_frame _ _ _ _))

theorem State.fight_frame (s : State) (b : Attack) (a d : Monster) : s.Frame (s.fight b a d) := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;> frame_tac

theorem State.damageCalc_frame (s : State) (b : Attack) : s.Frame (s.damageCalc b) := by
  unfold State.damageCalc
  split
  · split
    · frame_tac
    · split
      · exact State.fight_frame _ _ _ _
      · exact State.Frame.refl _
  · exact State.Frame.refl _

/-- 要被战斗破坏的怪兽先留在场上的伤害计算（`State.fightHeld`、`State.strike`）：框架不变 -/
theorem State.fightHeld_frame (s : State) (b : Attack) (a d : Monster) : s.Frame (s.fightHeld b a d) := by
  unfold State.fightHeld
  split <;> dsimp only <;> (repeat' split) <;> frame_tac

theorem State.strike_frame (s : State) (b : Attack) : s.Frame (s.strike b) := by
  unfold State.strike
  refine State.Frame.setBattle ?_
  split
  · split
    · frame_tac
    · exact State.fightHeld_frame _ _ _ _
    · exact State.Frame.refl _
  · exact State.Frame.refl _

/-- 要被战斗破坏的怪兽开始被战斗破坏（`State.fall`）：框架不变 -/
theorem State.fall_frame (s : State) : s.Frame s.fall :=
  State.Frame.updateMonsters (State.Frame.updateMonsters (State.Frame.refl s))

/-- 伤害计算后诱发的效果处理完之后的战斗破坏（`State.battleBreak`）：框架不变 -/
theorem State.battleBreak_frame (s : State) (b : Attack) : s.Frame (s.battleBreak b) := by
  have h1 : ∀ (t : State) (side : Side) (pred : Monster → Bool) (k : Bool),
      s.Frame t → s.Frame (if k then t.removeMonsters side pred else t) := by
    intro t side pred k h
    split
    · exact State.Frame.removeMonsters h
    · exact h
  unfold State.battleBreak
  dsimp only
  split
  · exact State.Frame.destroying (State.Frame.destroying (h1 _ _ _ _ (h1 _ _ _ _ (State.Frame.refl s))))
  · exact h1 _ _ _ _ (h1 _ _ _ _ (State.Frame.refl s))

/-- 伤害步骤结束（`State.concludes`）：框架不变 -/
theorem State.Frame.concludes {s t : State} {b : Attack} {a d : Option Monster} (h : s.Frame t) :
    s.Frame (t.concludes b a d) := by
  have h1 : s.Frame (t.endDamageStep b) := State.Frame.endDamageStep h
  unfold State.concludes
  dsimp only
  split
  · exact h1
  · exact State.Frame.addPending (State.Frame.setBattle h1)

/-! ## 每一步保持什么 -/

theorem State.Keeps.ctrl {s t : State} (h : s.Keeps t) (b : Option Attack) (w : Option Event)
    (c : List Link) (p : Side) (n : Nat) :
    s.Keeps { t with battle := b, window := w, chain := c, priority := p, passes := n } :=
  h.trans ⟨rfl, Or.inl rfl, rfl, fun h => h, fun h => h, fun h => h⟩

/-- 只改变控制信息（窗口、连锁、优先权、待处理的诱发效果……）的操作 -/
theorem State.Keeps.of_eq {s t : State} (h1 : t.firstTurn = s.firstTurn) (h2 : t.phase = s.phase)
    (h3 : t.me = s.me) (h4 : t.opp = s.opp) : s.Keeps t :=
  ⟨h1, Or.inl h2, by rw [h3], fun h => by rw [h3]; exact h, fun h => by rw [h3]; exact h,
    fun h => by rw [h4]; exact h⟩

/-- 伤害步骤开始时：只改变控制信息 -/
theorem State.battleStart_keeps (s : State) (b : Attack) : s.Keeps (s.battleStart b) := by
  unfold State.battleStart State.toDamageCalc
  dsimp only
  split <;> exact State.Keeps.of_eq rfl rfl rfl rfl

/-- 战斗之后打开窗口（`State.afterBattle`）：只改变控制信息 -/
theorem State.afterBattle_keeps (s : State) (lost : List Lost) : s.Keeps (s.afterBattle lost) := by
  unfold State.afterBattle
  split
  · exact State.Keeps.of_eq rfl rfl rfl rfl
  · split
    · exact State.Keeps.of_eq rfl rfl rfl rfl
    · exact State.Keeps.refl _

theorem State.afterChain_keeps (s : State) : s.Keeps s.afterChain := by
  unfold State.afterChain
  split
  · exact State.Keeps.of_eq rfl rfl rfl rfl
  · split
    · exact State.Keeps.refl _
    · rename_i b _
      split
      · exact State.Keeps.of_eq rfl rfl rfl rfl
      · split
        · split
          · exact State.battleStart_keeps s _
          · exact State.Keeps.of_eq rfl rfl rfl rfl
        · split
          · exact State.Keeps.of_eq rfl rfl rfl rfl
          · exact (State.Frame.endDamageStep (State.Frame.refl s)).toKeeps
        · dsimp only
          split
          · exact (State.strike_frame s b).toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl)
          · exact (State.Frame.concludes (State.damageCalc_frame s b)).toKeeps.trans (State.afterBattle_keeps _ _)
        · exact (State.Frame.concludes ((State.fall_frame s).trans (State.battleBreak_frame _ b))).toKeeps.trans
            (State.afterBattle_keeps _ _)
        · exact State.Keeps.of_eq rfl rfl rfl rfl

/-- 只改了怪兽以外的东西（召唤成功的标记、特殊召唤的记录……）：保持 -/
theorem State.Keeps.of_monsters {s t : State} (h1 : t.firstTurn = s.firstTurn) (h2 : t.phase = s.phase)
    (h3 : t.me.normalSummoned = s.me.normalSummoned) (h4 : t.me.cannotAttack = s.me.cannotAttack)
    (h5 : t.me.monsters = s.me.monsters) (h6 : t.opp.monsters = s.opp.monsters) : s.Keeps t :=
  ⟨h1, Or.inl h2, h3, fun h => by rw [h4]; exact h, fun h => by unfold Player.Fits; rw [h5]; exact h,
    fun h => by unfold Player.Fits; rw [h6]; exact h⟩

/-- 召唤之际的窗口关上：召唤成功的话打开召唤成功的窗口，都被无效的话和连锁结算完一样 -/
theorem State.finishSummon_keeps (s : State) (ids : List Nat) (kind : SumKind) (later fires : List Pend) :
    s.Keeps (s.finishSummon ids kind later fires) := by
  cases kind with
  | normal | again =>
    simp only [State.finishSummon]
    split
    · exact (State.Frame.addPending (State.Frame.refl s)).toKeeps.trans (State.afterChain_keeps _)
    · exact State.Keeps.of_monsters rfl rfl rfl rfl rfl rfl
  | flip =>
    simp only [State.finishSummon]
    split
    · exact (State.Frame.addPending (State.Frame.refl s)).toKeeps.trans (State.afterChain_keeps _)
    · exact State.Keeps.of_monsters rfl rfl rfl rfl rfl rfl
  | special sps =>
    simp only [State.finishSummon]
    split
    · refine State.Keeps.trans (State.Keeps.of_eq ?_ ?_ ?_ ?_)
        ((State.Frame.addPending (State.Frame.refl _)).toKeeps.trans (State.afterChain_keeps _)) <;> rfl
    · exact State.Keeps.of_monsters rfl rfl rfl rfl rfl rfl

theorem State.resolveFrom_cons (s : State) (neg : List Nat) (l : Link) (ls : List Link) :
    s.resolveFrom neg (l :: ls) =
      if s.needsChoice neg ls.length l then { s with chain := l :: ls, resolving := some neg }
      else ({ s with chain := l :: ls }.resolveLink neg ls.length l).1.resolveFrom
        ({ s with chain := l :: ls }.resolveLink neg ls.length l).2 ls := rfl

theorem State.resolveFrom_keeps (ls : List Link) :
    ∀ (s : State) (neg : List Nat), s.Keeps (s.resolveFrom neg ls) := by
  induction ls with
  | nil =>
    intro s neg
    simp only [State.resolveFrom]
    split
    · exact State.Keeps.trans
        (t := { s with chain := [], window := none, priority := .mine, passes := 0, resolving := none, graveOut := [],
                       banOut := [], leaving := [], noTrapChain := false })
        (State.Keeps.of_eq rfl rfl rfl rfl) (State.finishSummon_keeps _ _ _ _ _)
    · exact State.Keeps.trans
        (t := { s with chain := [], window := none, priority := .mine, passes := 0, resolving := none, graveOut := [],
                       banOut := [], leaving := [], noTrapChain := false })
        (State.Keeps.of_eq rfl rfl rfl rfl) (State.afterChain_keeps _)
  | cons l ls ih =>
    intro s neg
    rw [State.resolveFrom_cons]
    split
    · exact State.Keeps.of_eq rfl rfl rfl rfl
    · exact State.Keeps.trans (s := s) (t := { s with chain := l :: ls }) (State.Keeps.of_eq rfl rfl rfl rfl)
        ((State.resolveLink_frame { s with chain := l :: ls } neg ls.length l).toKeeps.trans (ih _ _))

/-- 记下「连击」怪兽（`State.markCombo`）只动自己的怪兽的记号：格子不变 -/
theorem State.markCombo_keeps (s : State) : s.Keeps s.markCombo := by
  unfold State.markCombo
  split
  · exact ⟨rfl, Or.inl rfl, rfl, id, fun h => Player.Fits.map _ (fun m => by (repeat' split) <;> rfl) rfl h, id⟩
  · exact State.Keeps.of_eq rfl rfl rfl rfl

theorem State.closeWindow_keeps (s : State) : s.Keeps s.closeWindow :=
  (State.markCombo_keeps s).trans (State.resolveFrom_keeps _ _ _)

theorem State.goOn_keeps (s : State) (neg : List Nat) (l : Link) (ls : List Link) : s.Keeps (s.goOn neg l ls) := by
  unfold State.goOn
  split
  · exact State.Keeps.of_eq rfl rfl rfl rfl
  · exact (State.resolveLink_frame _ _ _ _).toKeeps.trans (State.resolveFrom_keeps _ _ _)

theorem State.chooseStep_keeps {s x : State} {neg : List Nat} {t : Option Target}
    (h : s.chooseStep neg t = some x) : s.Keeps x := by
  unfold State.chooseStep at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact State.goOn_keeps _ _ _ _
    · contradiction
  · contradiction

theorem State.pass_keeps {s x : State} (h : s.pass = some x) : s.Keeps x := by
  unfold State.pass at h
  split at h
  · contradiction
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact (State.Keeps.refl s).ctrl _ _ _ _ _
    · simp only [Option.some.injEq] at h
      subst h
      exact State.closeWindow_keeps s

/-- 支付代价不改变怪兽区（丢弃的是手卡） -/
theorem Cost.pay_frame (c : Cost) (d : List Nat) (p : Player) :
    (c.pay d p).normalSummoned = p.normalSummoned ∧ (c.pay d p).cannotAttack = p.cannotAttack ∧
      (c.pay d p).monsters = p.monsters := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem Cost.pay_le (c : Cost) (d : List Nat) (p : Player) : p.Le (c.pay d p) := by
  obtain ⟨h1, h2, h3⟩ := Cost.pay_frame c d p
  exact ⟨h1, fun h => h2 ▸ h, h3 ▸ List.Sublist.refl _⟩

/-- 支付代价不改变被限制的卡名 -/
theorem Cost.pay_locked (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).locked = p.locked := by
  cases c <;> rfl

/-- 支付代价不改变记下的誓约 -/
theorem Cost.pay_oaths (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).oaths = p.oaths := by
  cases c <;> rfl

/-- 发动的卡离开原来的位置不改变记下的誓约 -/
theorem Player.leave_oaths (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).oaths = p.oaths := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

/-- 发动的卡离开原来的位置不改变被限制的卡名 -/
theorem Player.leave_locked (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).locked = p.locked := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

/-- 发动的卡离开原来的位置不改变怪兽区 -/
theorem Player.leave_frame (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).normalSummoned = p.normalSummoned ∧
      (p.leave fromHand i c).cannotAttack = p.cannotAttack ∧ (p.leave fromHand i c).monsters = p.monsters := by
  unfold Player.leave
  cases fromHand
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    split <;> simp

theorem Player.payFor_le (p : Player) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) :
    p.Le (p.payFor fromHand i c d) := by
  obtain ⟨h1, h2, h3⟩ := Cost.pay_frame c.kind.cost d (p.leave fromHand i c)
  obtain ⟨l1, l2, l3⟩ := Player.leave_frame p fromHand i c
  unfold Player.payFor
  refine ⟨h1.trans l1, fun h => by rw [Player.swear_cannotAttack, Player.lockName_cannotAttack, h2, l2]; exact h,
    by rw [Player.swear_monsters, Player.lockName_monsters, h3, l3]; exact List.Sublist.refl _⟩

@[simp] theorem Player.put_monsters (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).monsters = p.monsters := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.put_normalSummoned (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).normalSummoned = p.normalSummoned := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.put_cannotAttack (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).cannotAttack = p.cannotAttack := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.put_spellTraps (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).spellTraps = p.spellTraps := by
  unfold Player.put; split <;> rfl

@[simp] theorem Player.bury_monsters (p : Player) (cs : List Card) : (p.bury cs).monsters = p.monsters := rfl
@[simp] theorem Player.bury_normalSummoned (p : Player) (cs : List Card) :
    (p.bury cs).normalSummoned = p.normalSummoned := rfl
@[simp] theorem Player.bury_cannotAttack (p : Player) (cs : List Card) : (p.bury cs).cannotAttack = p.cannotAttack := rfl
@[simp] theorem Player.bury_spellTraps (p : Player) (cs : List Card) : (p.bury cs).spellTraps = p.spellTraps := rfl
@[simp] theorem Player.bury_extraUp (p : Player) (cs : List Card) : (p.bury cs).extraUp = p.extraUp := rfl
@[simp] theorem Player.bury_grave (p : Player) (cs : List Card) : (p.bury cs).grave = p.grave ++ cs := rfl
@[simp] theorem Player.bury_oaths (p : Player) (cs : List Card) : (p.bury cs).oaths = p.oaths := rfl

/-- 解放的选择合法时，正好解放 `ts.length` 只怪兽，剩下 `怪兽数 - ts.length` 只；只数不超过 `tributesFor level`，
算作的数量合计（`tributeTotal`）不少于它 -/
theorem State.tributeOk_lengths {s : State} {c : Card} {level : Nat} {ts : List Nat}
    (h : s.tributeOk c level ts = true) :
    (pickIdxs ts s.me.monsters).length = ts.length ∧
      (dropIdxs ts s.me.monsters).length + ts.length = s.me.monsters.length ∧
      mainCount (dropIdxs ts s.me.monsters) < maxMonsters ∧
      ts.length ≤ tributesFor level ∧ tributesFor level ≤ tributeTotal c (pickIdxs ts s.me.monsters) := by
  simp only [State.tributeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hinc, hall⟩, hlen⟩, htot⟩, hroom⟩, -⟩ := h
  have hp := length_pickIdxs s.me.monsters ts 0 hinc (fun t ht => ⟨Nat.zero_le _, by
    have := hall t ht
    omega⟩)
  have hs := length_pickIdxs_add_dropIdxs ts s.me.monsters 0
  exact ⟨hp, by omega, hroom, hlen, htot⟩

/-- 通常召唤、盖放的解放合法（`State.summonOk`）时：正好解放 `ts.length` 只怪兽，剩下 `怪兽数 - ts.length` 只，
只数不超过 `tributesFor L`；算作的数量合计不少于它，或者是不用解放的通常召唤（`State.freeSummonOk`；炮手龙也能盖放），
或者是解放 1 只就行的上级召唤（`State.oneTributeOk`） -/
theorem State.summonOk_lengths {s : State} {c : Card} {spec : MonsterSpec} {pos : Position} {ts : List Nat}
    (h : s.summonOk c spec pos ts = true) :
    (pickIdxs ts s.me.monsters).length = ts.length ∧
      (dropIdxs ts s.me.monsters).length + ts.length = s.me.monsters.length ∧
      mainCount (dropIdxs ts s.me.monsters) < maxMonsters ∧ ts.length ≤ tributesFor spec.level ∧
      (tributesFor spec.level ≤ tributeTotal c (pickIdxs ts s.me.monsters) ∨
        ((pos == .attack || spec.freeSet) = true ∧ ts = [] ∧ s.freeSummonOk spec = true) ∨
        s.oneTributeOk spec pos ts = true) := by
  have hb := State.summonOk_basic h
  simp only [State.summonOk, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := State.tributeOk_lengths h
    exact ⟨h1, h2, h3, h4, Or.inl h5⟩
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hp, rfl⟩, hf⟩ := h
    have hroom : mainCount s.me.monsters < maxMonsters := by
      unfold State.freeSummonOk at hf
      split at hf
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.2
      · contradiction
    refine ⟨by rw [pickIdxs_nil]; rfl, by rw [dropIdxs_nil]; rfl, by rw [dropIdxs_nil]; exact hroom, Nat.zero_le _,
      Or.inr (Or.inl ⟨hp, rfl, hf⟩)⟩
  · obtain ⟨hinc, hall, hle⟩ := hb
    obtain ⟨t, m, rfl, -, -, -, hroom, -⟩ := State.oneTributeOk_iff.1 h
    have hp := length_pickIdxs s.me.monsters [t] 0 hinc (fun x hx => ⟨Nat.zero_le _, by
      have hx' : x < s.me.monsters.length := by simpa using List.all_eq_true.1 hall x hx
      omega⟩)
    have hs := length_pickIdxs_add_dropIdxs [t] s.me.monsters 0
    exact ⟨hp, by omega, hroom, hle, Or.inr (Or.inr h)⟩

/-- 通常召唤和盖放的结果 -/
theorem State.normalSummon_facts {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    x.firstTurn = s.firstTurn ∧ x.phase = s.phase ∧ s.me.normalSummoned = false ∧
      x.me.normalSummoned = true ∧ x.me.cannotAttack = s.me.cannotAttack ∧
      (s.me.Fits → x.me.Fits) ∧ x.opp.monsters = s.opp.monsters := by
  unfold State.normalSummon at h
  split at h
  · rename_i hmain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmain
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | trap _ _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · rename_i hok
          have hl := State.summonOk_lengths (Bool.and_eq_true_iff.1 hok).2
          simp only [Option.some.injEq] at h
          subst h
          split <;> (try split) <;> refine ⟨rfl, rfl, hmain.1.1.2, rfl, rfl, fun hf => ?_, rfl⟩ <;>
            simp only [State.summonSuccess, State.openWindow, State.openTriggers, State.addPending, State.missTiming,
              State.toGrave, State.detach, State.dropSpellTraps, State.releaseWith, State.modifyPlayer, Side.other,
              Player.put_monsters] <;>
            exact fits_append_main rfl hl.2.2.1 (fits_of_sublist (List.Sublist.map _ (dropIdxs_sublist _ _ _)) hf)
        · contradiction
  · contradiction

/-- 支付起动效果的代价（用掉「1 回合 1 次」、解放）不改变框架 -/
theorem State.payCost_frame (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {why : Gone} (hu : ∀ m, (use m).zone = m.zone := by zone_tac) : s.Frame (s.payCost who i use ts why) := by
  unfold State.payCost
  refine State.Frame.detach (State.Frame.toGrave (State.Frame.releaseWith (State.Frame.modifyPlayer
    (fun p => ⟨rfl, fun h => h, ?_⟩) (State.Frame.modifyPlayer (fun p => ⟨rfl, fun h => h, ?_⟩) (State.Frame.refl s)))))
  · exact List.Sublist.map _ (dropIdxs_sublist _ _ _)
  · show (List.map Monster.zone (updateAt use p.monsters i)).Sublist _
    rw [map_zone_updateAt hu]
    exact List.Sublist.refl _

/-- 取除超量素材不改变框架（超量怪兽还在原来的位置，素材去墓地） -/
theorem State.detachMats_frame (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    s.Frame (s.detachMats who i ds) := by
  unfold State.detachMats
  split
  · refine State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.refl _⟩)
      (State.Frame.modifyPlayer (fun p => ⟨rfl, id, ?_⟩) (State.Frame.refl s))
    show (List.map Monster.zone (updateAt (Monster.dropMats ds) p.monsters i)).Sublist _
    rw [map_zone_updateAt (f := Monster.dropMats ds) (fun _ => rfl)]
    exact List.Sublist.refl _
  · exact State.Frame.refl s

theorem State.spend_frame (s : State) (side : Side) (n : Nat) : s.Frame (s.modifyPlayer side (·.spend n)) :=
  State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩) (State.Frame.refl s)

theorem State.payIgn_frame (s : State) (i : Nat) (g : IgnAbility) (ts : List Nat) :
    s.Frame (s.payIgn i g ts) := by
  unfold State.payIgn
  exact State.Frame.modifyPlayer (fun _ => ⟨rfl, fun h => h, List.Sublist.refl _⟩)
    (((State.Frame.modifyPlayer (side := .mine) (Cost.pay_le g.cost.handCost ts) (State.spend_frame s .mine _)).trans
      (State.detachMats_frame _ .mine i _)).trans (State.payCost_frame _ .mine i g.use _))

theorem State.payQuick_frame (s : State) (who : Side) (i : Nat) (q : QuickAbility) (ds : List Nat) :
    s.Frame (s.payQuick who i q ds) :=
  ((State.spend_frame s who _).trans (State.detachMats_frame _ who i ds)).trans (State.payCost_frame _ who i q.use _)

/-- 作为代价解放怪兽、把场上的卡送去墓地（`State.payTributes`）不改变框架 -/
theorem State.payTributes_frame (s : State) (who : Side) (c : Cost) (d : List Nat) :
    s.Frame (s.payTributes who c d) := by
  cases c with
  | tribute n f a b => exact State.payCost_frame s who 0 id d (fun _ => rfl)
  | sendST n f u m => exact State.Frame.removeSpellTraps (State.Frame.refl s)
  | _ => exact State.Frame.refl s

theorem State.Frame.trans' {s t u : State} (h2 : t.Frame u) (h1 : s.Frame t) : s.Frame u := h1.trans h2

theorem State.activateFrom_keeps {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} (h : s.activateFrom fromHand i t d = some x) : s.Keeps x := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · unfold State.activateCard at h
    split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Option.some.injEq] at h
            subst h
            unfold State.pushLink
            exact (State.payTributes_frame _ _ _ _ |>.trans' (State.Frame.modifyPlayer
              (fun p => Player.payFor_le p _ _ _ _) (State.Frame.refl s))).toKeeps.trans
              ⟨rfl, Or.inl rfl, rfl, fun h => h, fun h => h, fun h => h⟩
      · contradiction

/-- 支付代价不改变用过的效果的记录 -/
theorem State.payCost_used (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {why : Gone} : (s.payCost who i use ts why).used = s.used := by
  cases who <;> rfl

theorem State.detachMats_used (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    (s.detachMats who i ds).used = s.used := by
  unfold State.detachMats
  split <;> cases who <;> rfl

theorem State.detachMats_pending (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    (s.detachMats who i ds).pending = s.pending := by
  unfold State.detachMats
  split <;> cases who <;> rfl

/-- **起动效果的发动**：只能在主要阶段、开放状态下进行；之后打开响应窗口，对方先得到优先权，
没有待处理的诱发效果；连锁上加了一环咒文速度 1 的效果（它是怪兽的效果，和诱发效果一样记成 `trig`） -/
theorem State.ignite_spec {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    s.Keeps x ∧ s.isMain = true ∧ s.isOpen = true ∧ x.pending = [] ∧ x.window = some .activation ∧
      x.priority = .opp ∧ x.resolving = s.resolving ∧
      ∃ l, x.chain = l :: s.chain ∧ l.speed = 1 ∧ l.trig.isSome = true ∧ l.who = .mine ∧
        ∀ p ∈ l.after, p.misses = false := by
  unfold State.ignite at h
  split at h
  · split at h
    · rename_i g _
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            have hf := State.payIgn_frame s i g ts
            generalize s.payIgn i g ts = s3 at hf ⊢
            exact ⟨hf.toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl), hok.1.1.1.1.1.1.1.1.1,
              hok.1.1.1.1.1.1.1.1.2, rfl, rfl, rfl, hf.resolving, _, by rw [hf.chain], rfl, rfl, rfl,
              fun p hp => by simpa using (List.mem_filter.1 hp).2⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **诱发即时效果的发动**：有优先权的一方（开放状态下只有回合玩家）在咒文速度 2 以下的连锁上发动，
之后有响应窗口，另一方得到优先权，没有待处理的诱发效果；连锁上加了一环咒文速度 2 的怪兽效果
（作为代价解放的这张卡诱发的效果放在这一环上，没有会错过时点的） -/
theorem State.quickEffect_spec {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    s.Keeps x ∧ (s.window.isSome = true ∨ s.priority = .mine) ∧ s.topSpeed ≤ 2 ∧ x.pending = [] ∧
      x.window = some (s.window.getD .activation) ∧ x.priority = s.priority.other ∧ x.passes = 0 ∧
      x.resolving = s.resolving ∧
      ∃ l, x.chain = l :: s.chain ∧ l.speed = 2 ∧ l.trig = none ∧ l.who = s.priority ∧ l.card = none ∧
        ∀ p ∈ l.after, p.misses = false := by
  unfold State.quickEffect at h
  dsimp only at h
  split at h
  · rename_i m _
    split at h
    · rename_i q _
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            have hf := State.payQuick_frame s s.priority i q ds
            exact ⟨hf.toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl), hok.1.1.1.1.1.1.1.1.1,
              hok.1.1.1.2, rfl, rfl, rfl, rfl, hf.resolving, _, by rw [hf.chain], rfl, rfl, rfl,
              rfl, fun p hp => by simpa using (List.mem_filter.1 hp).2⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-! ## 墓地发动的效果 -/

/-- 墓地的效果的代价：这张卡除外，另外的代价是丢弃手卡之类，都不动怪兽区 -/
theorem Player.fromGrave_le (p : Player) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat) :
    p.Le (g.cost.pay d (p.fromGrave i c)) :=
  Cost.pay_le g.cost d (p.fromGrave i c) |> fun h => ⟨h.normalSummoned, h.cannotAttack, h.monsters⟩

theorem State.gravePaid_frame (s : State) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat) :
    s.Frame (s.gravePaid i c g d) :=
  State.Frame.modifyPlayer (fun p => Player.fromGrave_le p i c g d) (State.Frame.refl s)

/-- **发动墓地的效果**（`Action.activateGrave`）：有响应窗口时，或者自己在开放状态下才能发动；
之后对方得到优先权，窗口开着，没有待处理的诱发效果；连锁上加了一环发动的卡不在场上（`card` 是 `none`）、
不是诱发效果的一环，它下面的各环记着的墓地的卡的位置跟着变（`Link.leaveGrave`）。
速度 1 的（主要阶段发动的）只能在开放状态下发动，所以只能是连锁 1 -/
theorem State.activateGrave_spec {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) :
    s.Keeps x ∧ (s.window.isSome = true ∨ s.priority = .mine) ∧ x.pending = [] ∧
      x.window = some (s.window.getD .activation) ∧ x.priority = s.priority.other ∧ x.passes = 0 ∧
      x.resolving = s.resolving ∧
      ∃ l, x.chain = l :: s.chain.map (Link.leaveGrave s.priority i) ∧ s.topSpeed ≤ l.speed ∧
        (l.speed = 1 → s.window = none) ∧ 1 ≤ l.speed ∧ l.trig = none ∧ l.who = s.priority ∧ l.card = none ∧
        ∀ p ∈ l.after, p.misses = false := by
  unfold State.activateGrave at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i c _
    split at h
    · contradiction
    · rename_i g _
      split at h
      · rename_i hok
        simp only [State.graveOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        split at h
        · contradiction
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            have hf := State.gravePaid_frame s i c g d
            refine ⟨hf.toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl), hok.1.1.1.1.1.1.1.1.1.1, rfl, rfl, rfl,
              rfl, hf.resolving, _, rfl, hok.1.1.1.1.1.1.1.2, fun h1 => ?_, ?_, rfl, rfl, rfl,
              fun p hp => by simpa using (List.mem_filter.1 hp).2⟩
            · have htr : g.trigger = .main := by
                simp only [GraveFx.speed] at h1
                split at h1
                · rename_i h2
                  simpa using h2
                · contradiction
              have h3 := hok.1.1.1.1.1.1.1.1.2.1
              rw [htr] at h3
              simp only [State.triggerOk, Bool.and_eq_true, State.isOpen, Option.isNone_iff_eq_none] at h3
              exact h3.1.2
            · simp only [GraveFx.speed]
              split <;> omega
          · contradiction
      · contradiction

theorem State.activateGrave_keeps {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) : s.Keeps x :=
  (State.activateGrave_spec h).1

/-! ## 把自己特殊召唤的效果 -/

theorem Player.risePaid_le (p : Player) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) :
    p.Le (p.risePaid g i c r d) := by
  have h := Cost.pay_le r.cost d ((p.without g i).spend r.units)
  have h2 : p.Le ((p.without g i).spend r.units) := by cases g <;> exact ⟨rfl, id, List.Sublist.refl _⟩
  have h3 : (r.cost.pay d ((p.without g i).spend r.units)).Le (p.risePaid g i c r d) := by
    cases g <;> exact ⟨rfl, id, List.Sublist.refl _⟩
  exact ⟨h3.normalSummoned.trans (h.normalSummoned.trans h2.normalSummoned),
    fun hc => h3.cannotAttack (h.cannotAttack (h2.cannotAttack hc)),
    h3.monsters.trans (h.monsters.trans h2.monsters)⟩

/-- **发动把自己特殊召唤的效果**（`Action.rise`）：只能在自己的主要阶段、开放状态下发动；之后打开响应窗口，对方先得到
优先权，没有待处理的诱发效果；连锁上加了一环咒文速度 1 的怪兽的效果，它记着要特殊召唤的卡（`Link.rise`） -/
theorem State.rise_spec {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.rise g i t d = some x) :
    s.Keeps x ∧ s.isMain = true ∧ s.isOpen = true ∧ x.pending = [] ∧ x.window = some .activation ∧
      x.priority = .opp ∧ x.passes = 0 ∧ x.resolving = s.resolving ∧
      ∃ l, x.chain = l :: s.chain ∧ l.speed = 1 ∧ l.trig = none ∧ l.who = .mine ∧ l.card = none ∧
        l.spellFx = false ∧ l.rise.isSome = true ∧ ∀ p ∈ l.after, p.misses = false := by
  unfold State.rise at h
  split at h
  · contradiction
  · rename_i c _
    split at h
    · split at h
      · contradiction
      · rename_i r _
        split at h
        · rename_i hok
          simp only [State.riseOk, Bool.and_eq_true] at hok
          dsimp only at h
          split at h
          · contradiction
          · split at h
            · simp only [Option.some.injEq] at h
              subst h
              have hf : s.Frame (s.modifyPlayer .mine (·.risePaid g i c r d)) :=
                State.Frame.modifyPlayer (fun p => Player.risePaid_le p g i c r d) (State.Frame.refl s)
              exact ⟨hf.toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl), hok.1.1.1.1.1.1.1.1.1.1,
                hok.1.1.1.1.1.1.1.1.1.2, rfl, rfl, rfl, rfl, hf.resolving, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                fun p hp => by simpa using (List.mem_filter.1 hp).2⟩
            · contradiction
        · contradiction
    · contradiction

/-- **同调、超量、连接召唤之后的局面**：只能在主要阶段；素材离场（框架不变）之后放得下（`placeOk`），
把召唤的怪兽放进去，素材诱发的效果（`ps`：`ExtraKind.matFires`）和它自己诱发的效果排进队列，打开响应窗口 -/
theorem State.extraSummon_post {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) :
    s.isMain = true ∧ ∃ (t : State) (m : Monster) (how : SpHow) (b : Bool) (ps : List Pend), s.Frame t ∧
      (∃ os link, placeOk .mine t.me.monsters os link true m.zone = true) ∧
      x = if b then s.beginSummon ({ t.modifyPlayer .mine (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with
            nextId := s.nextId + 1 } : State) [s.nextId] (.special [⟨m.toCard, how⟩])
            (ps ++ m.fires .mine (.specialSummon how))
        else (({ t.modifyPlayer .mine (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with
            nextId := s.nextId + 1 } : State).addPending
            (ps ++ m.fires .mine (.specialSummon how))).openWindow (.special s.nextId) := by
  unfold State.extraSummon at h
  split at h
  · rename_i hmain
    split at h
    · split at h
      · split at h
        · dsimp only at h
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            obtain ⟨⟨-, hroom⟩, -⟩ := hok
            have h1 : s.Frame (s.modifyPlayer .mine fun p =>
                { p with extra := p.extra.eraseIdx i, monsters := dropIdxs ts p.monsters }) :=
              State.Frame.modifyPlayer (fun p => ⟨rfl, id, List.Sublist.map _ (dropIdxs_sublist _ _ _)⟩) (State.Frame.refl s)
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨hmain, _, _, _, _, _, ?_, ?_, rfl⟩
            · split
              · exact State.Frame.detach (State.Frame.releaseWith h1)
              · exact State.Frame.missTiming (State.Frame.detach (State.Frame.toGrave (State.Frame.releaseWith h1)))
            · split <;> exact ⟨_, _, hroom⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 召唤的最后：打开召唤之际的窗口（只改了召唤成功的标记、特殊召唤的记录），或者召唤成功（`y`） -/
theorem State.Keeps.endSummon {s t y s0 : State} {b : Bool} {ids : List Nat} {kind : SumKind} {fires : List Pend}
    (h : s.Keeps t) (hy : t.Keeps y) : s.Keeps (if b then s0.beginSummon t ids kind fires else y) := by
  split
  · exact h.trans (State.Keeps.of_monsters rfl rfl rfl rfl rfl rfl)
  · exact h.trans hy

/-- 召唤的最后（打开召唤之际的窗口，或者召唤成功、打开响应窗口），场上的怪兽和记下的「1 回合 1 次」都不变 -/
theorem State.endSummon_monsters (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires ps : List Pend)
    (ev : Event) : (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).me.monsters = t.me.monsters := by
  cases b <;> rfl

theorem State.endSummon_used (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires ps : List Pend)
    (ev : Event) : (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).used = t.used := by
  cases b <;> rfl

theorem State.endSummon_grave (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires ps : List Pend)
    (ev : Event) : (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).me.grave =
      t.me.grave := by
  cases b <;> rfl

theorem State.endSummon_banished (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires ps : List Pend)
    (ev : Event) : (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).me.banished =
      t.me.banished := by
  cases b <;> rfl

/-- 召唤的最后没有打开召唤之际的窗口的话，就是召唤成功 -/
theorem State.endSummon_of_not_summoning {b : Bool} {s0 t y : State} {ids : List Nat} {kind : SumKind}
    {fires : List Pend} (hn : (if b then s0.beginSummon t ids kind fires else y).summoning = false) :
    (if b then s0.beginSummon t ids kind fires else y) = y := by
  cases b
  · rfl
  · simp [State.summoning, State.beginSummon] at hn

theorem State.extraSummon_keeps {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) : s.Keeps x := by
  obtain ⟨-, t, m, how, b, ps, hf, ⟨os, link, hok⟩, rfl⟩ := State.extraSummon_post h
  exact State.Keeps.endSummon
    (State.Frame.addSpecial (how := how) (who := .mine) (m := m) (n := s.nextId + 1) hf hok).toKeeps
    (State.Keeps.of_eq rfl rfl rfl rfl)

theorem Card.pendMonster_zone (c : Card) (d : Bool) (z : Zone) (id : Nat) : (c.pendMonster d z id).zone = z := by
  unfold Card.pendMonster Card.toMonster; split <;> rfl

theorem updateAt_id {α : Type} : ∀ (l : List α) (i : Nat), updateAt id l i = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, i + 1 => by simp [updateAt, updateAt_id xs i]

/-- 召唤规则的特殊召唤的代价合法的话，召唤的怪兽放得下：解放的话是解放之后，否则是现在的主要怪兽区 -/
theorem State.procCostOk_room {s : State} {n : Nat} {c : ProcCost} {cs : List Nat} (h : s.procCostOk n c cs = true) :
    ((∀ f, c ≠ .tribute f) → mainCount s.me.monsters < maxMonsters) ∧
      (∀ f, c = .tribute f → mainCount (dropIdxs cs s.me.monsters) < maxMonsters) := by
  unfold State.procCostOk at h
  split at h
  · simp only [decide_eq_true_eq] at h
    exact ⟨fun _ => h, fun f hf => by cases hf⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => h.2, fun f hf => by cases hf⟩
  · rename_i f j
    cases hm : s.me.monsters[j]? with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fun hc => absurd rfl (hc f), fun g _ => h.2⟩
  · rename_i f j
    cases hc : s.opp.spellTraps[j]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fun _ => h.2, fun f hf => by cases hf⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => h.2, fun f hf => by cases hf⟩
  · contradiction

/-- 支付代价之后这一方的怪兽区：这只怪兽变成 `use` 之后的样子，解放的怪兽离场 -/
theorem State.payCost_monsters (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {why : Gone} :
    ((s.payCost who i use ts why).player who).monsters = dropIdxs ts (updateAt use (s.player who).monsters i) := by
  cases who <;>
    simp [State.player, State.payCost, State.detach, State.dropSpellTraps, State.toGrave, State.addPending,
      State.releaseWith, State.modifyPlayer, Side.other]

/-- 怪兽离场之后，每一方的怪兽是原来的一部分，次序不变 -/
theorem State.removeMonsters_sublist (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').monsters.Sublist (s.player side').monsters := by
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.removeMonsters, State.release, State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave,
      State.addPending, State.modifyPlayer, State.player, Side.other]

/-- 魔法陷阱卡离场也一样（同生共死的怪兽离场） -/
theorem State.removeSpellTraps_sublist (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').monsters.Sublist (s.player side').monsters := by
  unfold State.removeSpellTraps State.dropBound
  dsimp only
  refine (State.removeMonsters_sublist _ _ _ _ _ _).trans ((State.removeMonsters_sublist _ _ _ _ _ _).trans
    ((State.removeMonsters_sublist _ _ _ _ _ _).trans ((State.removeMonsters_sublist _ _ _ _ _ _).trans ?_)))
  cases side <;> cases side' <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player]

/-- 支付召唤规则的特殊召唤的代价（`State.payProc`）不改变框架 -/
theorem State.payProc_frame (s : State) (c : ProcCost) (cs : List Nat) : s.Frame (s.payProc c cs) := by
  cases c with
  | none => exact State.Frame.refl s
  | discard => exact State.Frame.missTiming (State.Frame.addPending
      (State.Frame.modifyPlayer (fun q => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)))
  | tribute f => exact State.Frame.missTiming (State.payCost_frame s .mine 0 id cs (fun _ => rfl))
  | send f => exact State.Frame.missTiming (State.Frame.removeSpellTraps (State.Frame.refl s))
  | banish fs =>
    simp only [State.payProc]
    exact State.Frame.modifyPlayer (fun q => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)

/-- 支付召唤规则的特殊召唤的代价之后自己的怪兽：解放的话是剩下的，否则最多不变（把对方的卡送去墓地时，
和它同生共死的怪兽会被破坏） -/
theorem State.payProc_mainCount (s : State) (c : ProcCost) (cs : List Nat) :
    ((∀ f, c ≠ .tribute f) → mainCount (s.payProc c cs).me.monsters ≤ mainCount s.me.monsters) ∧
      (∀ f, c = .tribute f → (s.payProc c cs).me.monsters = dropIdxs cs s.me.monsters) := by
  cases c with
  | tribute f =>
    refine ⟨fun h => absurd rfl (h f), fun g _ => ?_⟩
    have h := State.payCost_monsters s .mine 0 id cs (why := .released)
    rw [updateAt_id] at h
    exact h
  | send f =>
    refine ⟨fun _ => ?_, fun g hg => by cases hg⟩
    exact mainCount_le_of_sublist ((State.removeSpellTraps_sublist s .opp .mine
      (fun x => (pickIdxs cs s.opp.spellTraps).any (·.id == x.id)) false true).map _)
  | none | discard | banish _ => exact ⟨fun _ => Nat.le_refl _, fun g hg => by cases hg⟩

/-- **召唤规则的特殊召唤之后的局面**：只能在主要阶段；卡离开手卡、支付代价（框架不变），
召唤的怪兽放在主要怪兽区（放得下），打开响应窗口 -/
theorem State.procSummon_post {s x : State} {i : Nat} {d : Bool} {cs : List Nat}
    (h : s.procSummon i d cs = some x) :
    s.isMain = true ∧ ∃ (t : State) (m : Monster) (how : SpHow) (b : Bool), s.Frame t ∧
      (∃ os link, placeOk .mine t.me.monsters os link true m.zone = true) ∧
      x = if b then s.beginSummon ({ t.modifyPlayer .mine (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with
            nextId := s.nextId + 1 } : State) [s.nextId] (.special [⟨m.toCard, how⟩])
            (m.fires .mine (.specialSummon how))
        else (({ t.modifyPlayer .mine (fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }) with
            nextId := s.nextId + 1 } : State).addPending
            (m.fires .mine (.specialSummon how))).openWindow (.special s.nextId) := by
  unfold State.procSummon at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · split at h
      · rename_i p hp
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          obtain ⟨⟨⟨⟨⟨hmain, -⟩, -⟩, hcost⟩, -⟩, -⟩ := hok
          have hroom := State.procCostOk_room hcost
          have h1 : s.Frame ({ s.modifyPlayer .mine (fun q =>
              { q with hand := q.hand.eraseIdx i }.swearOath p.oath) with
              used := if p.once then (.mine, c.name, .proc) :: s.used else s.used } : State) :=
            (State.Frame.modifyPlayer (side := .mine)
              (f := fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath)
              (fun q => ⟨rfl, id, List.Sublist.refl _⟩) (State.Frame.refl s)).trans
              ⟨⟨rfl, Or.inl rfl, rfl, id, id, id⟩, rfl, rfl, rfl, rfl, rfl⟩
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hmain, _, _, _, _, ?_, ?_, rfl⟩
          · exact h1.trans (State.payProc_frame _ p.cost cs)
          · rw [Card.pendMonster_zone]
            refine ⟨[], false, ?_⟩
            simp only [placeOk, Bool.not_false, Bool.true_and, decide_eq_true_eq]
            have hcnt := State.payProc_mainCount ({ s.modifyPlayer .mine (fun q =>
              { q with hand := q.hand.eraseIdx i }.swearOath p.oath) with
              used := if p.once then (.mine, c.name, .proc) :: s.used else s.used } : State) p.cost cs
            by_cases ht : ∃ f, p.cost = .tribute f
            · obtain ⟨f, hf⟩ := ht
              rw [hcnt.2 f hf]
              exact hroom.2 f hf
            · have ht' : ∀ f, p.cost ≠ .tribute f := fun f hf => ht ⟨f, hf⟩
              exact Nat.lt_of_le_of_lt (hcnt.1 ht') (hroom.1 ht')
        · contradiction
      · contradiction
    · contradiction

theorem State.procSummon_keeps {s x : State} {i : Nat} {d : Bool} {cs : List Nat}
    (h : s.procSummon i d cs = some x) : s.Keeps x := by
  obtain ⟨-, t, m, how, b, hf, ⟨os, link, hok⟩, rfl⟩ := State.procSummon_post h
  exact State.Keeps.endSummon
    (State.Frame.addSpecial (how := how) (who := .mine) (m := m) (n := s.nextId + 1) hf hok).toKeeps
    (State.Keeps.of_eq rfl rfl rfl rfl)

theorem Card.pendMonsters_zone : ∀ (l : List (Card × Bool × Zone)) (id : Nat),
    (Card.pendMonsters l id).map Monster.zone = l.map (·.2.2)
  | [], _ => rfl
  | (c, d, z) :: rest, id => by
    simp only [Card.pendMonsters, List.map_cons, Card.pendMonster_zone, Card.pendMonsters_zone rest]

/-- 手卡灵摆召唤的怪兽都在主要怪兽区：主要怪兽区的数目不超过只数，额外怪兽区没有 -/
theorem Card.pendMonsters_main (cs : List Card) (bs : List Bool) (id : Nat) :
    mainCount (Card.pendMonsters ((cs.zip bs).map fun x => (x.1, x.2, Zone.main)) id) ≤ bs.length ∧
      emzCount (Card.pendMonsters ((cs.zip bs).map fun x => (x.1, x.2, Zone.main)) id) = 0 := by
  unfold mainCount emzCount
  rw [Card.pendMonsters_zone]
  simp only [List.map_map]
  constructor
  · refine Nat.le_trans List.countP_le_length ?_
    simp only [List.length_map, List.length_zip]
    exact Nat.min_le_right _ _
  · simp [List.countP_eq_zero, Zone.isEmz]

/-- **灵摆召唤之后的局面**：只能在主要阶段；双方的怪兽区还是放得下 -/
theorem State.pendulum_keeps {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.pendulum hs up = some x) : s.isMain = true ∧ s.Keeps x := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · rename_i ex hex
      dsimp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hcnt := hok.2
        simp only [Option.some.injEq] at h
        subst h
        have hfx : s.me.Fits → emzCount (s.me.monsters ++ Card.pendMonsters ex s.nextId) ≤ 1 := by
          intro hf
          cases up with
          | none =>
            simp only [State.pendExtra, Option.some.injEq] at hex
            subst hex
            simpa [Card.pendMonsters] using hf.2
          | some u =>
            obtain ⟨j, d, z⟩ := u
            simp only [State.pendExtra] at hex
            cases hc : s.me.extraUp[j]? with
            | none => simp [hc] at hex
            | some c =>
              simp only [hc] at hex
              split at hex
              · rename_i hok'
                simp only [Bool.and_eq_true] at hok'
                simp only [Option.some.injEq] at hex
                subst hex
                exact (fits_append_of_placeOk (m := c.pendMonster d z s.nextId)
                  (by rw [Card.pendMonster_zone]; exact hok'.2) hf).2
              · contradiction
        refine ⟨hok.1.1.1.1.1.1, State.Keeps.endSummon ⟨rfl, Or.inl rfl, rfl, id, fun hf => ?_, id⟩
          (State.Keeps.of_eq rfl rfl rfl rfl)⟩
        have := Card.pendMonsters_main (pickIdxs (hs.map Prod.fst) s.me.hand) (hs.map Prod.snd) (s.nextId + ex.length)
        have := hfx hf
        have hl : (hs.map Prod.snd).length = hs.length := List.length_map _
        unfold Player.Fits
        simp only [State.modifyPlayer, mainCount_append', emzCount_append'] at *
        omega
      · contradiction

/-- 灵摆召唤不改变连锁和正在结算的连锁，打开响应窗口：召唤成功的话是 `Event.special`（特殊召唤成功时诱发的效果加入待处理的队列），
对方可以无效这次召唤的话是召唤之际的窗口（待处理的队列记在窗口里） -/
theorem State.pendulum_ctl {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.pendulum hs up = some x) :
    x.chain = s.chain ∧ x.window.isSome = true ∧ x.resolving = s.resolving ∧
      (x.window = some (.special s.nextId) ∨ x.summoning = true ∧ x.pending = []) := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        split
        · simp [State.beginSummon, State.modifyPlayer, State.summoning]
        · simp [State.openWindow, State.modifyPlayer, State.addPending]
      · contradiction

/-- **把灵摆怪兽卡发动到灵摆区**：第 `i` 张手卡是灵摆怪兽卡，在主要阶段，灵摆区不到两张，这回合能发动这个卡名的卡，
没有「不能发动魔法卡」的限制（`State.gagged`）；之后这张卡离开手卡，作为魔法卡的发动（咒文速度 1，没有效果）加入连锁，打开响应窗口，优先权交给对手 -/
theorem State.activateScale_spec {s x : State} {i : Nat} (h : s.activateScale i = some x) :
    ∃ c, s.me.hand[i]? = some c ∧ c.isPendulum = true ∧ s.isMain = true ∧ s.me.pzone.length < 2 ∧
      s.me.locked.contains c.name = false ∧ s.gagged .mine (.spell false) = false ∧
      x = { s.modifyPlayer .mine (fun p => { p with hand := p.hand.eraseIdx i }) with
            chain := { who := .mine, card := some c, effect := .nothing, speed := 1, isTrap := false,
                       ref := none } :: s.chain,
            window := some .activation, priority := .opp, passes := 0 } := by
  unfold State.activateScale at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at hok
      simp only [Option.some.injEq] at h
      exact ⟨c, rfl, hok.1.1.2, hok.1.1.1, hok.1.2, hok.2.1, hok.2.2, h.symm⟩
    · contradiction

theorem State.activateScale_keeps {s x : State} {i : Nat} (h : s.activateScale i = some x) : s.Keeps x := by
  obtain ⟨c, -, -, -, -, -, -, rfl⟩ := State.activateScale_spec h
  exact ⟨rfl, Or.inl rfl, rfl, id, id, id⟩

theorem State.changePosition_keeps {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    s.Keeps x := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      have h1 : s.Keeps (s.modifyPlayer .mine fun p =>
          { p with monsters := updateAt Monster.flipped p.monsters i,
                   summonedUp := p.summonedUp || m.pos == .faceDown }) :=
        by
          refine (State.Frame.modifyPlayer ?_ (State.Frame.refl s)).toKeeps
          intro p; exact ⟨rfl, fun h => h, sublist_zone_updateAt _ _⟩
      split
      · exact State.Keeps.endSummon h1 (State.Keeps.of_eq rfl rfl rfl rfl)
      · exact h1
    · contradiction

theorem State.attack_keeps {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    s.Keeps x ∧ s.phase = .battle ∧ s.me.cannotAttack = false := by
  unfold State.attack at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
    cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, hp.1, hp.2⟩
          have h1 : s.Keeps (s.modifyPlayer .mine fun p =>
              { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }) :=
            by
              refine (State.Frame.modifyPlayer ?_ (State.Frame.refl s)).toKeeps
              intro p; exact ⟨rfl, fun h => h, sublist_zone_updateAt _ _⟩
          exact h1.trans ⟨rfl, Or.inl rfl, rfl, fun h => h, fun h => h, fun h => h⟩
        · contradiction
      · contradiction
  · contradiction

/-- 这个动作用掉这回合的通常召唤：通常召唤、盖放、二重怪兽的再度召唤 -/
def Action.isNormalSummon : Action → Bool
  | .summon _ _ => true
  | .set _ _ => true
  | .again _ => true
  | _ => false

/-- 这个动作是宣言攻击 -/
def Action.isAttack : Action → Bool
  | .attack _ _ => true
  | _ => false

/-- 一步之后的局面和之前的关系 -/
structure State.StepFacts (a : Action) (s t : State) : Prop where
  /-- 是不是先攻的第一个回合不变 -/
  firstTurn : t.firstTurn = s.firstTurn
  /-- 阶段不变，或者进入了主要阶段 2，或者（不是先攻的第一个回合）进入了战斗阶段 -/
  phase : t.phase = s.phase ∨ t.phase = .main2 ∨ (a = .toBattle ∧ s.firstTurn = false)
  normalSummoned : a.isNormalSummon = false → t.me.normalSummoned = s.me.normalSummoned
  /-- 通常召唤和盖放：之前这回合没有通常召唤过，之后通常召唤过了 -/
  summoned : a.isNormalSummon = true → s.me.normalSummoned = false ∧ t.me.normalSummoned = true
  /-- 「不能宣言攻击」不会解除 -/
  cannotAttack : s.me.cannotAttack = true → t.me.cannotAttack = true
  /-- 宣言攻击：只能在战斗阶段，并且没有被「不能宣言攻击」限制 -/
  attack : a.isAttack = true → s.phase = .battle ∧ s.me.cannotAttack = false
  meMonsters : s.me.Fits → t.me.Fits
  oppMonsters : s.opp.Fits → t.opp.Fits

theorem State.Keeps.facts {s t : State} {a : Action} (h : s.Keeps t) (hs : a.isNormalSummon = false)
    (ha : a.isAttack = false) : State.StepFacts a s t where
  firstTurn := h.firstTurn
  phase := by
    rcases h.phase with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  normalSummoned := fun _ => h.normalSummoned
  summoned := fun h' => by rw [hs] at h'; contradiction
  cannotAttack := h.cannotAttack
  attack := fun h' => by rw [ha] at h'; contradiction
  meMonsters := h.meMonsters
  oppMonsters := h.oppMonsters

theorem State.summon_stepFacts {s x : State} {a : Action} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) (ha : a.isNormalSummon = true) (hb : a.isAttack = false) :
    State.StepFacts a s x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := State.normalSummon_facts h
  exact ⟨h1, Or.inl h2, fun h => by rw [ha] at h; contradiction, fun _ => ⟨h3, h4⟩,
    fun h => h5 ▸ h, fun h => by rw [hb] at h; contradiction, h6, fun h => by unfold Player.Fits; rw [h7]; exact h⟩

/-- 二重怪兽的再度召唤（`State.again`）合法的条件和结果：在自己的主要阶段，这回合没有通常召唤过，那只怪兽表侧表示、还没有再度召唤；
之后那只怪兽变成再度召唤的状态（`Monster.again`），记下这回合的通常召唤用掉了。对方能无效这次召唤的话打开召唤之际的窗口，
否则直接召唤成功 -/
theorem State.again_spec {s x : State} {i : Nat} (h : s.again i = some x) :
    ∃ m, s.me.monsters[i]? = some m ∧ s.isMain = true ∧ s.me.normalSummoned = false ∧ s.me.noNormal = false ∧
      s.me.noSummon = false ∧ m.asleep = true ∧ m.faceUp = true ∧
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt Monster.again p.monsters i, normalSummoned := true, summonedUp := true }
      let fires := m.again.fires .mine (.normalSummon [])
      x = if s1.negatable .again m.again.spec.sureSummon then s.beginSummon s1 [m.id] .again fires
        else (s1.addPending fires).summonSuccess m.id := by
  unfold State.again at h
  split at h
  · rename_i m hm
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
      exact ⟨m, hm, h1, h2, h3, h4, h5, h6, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

theorem State.again_stepFacts {s x : State} {i : Nat} (h : s.again i = some x) :
    State.StepFacts (.again i) s x := by
  obtain ⟨m, -, -, hn, -, -, -, -, hx⟩ := State.again_spec h
  have hf : ∀ p : Player, Player.Fits p → Player.Fits { p with
      monsters := updateAt Monster.again p.monsters i, normalSummoned := true, summonedUp := true } := by
    intro p hp
    exact Player.Fits.mono (sublist_zone_updateAt _ _ fun _ => rfl) hp
  dsimp only at hx
  split at hx <;> subst hx
  · exact ⟨rfl, Or.inl rfl, fun h => by simp [Action.isNormalSummon] at h, fun _ => ⟨hn, rfl⟩, fun h => h,
      fun h => by simp [Action.isAttack] at h, hf _, fun h => h⟩
  · exact ⟨rfl, Or.inl rfl, fun h => by simp [Action.isNormalSummon] at h, fun _ => ⟨hn, rfl⟩, fun h => h,
      fun h => by simp [Action.isAttack] at h, hf _, fun h => h⟩

theorem State.Keeps.afterPend {s t : State} (h : s.Keeps t) : s.Keeps t.afterPend := by
  unfold State.afterPend
  split
  · exact h.trans (State.Keeps.of_eq rfl rfl rfl rfl)
  · exact h

/-- 处理诱发的效果：只能发动（`trigger`）或者不发动（`pass`），只改变连锁和待处理的队列 -/
theorem State.pendStep_keeps {s x : State} {p : Pend} {ps : List Pend} {a : Action}
    (h : s.pendStep p ps a = some x) : s.Keeps x ∧ (a = .pass ∨ ∃ k t, a = .trigger k t) := by
  cases a with
  | trigger k t =>
    simp only [State.pendStep] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨State.Keeps.afterPend ?_, Or.inr ⟨k, t, rfl⟩⟩
          exact (State.spend_frame s _ _).toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl)
        · contradiction
      · contradiction
    · contradiction
  | pass =>
    simp only [State.pendStep] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨State.Keeps.afterPend ?_, Or.inl rfl⟩
      exact State.Keeps.of_eq rfl rfl rfl rfl
    · contradiction
  | _ => simp [State.pendStep] at h

/-- 回合玩家在开放状态下的动作（召唤、盖放、改变表示形式、攻击、进入别的阶段） -/
def Action.isTurn : Action → Bool
  | .pass | .activate _ _ _ | .activateSet _ _ _ | .quick _ _ _ | .activateGrave _ _ _ | .trigger _ _ | .choose _ =>
    false
  | _ => true

/-- 回合玩家的动作只能在开放状态下、没有待处理的诱发效果时进行 -/
theorem State.stepCore_turn {s s' : State} {a : Action} (h : s.stepCore a = some s') (ha : a.isTurn = true) :
    s.pending = [] ∧ s.window = none ∧ s.priority = .mine ∧ s.turnAction a = some s' := by
  cases hr : s.resolving with
  | some neg => cases a <;> simp [Action.isTurn, State.stepCore, hr] at ha h
  | none =>
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at h
    cases a <;> simp [Action.isTurn, State.pendStep] at ha h
  | nil =>
    replace h := State.stepCore_main hr hp h
    cases a <;> simp only [Action.isTurn, Bool.false_eq_true] at ha <;>
    · simp only [State.stepMain] at h
      split at h
      · rename_i ho
        simp only [Bool.and_eq_true, beq_iff_eq, State.isOpen, Option.isNone_iff_eq_none] at ho
        exact ⟨rfl, ho.1, ho.2, h⟩
      · contradiction

/-- 每个动作之后恢复控制权（`State.adjust`）：阶段、「不能宣言攻击」这些不变 -/
theorem State.adjust_keeps (s : State) (dmg : Bool) : s.Keeps (s.adjust dmg) := by
  have h : s.Frame (s.regrip (!s.chain.isEmpty)).outcast :=
    State.Frame.outcast (State.Frame.regrip (State.Frame.refl s))
  unfold State.adjust
  dsimp only
  split
  · exact h.toKeeps.trans (State.Keeps.of_eq rfl rfl rfl rfl)
  · exact h.toKeeps

theorem State.adjust_chain (s : State) (dmg : Bool) : (s.adjust dmg).chain = s.chain := by
  have h := (State.SameCtl.regrip s (!s.chain.isEmpty)).2.1
  unfold State.adjust
  dsimp only
  split <;> exact h

/-- **打开着窗口的话，恢复控制权不改变窗口、优先权** -/
theorem State.adjust_window {s : State} (hw : s.window.isSome = true) (dmg : Bool) :
    (s.adjust dmg).window = s.window ∧ (s.adjust dmg).priority = s.priority := by
  have h := State.SameCtl.regrip s (!s.chain.isEmpty)
  have h1 : (s.regrip (!s.chain.isEmpty)).outcast.window.isNone = false := by
    show (s.regrip (!s.chain.isEmpty)).window.isNone = false
    rw [h.1]; cases hs : s.window <;> simp_all
  unfold State.adjust
  simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨h.1, h.2.2.2.2.1⟩

theorem State.handAll_wait_pending (to : Side) (f : Monster → Monster) (ids : List Nat) :
    ∀ s : State, (s.handAll to f ids true).pending = s.pending := by
  induction ids with
  | nil => exact fun _ => rfl
  | cons id ids ih =>
    intro s
    refine (ih _).trans ?_
    have h : (s.handOver to id none true).pending = s.pending := by
      unfold State.handOver
      split
      · split
        · rfl
        · split
          · cases to <;> rfl
          · rfl
      · rfl
    rw [← h]
    cases to <;> rfl

/-- 组成连锁的时候恢复控制权不会诱发效果（放不下的怪兽等到连锁开始结算） -/
theorem State.regrip_wait_pending (s : State) : (s.regrip true).pending = s.pending := by
  unfold State.regrip
  split
  · rfl
  · exact (State.handAll_wait_pending _ _ _ _).trans (State.handAll_wait_pending _ _ _ _)

/-- **还有连锁的话，恢复控制权不会诱发效果** -/
theorem State.adjust_pending {s : State} (hc : s.chain ≠ []) (dmg : Bool) :
    (s.adjust dmg).pending = s.pending := by
  have h1 : (!s.chain.isEmpty) = true := by cases h : s.chain <;> simp_all
  unfold State.adjust
  rw [h1]
  dsimp only
  split <;> exact State.regrip_wait_pending s

theorem State.StepFacts.keeps {a : Action} {s t u : State} (h : State.StepFacts a s t) (k : t.Keeps u) :
    State.StepFacts a s u where
  firstTurn := k.firstTurn.trans h.firstTurn
  phase := by
    rcases k.phase with h' | h'
    · rw [h']; exact h.phase
    · exact Or.inr (Or.inl h')
  normalSummoned := fun ha => k.normalSummoned.trans (h.normalSummoned ha)
  summoned := fun ha => ⟨(h.summoned ha).1, k.normalSummoned.trans (h.summoned ha).2⟩
  cannotAttack := fun ha => k.cannotAttack (h.cannotAttack ha)
  attack := h.attack
  meMonsters := fun hf => k.meMonsters (h.meMonsters hf)
  oppMonsters := fun hf => k.oppMonsters (h.oppMonsters hf)

/-- **每一步**（任何一方的任何合法动作）之后的局面和之前的关系 -/
theorem State.step_facts {s s' : State} {a : Action} (h : s.step a = some s') : State.StepFacts a s s' := by
  obtain ⟨u, hc, rfl⟩ := State.step_core h
  refine State.StepFacts.keeps ?_ (State.adjust_keeps u _)
  cases hr : s.resolving with
  | some neg =>
    cases a with
    | choose t =>
      simp only [State.stepCore, hr] at hc
      exact (State.chooseStep_keeps hc).facts rfl rfl
    | _ => simp [State.stepCore, hr] at hc
  | none =>
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at hc
    obtain ⟨hk, ha⟩ := State.pendStep_keeps hc
    rcases ha with rfl | ⟨k, t, rfl⟩ <;> exact hk.facts rfl rfl
  | nil =>
  have hm := State.stepCore_main hr hp hc
  cases a with
  | pass => replace hc := hm; exact (State.pass_keeps hc).facts rfl rfl
  | activate i t => replace hc := hm; exact (State.activateFrom_keeps hc).facts rfl rfl
  | activateSet i t => replace hc := hm; exact (State.activateFrom_keeps hc).facts rfl rfl
  | quick i t ds => replace hc := hm; exact (State.quickEffect_spec hc).1.facts rfl rfl
  | activateGrave i t d => replace hc := hm; exact (State.activateGrave_keeps hc).facts rfl rfl
  | trigger k t => replace hc := hm; simp [State.stepMain] at hc
  | choose t => replace hc := hm; simp [State.stepMain] at hc
  | ignite i ts t =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.ignite_spec hc).1.facts rfl rfl
  | summon i ts =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact State.summon_stepFacts hc rfl rfl
  | set i ts =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact State.summon_stepFacts hc rfl rfl
  | changePosition i =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.changePosition_keeps hc).facts rfl rfl
  | again i =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact State.again_stepFacts hc
  | attack i t =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    obtain ⟨hk, hp, hca⟩ := State.attack_keeps hc
    exact ⟨hk.firstTurn, by rcases hk.phase with h | h <;> simp [h], fun _ => hk.normalSummoned,
      fun h => by simp [Action.isNormalSummon] at h, hk.cannotAttack, fun _ => ⟨hp, hca⟩,
      hk.meMonsters, hk.oppMonsters⟩
  | toBattle =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    simp only [State.turnAction] at hc
    split at hc
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hp.1.2⟩), fun _ => rfl, fun h => by simp [Action.isNormalSummon] at h,
        fun h => h, fun h => by simp [Action.isAttack] at h, fun h => h, fun h => h⟩
    · contradiction
  | toMain2 =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    simp only [State.turnAction] at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      exact (State.Frame.endBattlePhase (State.Frame.refl s)).toKeeps.facts rfl rfl
    · contradiction
  | extraSummon i ts d =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.extraSummon_keeps hc).facts rfl rfl
  | pendulum hs up =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.pendulum_keeps hc).2.facts rfl rfl
  | scale i =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.activateScale_keeps hc).facts rfl rfl
  | proc i d cs =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.procSummon_keeps hc).facts rfl rfl
  | rise g i t d =>
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hc rfl
    exact (State.rise_spec hc).1.facts rfl rfl

/-! ## 规则定理：对任何合法的动作序列（双方的动作交替出现）都成立 -/

theorem State.run_cons {s t : State} {a : Action} {as : List Action} (h : s.run (a :: as) = some t) :
    ∃ s', s.step a = some s' ∧ s'.run as = some t := by
  simp only [State.run] at h
  cases hs : s.step a with
  | none => simp [hs] at h
  | some s' => exact ⟨s', rfl, by simpa [hs] using h⟩

/-- **通常召唤每回合最多一次**：任何合法的动作序列里（不管对方怎么响应），通常召唤和盖放加起来最多一次；
这回合已经通常召唤过的话，一次也没有。 -/
theorem State.run_normalSummons {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length + (if s.me.normalSummoned then 1 else 0) ≤ 1 := by
  induction as generalizing s with
  | nil => simp only [List.filter_nil, List.length_nil]; split <;> omega
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have ih := ih hr
    have hf := State.step_facts hs
    cases ha : a.isNormalSummon
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
      rw [hf.normalSummoned ha] at ih
      exact ih
    · obtain ⟨h1, h2⟩ := hf.summoned ha
      simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons, h1, h2,
        Bool.false_eq_true] at ih ⊢
      omega

theorem State.run_normalSummons_le_one {s t : State} {as : List Action} (h : s.run as = some t) :
    (as.filter Action.isNormalSummon).length ≤ 1 := by
  have := State.run_normalSummons h
  omega

theorem State.run_no_normalSummon {s t : State} {as : List Action} (h : s.run as = some t)
    (hns : s.me.normalSummoned = true) : ∀ a ∈ as, a.isNormalSummon = false := by
  have := State.run_normalSummons h
  simp only [hns, ↓reduceIte] at this
  have h0 : (as.filter Action.isNormalSummon).length = 0 := by omega
  intro a ha
  cases hb : a.isNormalSummon
  · rfl
  · have : a ∈ as.filter Action.isNormalSummon := List.mem_filter.mpr ⟨ha, hb⟩
    simp_all

/-- **先攻的第一个回合不能战斗**：任何合法的动作序列里都没有攻击宣言，
结束时也不在战斗阶段 -/
theorem State.firstTurn_no_attack {s t : State} {as : List Action} (h : s.run as = some t)
    (hf : s.firstTurn = true) (hp : s.phase ≠ .battle) :
    (∀ a ∈ as, a.isAttack = false) ∧ t.phase ≠ .battle := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hp⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    have hna : a.isAttack = false := by
      cases hb : a.isAttack
      · rfl
      · exact absurd (hfa.attack hb).1 hp
    have hp' : s'.phase ≠ .battle := by
      rcases hfa.phase with h1 | h1 | ⟨-, h1⟩
      · rw [h1]; exact hp
      · rw [h1]; simp
      · rw [hf] at h1; contradiction
    obtain ⟨ih1, ih2⟩ := ih hr (hfa.firstTurn ▸ hf) hp'
    refine ⟨?_, ih2⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hna
    · exact ih1 b hb

/-- **「不能宣言攻击」**（威吓咆哮）：一旦生效，这回合剩下的任何合法动作序列里都没有攻击宣言 -/
theorem State.cannotAttack_no_attack {s t : State} {as : List Action} (h : s.run as = some t)
    (hc : s.me.cannotAttack = true) : ∀ a ∈ as, a.isAttack = false := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · cases hb' : b.isAttack
      · rfl
      · have := (hfa.attack hb').2
        rw [hc] at this
        contradiction
    · exact ih hr (hfa.cannotAttack hc) b hb

/-- **怪兽区放得下**：一开始双方的主要怪兽区都不超过 5 只、额外怪兽区都最多用 1 个的话，
怎么打（连锁、陷阱、苏生、额外卡组的召唤）都不会超过 -/
theorem State.run_fits {s t : State} {as : List Action} (h : s.run as = some t)
    (h1 : s.me.Fits) (h2 : s.opp.Fits) : t.me.Fits ∧ t.opp.Fits := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    subst h
    exact ⟨h1, h2⟩
  | cons a as ih =>
    obtain ⟨s', hs, hr⟩ := State.run_cons h
    have hfa := State.step_facts hs
    exact ih hr (hfa.meMonsters h1) (hfa.oppMonsters h2)

/-- 双方墓地、表侧表示的额外卡组（离场的灵摆怪兽去那里）和魔法与陷阱区的卡数之和 -/
def State.graveAndZones (s : State) : Nat :=
  s.me.grave.length + s.opp.grave.length + s.me.extraUp.length + s.opp.extraUp.length +
    s.me.spellTraps.length + s.opp.spellTraps.length

/-- 送去墓地：灵摆怪兽表侧表示加入额外卡组，其他的进墓地，两边加起来正好多了这些卡 -/
theorem Player.put_count (p : Player) (cs : List Card) :
    (p.put false cs).grave.length + (p.put false cs).extraUp.length = p.grave.length + p.extraUp.length + cs.length := by
  have h := length_filter_add_not (fun c : Card => c.isPendulum) cs
  simp only [Player.put, Bool.false_eq_true, ↓reduceIte, List.length_append] at h ⊢
  omega

/-- 送去墓地：双方墓地的卡加起来正好多了这些怪兽里衍生物以外的只数，再加上它们的超量素材；怪兽区和魔法与陷阱区不变 -/
theorem State.toGrave_mine_graves (s : State) (ms : List Monster) (why : Gone := .released) :
    (s.toGrave .mine ms false false why).graveAndZones =
      s.graveAndZones + (ms.filter (!·.token)).length + (ms.flatMap Monster.xyzMats).length ∧
    (s.toGrave .mine ms false false why).me.monsters = s.me.monsters := by
  have := length_filter_add_not (fun m : Monster => m.foreign) (ms.filter (!·.token))
  have := length_filter_add_not (fun x : Card × Bool => x.2) (ms.flatMap Monster.xyzMats)
  have := Player.put_count s.me (((ms.filter (!·.token)).filter fun m => !m.foreign).map Monster.toCard)
  have := Player.put_count s.opp (((ms.filter (!·.token)).filter fun m => m.foreign).map Monster.toCard)
  simp only [List.length_map] at *
  simp only [State.graveAndZones, State.toGrave, State.addPending, State.modifyPlayer, Side.other, Player.bury_grave,
    Player.bury_extraUp, Player.bury_spellTraps, Player.bury_monsters, Player.put_spellTraps, Player.put_monsters,
    List.length_append, List.length_map]
  exact ⟨by omega, trivial⟩

/-- 魔法·陷阱卡离场时诱发的效果都记着 `Pend.spellFx` -/
theorem Card.leaveFires_spellFx {c : Card} {who : Side} {u d : Bool} {p : Pend} (h : p ∈ c.leaveFires who u d) :
    p.spellFx = true := by
  unfold Card.leaveFires at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      rw [h]
    · simp at h
  · simp at h

/-- 不是魔法·陷阱卡的效果（`spellFx` 是 `false`）不会是魔法·陷阱卡离场时诱发的 -/
theorem Card.not_mem_leaveFires {p : Pend} (hp : p.spellFx = false) (c : Card) (who : Side) (u d : Bool) :
    p ∉ c.leaveFires who u d := fun h => by
  rw [Card.leaveFires_spellFx h] at hp
  contradiction

/-- 魔法与陷阱区的卡送去墓地：双方墓地和魔法与陷阱区的卡数之和不变，怪兽区不变 -/
theorem State.dropSpellTraps_graves (s : State) (side : Side) (pred : SetCard → Bool) :
    (s.dropSpellTraps side pred).graveAndZones = s.graveAndZones ∧
    (s.dropSpellTraps side pred).me.monsters = s.me.monsters := by
  have h1 := length_filter_add_not pred s.me.spellTraps
  have h2 := length_filter_add_not pred s.opp.spellTraps
  have h3 := Player.put_count { s.me with spellTraps := s.me.spellTraps.filter fun c => !pred c }
    ((s.me.spellTraps.filter pred).map SetCard.card)
  have h4 := Player.put_count { s.opp with spellTraps := s.opp.spellTraps.filter fun c => !pred c }
    ((s.opp.spellTraps.filter pred).map SetCard.card)
  simp only [List.length_map] at h3 h4
  cases side <;>
    simp only [State.graveAndZones, State.dropSpellTraps, State.addPending, State.modifyPlayer, Player.put_spellTraps,
      Player.put_monsters] <;>
    exact ⟨by omega, trivial⟩

theorem State.detach_graves (s : State) (pred : SetCard → Bool) :
    (s.detach pred).graveAndZones = s.graveAndZones ∧ (s.detach pred).me.monsters = s.me.monsters := by
  have h1 := State.dropSpellTraps_graves s .mine pred
  have h2 := State.dropSpellTraps_graves (s.dropSpellTraps .mine pred) .opp pred
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **解放的数量**：通常召唤或盖放一只 `L` 星怪兽，解放的只数不超过 `tributesFor L`，算作的数量合计
（`tributeTotal`：「可以作为 2 只的数量解放」的怪兽、要召唤的卡满足条件时算作 2 只）不少于它，
或者是不解放、「可以不用解放作召唤」的条件成立（`State.freeSummonOk`），或者是解放 1 只就行的上级召唤（`State.oneTributeOk`）
（没有算作 2 只的怪兽时正好是 `tributesFor L` 只：`State.summon_tributes_exact`）。解放的怪兽进了墓地
（装备在它们身上的卡也从魔法与陷阱区送去墓地，所以「墓地 + 魔法与陷阱区」的卡数正好多了解放的数目，
再加上被解放的超量怪兽下面的超量素材；解放的衍生物消失，不算）；之后自己场上的怪兽数是原来的数目减去解放的数目再加 1
（`State.stepCore`：恢复控制权 `State.adjust` 之前） -/
theorem State.summon_tributes {s s' : State} {i : Nat} {ts : List Nat} {c : Card}
    {spec : MonsterSpec}
    (h : s.stepCore (.summon i ts) = some s' ∨ s.stepCore (.set i ts) = some s')
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) :
    (pickIdxs ts s.me.monsters).length ≤ tributesFor spec.level ∧
      (tributesFor spec.level ≤ tributeTotal c (pickIdxs ts s.me.monsters) ∨ ts = [] ∧ s.freeSummonOk spec = true ∨
        s.oneTributeOk spec .attack ts = true) ∧
      s'.me.monsters.length + (pickIdxs ts s.me.monsters).length = s.me.monsters.length + 1 ∧
      s'.graveAndZones + ((pickIdxs ts s.me.monsters).filter (·.token)).length =
        s.graveAndZones + (pickIdxs ts s.me.monsters).length +
          ((pickIdxs ts s.me.monsters).flatMap Monster.xyzMats).length := by
  suffices key : ∀ pos, s.normalSummon i ts pos = some s' →
      (pickIdxs ts s.me.monsters).length ≤ tributesFor spec.level ∧
      (tributesFor spec.level ≤ tributeTotal c (pickIdxs ts s.me.monsters) ∨ ts = [] ∧ s.freeSummonOk spec = true ∨
        s.oneTributeOk spec .attack ts = true) ∧
      s'.me.monsters.length + (pickIdxs ts s.me.monsters).length = s.me.monsters.length + 1 ∧
      s'.graveAndZones + ((pickIdxs ts s.me.monsters).filter (·.token)).length =
        s.graveAndZones + (pickIdxs ts s.me.monsters).length +
          ((pickIdxs ts s.me.monsters).flatMap Monster.xyzMats).length by
    rcases h with h | h <;>
    · obtain ⟨-, -, -, hc⟩ := State.stepCore_turn h rfl
      exact key _ hc
  intro pos h
  unfold State.normalSummon at h
  split at h
  · rw [hc] at h
    simp only [hk] at h
    split at h
    · rename_i hok
      obtain ⟨hp, hd, -, hle, htot⟩ := State.summonOk_lengths (Bool.and_eq_true_iff.1 hok).2
      replace htot := htot.imp_right fun h => h.imp (fun h => h.2) State.oneTributeOk_attack
      simp only [Option.some.injEq] at h
      subst h
      let s1 := s.modifyPlayer .mine fun p =>
          { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                   normalSummoned := true, summonedUp := p.summonedUp || pos != .faceDown }
      have htk := length_filter_add_not (fun m : Monster => m.token) (pickIdxs ts s.me.monsters)
      let s1' := s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff
      have hg := State.toGrave_mine_graves s1' (pickIdxs ts s.me.monsters)
      have hd := State.detach_graves (s1'.toGrave .mine (pickIdxs ts s.me.monsters) false false)
        (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))
      generalize (s1'.toGrave .mine (pickIdxs ts s.me.monsters) false false).detach
        (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id)) = s2 at hd
      have h1 : s1'.graveAndZones = s.graveAndZones := by
        simp [s1', s1, State.graveAndZones, State.releaseWith, State.modifyPlayer]
      have h1m : s1'.me.monsters = dropIdxs ts s.me.monsters := rfl
      rw [hg.2, h1m] at hd
      rw [hg.1, h1] at hd
      split <;> (try split) <;>
      · simp only [State.graveAndZones, State.openWindow, State.openTriggers, State.addPending, State.missTiming,
          State.beginSummon, State.summonSuccess, Player.silence, State.modifyPlayer, List.length_append,
          List.length_cons, List.length_nil, hd.2] at hd ⊢
        refine ⟨by omega, htot, by omega, by omega⟩
    · contradiction
  · contradiction

/-! ## 连锁的形状 -/

/-- 连锁合法：每一环（列表里靠前的是后加入的）的咒文速度都不低于它下面的每一环，并且至少是 2，
除非它和下面那一环都是诱发效果（诱发效果是速度 1，一个接一个地加入连锁）。
也就是说，速度 1 的卡（通常魔法）只能是连锁 1；反击陷阱（速度 3）上面只能连锁反击陷阱；
诱发效果只能接在诱发效果上面。 -/
def ChainOk (ls : List Link) : Prop :=
  ls.Pairwise fun l l' => l'.speed ≤ l.speed ∧ (2 ≤ l.speed ∨ (l.trig.isSome ∧ l'.trig.isSome))

/-- 只换了最上面一环，速度、是不是诱发效果都不变的话，连锁还合法 -/
theorem ChainOk.congr {l k : Link} {ls : List Link} (h1 : k.speed = l.speed) (h2 : k.trig = l.trig)
    (h : ChainOk (l :: ls)) : ChainOk (k :: ls) := by
  unfold ChainOk at h ⊢
  rw [List.pairwise_cons] at h ⊢
  simp only [h1, h2]
  exact h

/-- 局面良好 -/
structure State.WF (s : State) : Prop where
  /-- 没有响应窗口时：没有连锁，回合玩家有优先权，没有要处理的诱发效果 -/
  idle : s.window = none → s.chain = [] ∧ s.priority = .mine ∧ s.hasPending = false
  chain : ChainOk s.chain
  /-- 诱发效果那一环的速度是 1 -/
  trigSpeed : ∀ l ∈ s.chain, l.trig.isSome = true → l.speed = 1
  /-- 有诱发了的效果要处理时（连锁没有停下来等着选卡），连锁上只有诱发效果 -/
  pend : s.resolving = none → s.pending ≠ [] → ∀ l ∈ s.chain, l.trig.isSome = true
  /-- 连锁停下来等着选卡时，响应窗口开着 -/
  paused : s.resolving.isSome = true → s.window.isSome = true

theorem State.setup_WF (me opp : Player) (ft : Bool) : (State.setup me opp ft).WF :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, List.Pairwise.nil, by simp [State.setup], fun _ h => absurd rfl h,
    by simp [State.setup]⟩

@[simp] theorem State.modifyPlayer_window (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).window = s.window := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_chain (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).chain = s.chain := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_priority (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).priority = s.priority := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_pending (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).pending = s.pending := by cases side <;> rfl
@[simp] theorem State.modifyPlayer_resolving (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).resolving = s.resolving := by cases side <;> rfl

/-- 伤害步骤开始时：连锁不变，打开窗口，回合玩家有优先权，正在结算的连锁不变 -/
theorem State.battleStart_ctl (s : State) (b : Attack) :
    (s.battleStart b).chain = s.chain ∧ ((s.battleStart b).priority = .mine ∨ (s.battleStart b).priority = s.priority) ∧
      (s.battleStart b).window.isSome ∧ (s.battleStart b).resolving = s.resolving := by
  unfold State.battleStart State.toDamageCalc
  dsimp only
  split
  · exact ⟨rfl, Or.inr rfl, rfl, rfl⟩
  · exact ⟨rfl, Or.inl rfl, rfl, rfl⟩

/-- 战斗之后（`State.afterBattle`）：没有连锁，回合玩家有优先权；没有打开窗口的话，没有要处理的诱发效果 -/
theorem State.afterBattle_ctl (s : State) (lost : List Lost) (hch : s.chain = []) (hpr : s.priority = .mine) :
    (s.afterBattle lost).chain = [] ∧ (s.afterBattle lost).priority = .mine ∧
      ((s.afterBattle lost).window = none → (s.afterBattle lost).hasPending = false) := by
  unfold State.afterBattle
  split
  · exact ⟨hch, rfl, fun h => by simp [State.openWindow] at h⟩
  · split
    · exact ⟨hch, rfl, fun h => by simp [State.openTriggers] at h⟩
    · rename_i hq
      exact ⟨hch, hpr, fun _ => by simpa using hq⟩

theorem State.afterBattle_resolving (s : State) (lost : List Lost) :
    (s.afterBattle lost).resolving = s.resolving := by
  unfold State.afterBattle
  split
  · rfl
  · split <;> rfl

/-- 连锁结算完之后：没有连锁，回合玩家有优先权；关上了窗口的话，没有要处理的诱发效果 -/
theorem State.afterChain_ctl (s : State) (hch : s.chain = []) (hpr : s.priority = .mine) :
    s.afterChain.chain = [] ∧ s.afterChain.priority = .mine ∧
      (s.afterChain.window = none → s.afterChain.hasPending = false) := by
  unfold State.afterChain
  split
  · exact ⟨hch, rfl, fun h => by simp [State.openTriggers] at h⟩
  · rename_i hp
    have hp' : s.hasPending = false := by simpa using hp
    split
    · exact ⟨hch, hpr, fun _ => hp'⟩
    · rename_i b hb
      split
      · exact ⟨hch, hpr, fun _ => hp'⟩
      · split
        · split
          · obtain ⟨h1, h2, h3, -⟩ := State.battleStart_ctl s b
            exact ⟨h1.trans hch, h2.elim id (·.trans hpr), fun h => by simp [h] at h3⟩
          · exact ⟨hch, hpr, fun _ => hp'⟩
        · split
          · exact ⟨hch, hpr, fun h => by simp [State.toDamageCalc] at h⟩
          · exact ⟨hch, hpr, fun _ => hp'⟩
        · dsimp only
          split
          · exact ⟨(State.strike_frame s b).chain.trans hch, rfl, fun h => by simp [State.openTriggers] at h⟩
          · have hf := State.Frame.concludes (b := b) (a := s.me.monster? b.attacker)
              (d := b.target.bind s.opp.monster?) (State.damageCalc_frame s b)
            exact State.afterBattle_ctl _ _ (hf.chain.trans hch) (hf.priority.trans hpr)
        · have hf := State.Frame.concludes (b := b) (a := s.me.monster? b.attacker)
            (d := b.target.bind s.opp.monster?) ((State.fall_frame s).trans (State.battleBreak_frame _ b))
          exact State.afterBattle_ctl _ _ (hf.chain.trans hch) (hf.priority.trans hpr)
        · exact ⟨hch, hpr, fun _ => hp'⟩

theorem State.afterChain_resolving (s : State) : s.afterChain.resolving = s.resolving := by
  unfold State.afterChain
  split
  · rfl
  · split
    · rfl
    · rename_i b _
      split
      · rfl
      · split
        · split
          · exact (State.battleStart_ctl s b).2.2.2
          · rfl
        · split <;> rfl
        · dsimp only
          split
          · exact (State.strike_frame s b).resolving
          · exact (State.afterBattle_resolving _ _).trans
              (State.Frame.concludes (State.damageCalc_frame s b)).resolving
        · exact (State.afterBattle_resolving _ _).trans
            (State.Frame.concludes ((State.fall_frame s).trans (State.battleBreak_frame _ b))).resolving
        · rfl

/-- 召唤之际的窗口关上之后：没有连锁，回合玩家有优先权；关上了窗口的话，没有要处理的诱发效果 -/
theorem State.finishSummon_ctl (s : State) (hch : s.chain = []) (hpr : s.priority = .mine)
    (hr : s.resolving = none) (ids : List Nat) (kind : SumKind) (later fires : List Pend) :
    (s.finishSummon ids kind later fires).resolving = none ∧ (s.finishSummon ids kind later fires).chain = [] ∧
      (s.finishSummon ids kind later fires).priority = .mine ∧
      ((s.finishSummon ids kind later fires).window = none →
        (s.finishSummon ids kind later fires).hasPending = false) := by
  have hA : ∀ t : State, t.chain = [] → t.priority = .mine → t.resolving = none →
      (t.addPending later).afterChain.resolving = none ∧ (t.addPending later).afterChain.chain = [] ∧
      (t.addPending later).afterChain.priority = .mine ∧
      ((t.addPending later).afterChain.window = none → (t.addPending later).afterChain.hasPending = false) := by
    intro t h1 h2 h3
    obtain ⟨a, b, c⟩ := State.afterChain_ctl (t.addPending later) h1 h2
    exact ⟨(State.afterChain_resolving _).trans h3, a, b, c⟩
  cases kind with
  | normal | again =>
    simp only [State.finishSummon]
    split
    · exact hA s hch hpr hr
    · exact ⟨hr, hch, rfl, fun h => by simp [State.summonSuccess, State.openWindow] at h⟩
  | flip =>
    simp only [State.finishSummon]
    split
    · exact hA s hch hpr hr
    · exact ⟨hr, hch, rfl, fun h => by simp [State.openWindow] at h⟩
  | special sps =>
    simp only [State.finishSummon]
    split
    · exact hA _ hch hpr hr
    · exact ⟨hr, hch, rfl, fun h => by simp [State.openWindow] at h⟩

/-- 结算连锁的结果：要么结算完了（没有连锁，回合玩家有优先权；关上了窗口的话，没有要处理的诱发效果），
要么停在要选卡的一环上（窗口不变，剩下的连锁是原来的连锁的一部分） -/
theorem State.resolveFrom_ctl (ls : List Link) : ∀ (s : State) (neg : List Nat),
    ((s.resolveFrom neg ls).resolving = none ∧ (s.resolveFrom neg ls).chain = [] ∧
      (s.resolveFrom neg ls).priority = .mine ∧
      ((s.resolveFrom neg ls).window = none → (s.resolveFrom neg ls).hasPending = false)) ∨
    ((s.resolveFrom neg ls).resolving.isSome = true ∧ (s.resolveFrom neg ls).window = s.window ∧
      (s.resolveFrom neg ls).chain <:+ ls) := by
  induction ls with
  | nil =>
    intro s neg
    left
    simp only [State.resolveFrom]
    split
    · exact State.finishSummon_ctl _ rfl rfl rfl _ _ _ _
    · obtain ⟨h1, h2, h3⟩ := State.afterChain_ctl
        { s with chain := [], window := none, priority := .mine, passes := 0, resolving := none, graveOut := [],
                 banOut := [], leaving := [], noTrapChain := false } rfl rfl
      exact ⟨State.afterChain_resolving _, h1, h2, h3⟩
  | cons l ls ih =>
    intro s neg
    rw [State.resolveFrom_cons]
    split
    · exact Or.inr ⟨rfl, rfl, List.suffix_refl _⟩
    · have hf := State.resolveLink_frame { s with chain := l :: ls } neg ls.length l
      rcases ih ({ s with chain := l :: ls }.resolveLink neg ls.length l).1
        ({ s with chain := l :: ls }.resolveLink neg ls.length l).2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, h.2.1.trans hf.window, h.2.2.trans (List.suffix_cons _ _)⟩

/-- 从局面良好、窗口开着的局面结算连锁的一部分 `ls`（原来的连锁的一部分），之后局面还是良好的 -/
theorem State.resolveFrom_WF {s : State} {neg : List Nat} {ls : List Link} (hs : s.WF) (hls : ls <:+ s.chain)
    (hw : s.window.isSome = true) : (s.resolveFrom neg ls).WF := by
  rcases State.resolveFrom_ctl ls s neg with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2⟩
  · exact ⟨fun hw => ⟨h1, h2, h3 hw⟩, h1 ▸ List.Pairwise.nil, by rw [h1]; simp, fun _ _ => by rw [h1]; simp,
      fun h => by rw [h0] at h; contradiction⟩
  · have hsub := h2.trans hls
    refine ⟨fun hw' => ?_, hs.chain.sublist hsub.sublist, fun l hl => hs.trigSpeed l (hsub.subset hl),
      fun hr => by rw [hr] at h0; contradiction, fun _ => by rw [h1]; exact hw⟩
    rw [h1] at hw'
    rw [hw'] at hw
    contradiction

theorem State.pass_WF {s x : State} (hs : s.WF) (h : s.pass = some x) : x.WF := by
  unfold State.pass at h
  split at h
  · contradiction
  · rename_i w hw
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun h' => by simp [hw] at h', hs.chain, hs.trigSpeed, hs.pend, fun _ => by simp [hw]⟩
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ms, hp⟩ := s.markCombo_eq
      show (s.markCombo.resolveFrom [] s.chain).WF
      rw [hp]
      exact State.resolveFrom_WF (s := { s with me := { s.me with monsters := ms } })
        ⟨hs.idle, hs.chain, hs.trigSpeed, hs.pend, hs.paused⟩
        (List.suffix_refl _) (by simp [hw])

/-- 速度 1 的卡（通常魔法、从手卡发动的起动效果）只能在开放状态下发动 -/
theorem CardKind.speed_one {s : State} {who : Side} {fromHand : Bool} {k : CardKind}
    (hk : k.speed < 2) (ht : s.timingOk who fromHand k = true) : s.window = none := by
  cases k with
  | monster spec =>
    rcases h : spec.handTrap with _ | ⟨tr, e⟩
    · simp [CardKind.speed, h] at hk
    · cases tr <;> simp_all [CardKind.speed, State.timingOk, State.triggerOk, State.isOpen]
  | trap c _ _ _ _ => cases c <;> simp [CardKind.speed] at hk
  | spell q _ _ _ =>
    cases q <;> simp [CardKind.speed] at hk <;> simp_all [State.timingOk, State.isOpen]

theorem State.pushLink_WF {s : State} {fromHand : Bool} {i : Nat} {c : Card} {e : Effect}
    {r : Option Ref} {src : Option Nat} {t : Option Target} {d : List Nat} (hs : s.WF)
    (hc : s.canActivate fromHand i c t d = true) : (s.pushLink fromHand i c e r src d).WF := by
  simp only [State.canActivate, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ht⟩, hsp⟩, -⟩, -⟩, -⟩ := hc
  refine ⟨fun h => by simp [State.pushLink] at h, ?_, ?_, fun _ h => by simp [State.pushLink] at h,
    fun _ => by simp [State.pushLink]⟩
  rotate_left
  · intro l hl htr
    simp only [State.pushLink, List.mem_cons] at hl
    rcases hl with rfl | hl
    · simp at htr
    · exact hs.trigSpeed l hl htr
  simp only [State.pushLink]
  refine List.Pairwise.cons ?_ hs.chain
  intro l' hl'
  have hok := hs.chain
  cases hch : s.chain with
  | nil => rw [hch] at hl'; contradiction
  | cons h tl =>
    rw [hch] at hl' hok
    have htop : s.topSpeed = h.speed := by simp [State.topSpeed, hch]
    refine ⟨?_, Or.inl ?_⟩
    · show l'.speed ≤ c.kind.speed
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · omega
      · have := ((List.pairwise_cons.mp hok).1 l' hl').1
        omega
    · show 2 ≤ c.kind.speed
      apply Classical.byContradiction
      intro hlt
      have hw := CardKind.speed_one (Nat.lt_of_not_le hlt) ht
      have := (hs.idle hw).1
      rw [hch] at this
      contradiction

theorem State.quickEffect_WF {s x : State} {i : Nat} {t : Option Target} {ds : List Nat} (hs : s.WF)
    (h : s.quickEffect i t ds = some x) : x.WF := by
  obtain ⟨-, -, hsp, hp, hw, -, -, -, l, hch, hl, htr, -, -, -⟩ := State.quickEffect_spec h
  refine ⟨fun h' => by simp [hw] at h', ?_, ?_, fun _ h' => absurd hp h', fun _ => by simp [hw]⟩
  · rw [hch]
    refine List.Pairwise.cons ?_ hs.chain
    intro l' hl'
    refine ⟨?_, Or.inl (by omega)⟩
    have hok := hs.chain
    cases hc : s.chain with
    | nil => rw [hc] at hl'; contradiction
    | cons hd tl =>
      rw [hc] at hl' hok
      have htop : s.topSpeed = hd.speed := by simp [State.topSpeed, hc]
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · omega
      · have := ((List.pairwise_cons.mp hok).1 l' hl').1
        omega
  · intro l' hl' htr'
    rw [hch, List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · simp [htr] at htr'
    · exact hs.trigSpeed l' hl' htr'

/-- 墓地的卡的位置跟着变，不改变各环的速度和是不是诱发效果，所以连锁还是合法的 -/
theorem ChainOk.leaveGrave {ls : List Link} (side : Side) (j : Nat) (h : ChainOk ls) :
    ChainOk (ls.map (Link.leaveGrave side j)) :=
  List.pairwise_map.2 (h.imp fun h => h)

theorem State.activateGrave_WF {s x : State} {i : Nat} {t : Option Target} {d : List Nat} (hs : s.WF)
    (h : s.activateGrave i t d = some x) : x.WF := by
  obtain ⟨-, -, hp, hw, -, -, -, l, hch, hsp, h1, hge, htr, -, -, -⟩ := State.activateGrave_spec h
  refine ⟨fun h' => by simp [hw] at h', ?_, ?_, fun _ h' => absurd hp h', fun _ => by simp [hw]⟩
  · rw [hch]
    refine List.Pairwise.cons ?_ (ChainOk.leaveGrave _ _ hs.chain)
    intro l' hl'
    obtain ⟨l'', hl'', rfl⟩ := List.mem_map.1 hl'
    cases hc : s.chain with
    | nil => rw [hc] at hl''; contradiction
    | cons hd tl =>
      have hok := hs.chain
      rw [hc] at hl'' hok
      have htop : s.topSpeed = hd.speed := by simp [State.topSpeed, hc]
      by_cases h2 : l.speed = 1
      · have := (hs.idle (h1 h2)).1
        rw [hc] at this
        contradiction
      · refine ⟨?_, Or.inl (by omega)⟩
        show l''.speed ≤ l.speed
        simp only [List.mem_cons] at hl''
        rcases hl'' with rfl | hl''
        · omega
        · have := ((List.pairwise_cons.mp hok).1 l'' hl'').1
          omega
  · intro l' hl' htr'
    rw [hch, List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · simp [htr] at htr'
    · obtain ⟨l'', hl'', rfl⟩ := List.mem_map.1 hl'
      exact hs.trigSpeed l'' hl'' htr'

/-- 发动把自己特殊召唤的效果（只能是连锁 1）保持局面良好 -/
theorem State.rise_WF {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat} (hs : s.WF)
    (h : s.rise g i t d = some x) : x.WF := by
  obtain ⟨-, -, ho, hp, hw, -, -, -, l, hch, -, htr, -⟩ := State.rise_spec h
  simp only [State.isOpen, Option.isNone_iff_eq_none] at ho
  have hc := (hs.idle ho).1
  refine ⟨fun h' => by simp [hw] at h', ?_, ?_, fun _ h' => absurd hp h', fun _ => by simp [hw]⟩
  · rw [hch, hc]
    exact List.pairwise_singleton _ _
  · intro l' hl' htr'
    rw [hch, hc, List.mem_singleton] at hl'
    subst hl'
    simp [htr] at htr'

theorem State.activateFrom_WF {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} (hs : s.WF) (h : s.activateFrom fromHand i t d = some x) : x.WF := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · unfold State.activateCard at h
    split at h
    · contradiction
    · split at h
      · rename_i hc
        split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Option.some.injEq] at h
            subst h
            exact State.pushLink_WF hs hc
      · contradiction

@[simp] theorem State.toGrave_window (s : State) (side : Side) (ms : List Monster) (b d : Bool)
    (why : Gone) : (s.toGrave side ms b d why).window = s.window := by simp [State.toGrave, State.addPending]
@[simp] theorem State.toGrave_chain (s : State) (side : Side) (ms : List Monster) (b d : Bool)
    (why : Gone) : (s.toGrave side ms b d why).chain = s.chain := by simp [State.toGrave, State.addPending]
@[simp] theorem State.toGrave_priority (s : State) (side : Side) (ms : List Monster) (b d : Bool)
    (why : Gone) : (s.toGrave side ms b d why).priority = s.priority := by simp [State.toGrave, State.addPending]

/-- 回合玩家的动作不改变连锁；之后没有响应窗口的话，优先权也不变，并且没有要处理的诱发效果 -/
theorem State.turnAction_ctl {s x : State} {a : Action} (hp : s.pending = []) (h : s.turnAction a = some x)
    (hi : ∀ i ts t, a ≠ .ignite i ts t) (hsc : ∀ i, a ≠ .scale i) (hri : ∀ g i t d, a ≠ .rise g i t d) :
    x.chain = s.chain ∧ (x.window = none → x.priority = s.priority ∧ x.hasPending = false) := by
  cases a with
  | ignite i ts t => exact absurd rfl (hi i ts t)
  | scale i => exact absurd rfl (hsc i)
  | rise g i t d => exact absurd rfl (hri g i t d)
  | extraSummon i ts d =>
    obtain ⟨-, t, m, _, b, ps, hf, -, rfl⟩ := State.extraSummon_post h
    split
    · exact ⟨hf.chain, fun hw => by simp [State.beginSummon] at hw⟩
    · exact ⟨hf.chain, fun hw => by simp [State.openWindow] at hw⟩
  | proc i d cs =>
    obtain ⟨-, t, m, _, b, hf, -, rfl⟩ := State.procSummon_post h
    split
    · exact ⟨hf.chain, fun hw => by simp [State.beginSummon] at hw⟩
    · exact ⟨hf.chain, fun hw => by simp [State.openWindow] at hw⟩
  | pendulum hs up =>
    obtain ⟨h1, h2, -⟩ := State.pendulum_ctl (s := s) h
    exact ⟨h1, fun hw => by simp [hw] at h2⟩
  | summon i ts | set i ts =>
    simp only [State.turnAction, State.normalSummon] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            split
            · split
              · simp [State.beginSummon, State.detach, State.dropSpellTraps, State.addPending, State.releaseWith,
                  State.missTiming]
              · simp [State.summonSuccess, State.openWindow, State.addPending, State.detach, State.dropSpellTraps,
                  State.releaseWith, State.missTiming]
            · split
              · simp [State.openTriggers, State.detach, State.dropSpellTraps, State.addPending, State.releaseWith,
                  State.missTiming]
              · rename_i hq
                refine ⟨by simp [State.detach, State.dropSpellTraps, State.addPending, State.releaseWith,
                  State.missTiming], fun _ => ⟨?_, by simpa using hq⟩⟩
                simp [State.detach, State.dropSpellTraps, State.addPending, State.releaseWith, State.missTiming]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | again i =>
    obtain ⟨m, -, -, -, -, -, -, -, hx⟩ := State.again_spec h
    dsimp only at hx
    split at hx <;> subst hx
    · simp [State.beginSummon]
    · simp [State.summonSuccess, State.openWindow, State.addPending]
  | changePosition i =>
    simp only [State.turnAction, State.changePosition] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        split
        · split
          · simp [State.beginSummon]
          · simp [State.openWindow, State.addPending]
        · refine ⟨by simp, fun _ => ⟨by simp, ?_⟩⟩
          simp [State.hasPending, hp]
      · contradiction
    · contradiction
  | attack i t =>
    simp only [State.turnAction, State.attack] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp [State.openWindow]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | toBattle =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [State.openWindow]
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ => ⟨rfl, by simp [State.hasPending, State.endBattlePhase, State.modifyPlayer, hp]⟩⟩
    · contradiction
  | pass | activate _ _ | activateSet _ _ | quick _ _ _ | activateGrave _ _ _ | trigger _ _ | choose _ =>
    simp [State.turnAction] at h

@[simp] theorem State.toGrave_resolving (s : State) (side : Side) (ms : List Monster) (b d : Bool)
    (why : Gone) : (s.toGrave side ms b d why).resolving = s.resolving := by simp [State.toGrave, State.addPending]

/-- 回合玩家的动作不会让连锁停下来 -/
theorem State.turnAction_resolving {s x : State} {a : Action} (h : s.turnAction a = some x) :
    x.resolving = s.resolving := by
  cases a with
  | ignite i ts t => exact (State.ignite_spec h).2.2.2.2.2.2.1
  | rise g i t d => exact (State.rise_spec h).2.2.2.2.2.2.2.1
  | extraSummon i ts d =>
    obtain ⟨-, t, m, _, b, ps, hf, -, rfl⟩ := State.extraSummon_post h
    split <;> exact hf.resolving
  | proc i d cs =>
    obtain ⟨-, t, m, _, b, hf, -, rfl⟩ := State.procSummon_post h
    split <;> exact hf.resolving
  | pendulum hs up => exact (State.pendulum_ctl (s := s) h).2.2.1
  | scale i =>
    obtain ⟨c, -, -, -, -, -, -, rfl⟩ := State.activateScale_spec h
    rfl
  | summon i ts | set i ts =>
    simp only [State.turnAction, State.normalSummon] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            split
            · split
              · simp [State.beginSummon, State.detach, State.dropSpellTraps, State.addPending, State.releaseWith,
                  State.missTiming]
              · simp [State.summonSuccess, State.openWindow, State.addPending, State.detach, State.dropSpellTraps,
                  State.releaseWith, State.missTiming]
            · split <;>
                simp [State.openTriggers, State.detach, State.dropSpellTraps, State.addPending, State.releaseWith,
                  State.missTiming]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | again i =>
    obtain ⟨m, -, -, -, -, -, -, -, hx⟩ := State.again_spec h
    dsimp only at hx
    split at hx <;> subst hx
    · simp [State.beginSummon]
    · simp [State.summonSuccess, State.openWindow, State.addPending]
  | changePosition i =>
    simp only [State.turnAction, State.changePosition] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        split
        · split
          · simp [State.beginSummon]
          · simp [State.openWindow, State.addPending]
        · simp
      · contradiction
    · contradiction
  | attack i t =>
    simp only [State.turnAction, State.attack] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp [State.openWindow]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | toBattle =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [State.openWindow]
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · contradiction
  | pass | activate _ _ | activateSet _ _ | quick _ _ _ | activateGrave _ _ _ | trigger _ _ | choose _ =>
    simp [State.turnAction] at h

theorem State.WF.afterPend {t : State} (h : t.WF) : t.afterPend.WF := by
  unfold State.afterPend
  split
  · refine ⟨fun hw => ?_, h.chain, h.trigSpeed, h.pend, h.paused⟩
    obtain ⟨h1, -, h3⟩ := h.idle hw
    exact ⟨h1, by simp [h1], h3⟩
  · exact h

/-- 处理诱发的效果：发动的话，诱发效果（速度 1）加入只有诱发效果的连锁 -/
theorem State.pendStep_WF {s x : State} {p : Pend} {ps : List Pend} {a : Action} (hs : s.WF)
    (hr : s.resolving = none) (hp : s.pending = p :: ps) (hg : s.gameOver = false)
    (h : s.pendStep p ps a = some x) : x.WF := by
  have hw : s.window ≠ none := fun hw => by
    have := (hs.idle hw).2.2
    simp [State.hasPending, hp, hg] at this
  have hpe : s.pending ≠ [] := by simp [hp]
  cases a with
  | trigger k t =>
    simp only [State.pendStep] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine State.WF.afterPend ⟨fun h => absurd ((State.spend_frame s _ _).window.symm.trans h) hw, ?_, ?_, ?_,
            fun h => by rw [(State.spend_frame s _ _).resolving] at h; simp [hr] at h⟩
          · refine List.Pairwise.cons (fun l' hl' => ?_) hs.chain
            have ht := hs.pend hr hpe l' hl'
            have hsp := hs.trigSpeed l' hl' ht
            exact ⟨by simp [hsp], Or.inr ⟨rfl, ht⟩⟩
          · intro l hl htr
            simp only [List.mem_cons] at hl
            rcases hl with rfl | hl
            · rfl
            · exact hs.trigSpeed l hl htr
          · intro _ _ l hl
            simp only [List.mem_cons] at hl
            rcases hl with rfl | hl
            · rfl
            · exact hs.pend hr hpe l hl
        · contradiction
      · contradiction
    · contradiction
  | pass =>
    simp only [State.pendStep] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact State.WF.afterPend ⟨fun h => absurd h hw, hs.chain, hs.trigSpeed, fun _ _ => hs.pend hr hpe,
        fun h => by simp [hr] at h⟩
    · contradiction
  | _ => simp [State.pendStep] at h

/-- 双方都要选的效果的第二步（`Link.next`）：发动的一方、速度、是不是诱发效果都和第一步一样 -/
theorem Link.next_same {l k : Link} (h : l.next = some k) :
    k.who = l.who ∧ k.card = l.card ∧ k.speed = l.speed ∧ k.trig = l.trig ∧ k.mon = l.mon := by
  unfold Link.next at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

/-- 选好卡的一环和选之前的只差选好的卡 -/
theorem State.chooseFor_same {s : State} {l k : Link} {t : Option Target} (h : s.chooseFor l t = some k) :
    k = { l with ref := k.ref } := by
  unfold State.chooseFor at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · contradiction

/-- 选卡：选好的一环结算，然后接着结算剩下的连锁 -/
theorem State.chooseStep_WF {s x : State} {neg : List Nat} {t : Option Target} (hs : s.WF)
    (hr : s.resolving.isSome = true) (h : s.chooseStep neg t = some x) : x.WF := by
  have hw := hs.paused hr
  unfold State.chooseStep at h
  split at h
  · rename_i l ls hch
    split at h
    · rename_i l' hl
      simp only [Option.some.injEq] at h
      subst h
      have hl' := State.chooseFor_same hl
      unfold State.goOn
      split
      · -- 还要对方再选：这一环换成第二步，速度这些不变
        rename_i k hk
        obtain ⟨-, -, h2, h3, -⟩ := Link.next_same hk
        have h2' : k.speed = l.speed := by rw [h2, hl']
        have h3' : k.trig = l.trig := by rw [h3, hl']
        have hc := hs.chain
        have ht := hs.trigSpeed
        rw [hch] at hc ht
        refine ⟨fun h => ?_, ?_, ?_, fun h => ?_, fun _ => hw⟩
        · rw [show s.window = none from h] at hw
          contradiction
        · exact ChainOk.congr h2' h3' hc
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [h2', h3']
            exact ht l List.mem_cons_self
          · exact ht x (List.mem_cons_of_mem _ hx)
        · rw [show s.resolving = none from h] at hr
          contradiction
      have hf := State.resolveLink_frame s neg ls.length l'
      have hu : (s.resolveLink neg ls.length l').1.WF := by
        refine ⟨fun h => ?_, by rw [hf.chain]; exact hs.chain, fun l hl => hs.trigSpeed l (hf.chain ▸ hl),
          fun h => ?_, fun _ => by rw [hf.window]; exact hw⟩
        · rw [hf.window] at h
          rw [h] at hw
          contradiction
        · rw [hf.resolving] at h
          rw [h] at hr
          contradiction
      refine State.resolveFrom_WF hu ?_ (by rw [hf.window]; exact hw)
      rw [hf.chain, hch]
      exact List.suffix_cons _ _
    · contradiction
  · contradiction

/-- 恢复控制权（`State.adjust`）保持局面良好：诱发了效果、没有打开着的窗口的话打开一个 -/
theorem State.WF.adjust {s : State} (hs : s.WF) (dmg : Bool) : (s.adjust dmg).WF := by
  have h : s.SameCtl (s.regrip (!s.chain.isEmpty)).outcast :=
    State.SameCtl.trans (State.SameCtl.regrip s (!s.chain.isEmpty)) (State.SameCtl.refl _)
  have hp : s.chain ≠ [] → (s.regrip (!s.chain.isEmpty)).outcast.pending = s.pending := fun hc => by
    have h1 : (!s.chain.isEmpty) = true := by cases h : s.chain <;> simp_all
    rw [h1]; exact State.regrip_wait_pending s
  have hpend : ∀ l ∈ s.chain, s.resolving = none → (s.regrip (!s.chain.isEmpty)).outcast.pending ≠ [] →
      l.trig.isSome = true := fun l hl hr hne =>
    hs.pend hr (by rw [← hp (List.ne_nil_of_mem hl)]; exact hne) l hl
  unfold State.adjust
  dsimp only
  split
  · refine ⟨fun hw => by simp [State.openTriggers] at hw, ?_, ?_, ?_, fun _ => rfl⟩
    · exact Eq.mpr (congrArg ChainOk h.2.1) hs.chain
    · exact fun l hl => hs.trigSpeed l (h.2.1 ▸ hl)
    · exact fun hr hne l hl => hpend l (h.2.1 ▸ hl) (h.2.2.2.1 ▸ hr) hne
  · rename_i hn
    refine ⟨fun hw => ?_, Eq.mpr (congrArg ChainOk h.2.1) hs.chain, fun l hl => hs.trigSpeed l (h.2.1 ▸ hl),
      fun hr hne l hl => hpend l (h.2.1 ▸ hl) (h.2.2.2.1 ▸ hr) hne, fun hr => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hs.idle (h.1 ▸ hw)
      refine ⟨h.2.1.trans h1, h.2.2.2.2.1.trans h2, ?_⟩
      simpa [hw] using hn
    · rw [h.1]
      exact hs.paused (h.2.2.2.1 ▸ hr)

/-- **每一步都保持局面良好**：任何一方的任何合法动作之后，连锁仍然合法 -/
theorem State.step_WF {s s' : State} {a : Action} (hs : s.WF) (h : s.step a = some s') : s'.WF := by
  have hg := State.step_gameOver h
  obtain ⟨u, hc, rfl⟩ := State.step_core h
  refine State.WF.adjust ?_ _
  cases hr : s.resolving with
  | some neg =>
    cases a with
    | choose t =>
      simp only [State.stepCore, hr] at hc
      exact State.chooseStep_WF hs (by simp [hr]) hc
    | _ => simp [State.stepCore, hr] at hc
  | none =>
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at hc
    exact State.pendStep_WF hs hr hp hg hc
  | nil =>
    replace hc := State.stepCore_main hr hp hc
    cases a with
    | pass => exact State.pass_WF hs hc
    | activate i t => exact State.activateFrom_WF hs hc
    | activateSet i t => exact State.activateFrom_WF hs hc
    | quick i t ds => exact State.quickEffect_WF hs hc
    | activateGrave i t d => exact State.activateGrave_WF hs hc
    | trigger k t => simp [State.stepMain] at hc
    | choose t => simp [State.stepMain] at hc
    | ignite i ts t =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i ho
        simp only [Bool.and_eq_true, beq_iff_eq, State.isOpen, Option.isNone_iff_eq_none] at ho
        obtain ⟨hch, -, -⟩ := hs.idle ho.1
        simp only [State.turnAction] at hc
        obtain ⟨-, -, -, hpe, hw, -, -, l, hl, hsp, htr, -, -⟩ := State.ignite_spec hc
        rw [hch] at hl
        refine ⟨fun h => by rw [hw] at h; contradiction, by rw [hl]; exact List.pairwise_singleton _ _, ?_,
          fun _ h => absurd hpe h, fun _ => by rw [hw]; rfl⟩
        intro l' hl' _
        rw [hl, List.mem_singleton] at hl'
        rw [hl']; exact hsp
      · contradiction
    | rise g i t d =>
      simp only [State.stepMain] at hc
      split at hc
      · exact State.rise_WF hs hc
      · contradiction
    | scale i =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i ho
        simp only [Bool.and_eq_true, beq_iff_eq, State.isOpen, Option.isNone_iff_eq_none] at ho
        obtain ⟨hch, -, -⟩ := hs.idle ho.1
        simp only [State.turnAction] at hc
        obtain ⟨c, -, -, -, -, -, -, rfl⟩ := State.activateScale_spec hc
        refine ⟨fun h => by simp at h, by rw [hch]; exact List.pairwise_singleton _ _, ?_,
          fun _ h => absurd hp h, fun _ => rfl⟩
        intro l' hl' ht
        rw [hch, List.mem_singleton] at hl'
        rw [hl'] at ht; simp at ht
      · contradiction
    | _ =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i ho
        simp only [Bool.and_eq_true, beq_iff_eq, State.isOpen, Option.isNone_iff_eq_none] at ho
        obtain ⟨hch, hpr, -⟩ := hs.idle ho.1
        obtain ⟨h1, h2⟩ := State.turnAction_ctl hp hc (by intro _ _ _ h; cases h) (by intro _ h; cases h)
          (by intro _ _ _ _ h; cases h)
        have h4 := State.turnAction_resolving hc
        refine ⟨fun hw => ⟨h1.trans hch, (h2 hw).1.trans hpr, (h2 hw).2⟩, by rw [h1, hch]; exact List.Pairwise.nil,
          by rw [h1, hch]; simp, fun _ _ => by rw [h1, hch]; simp, fun h => by rw [h4, hr] at h; contradiction⟩
      · contradiction

theorem State.run_WF {s t : State} {as : List Action} (hs : s.WF) (h : s.run as = some t) : t.WF := by
  induction as generalizing s with
  | nil =>
    simp only [State.run, Option.some.injEq] at h
    exact h ▸ hs
  | cons a as ih =>
    obtain ⟨s', h1, h2⟩ := State.run_cons h
    exact ih (State.step_WF hs h1) h2

/-- **连锁的咒文速度**：从摆好的残局出发，不管双方怎么连锁，后加入的每一环的速度都不低于它下面的那一环，
并且至少是 2（通常魔法不能连锁，也不能被当成连锁 2 以上发动）；只有诱发效果接在诱发效果上面时可以是 1 -/
theorem State.run_chain_speeds {s t : State} {as : List Action} (hs : s.WF) (h : s.run as = some t) :
    ∀ l l' rest, t.chain = l :: l' :: rest →
      l'.speed ≤ l.speed ∧ (2 ≤ l.speed ∨ (l.trig.isSome ∧ l'.trig.isSome)) := by
  intro l l' rest hc
  have := (State.run_WF hs h).chain
  rw [hc] at this
  exact (List.pairwise_cons.mp this).1 l' (List.mem_cons_self ..)

/-- **对方总是有合法的动作**：轮到对方行动时（有优先权，或者要处理对方的诱发效果），一定是在响应窗口里，
总有合法的动作：放弃（有必发的诱发即时效果能发动的话，发动它），或者不发动选发效果、发动必发效果。
所以「对方怎么应对都输」的证明里，对方至少有一种应对，不是空洞的。 -/
theorem State.opp_has_move {s : State} (hs : s.WF) (hp : s.actor = .opp) (hg : s.gameOver = false) :
    ∃ a s', s.step a = some s' := by
  apply State.has_move hp _ hg
  cases hr : s.resolving with
  | some neg => exact hs.paused (by simp [hr])
  | none =>
  cases hw : s.window with
  | none =>
    obtain ⟨-, hpr, hpe⟩ := hs.idle hw
    unfold State.actor at hp
    rw [hr] at hp
    simp only at hp
    cases hq : s.pending with
    | nil => rw [hq] at hp; simp only at hp; rw [hpr] at hp; contradiction
    | cons q qs => simp [State.hasPending, hq, hg] at hpe
  | some _ => rfl

/-! ## 诱发效果 -/

/-- **诱发效果先处理**：有诱发了的效果要处理时（连锁没有停下来等着选卡），唯一合法的动作是发动其中的
某一个（`trigger`），或者不发动排在最前面的那个（`pass`）：不能召唤、攻击，也不能发动别的卡 -/
theorem State.step_pending {s s' : State} {a : Action} (hr : s.resolving = none) (hp : s.pending ≠ [])
    (h : s.step a = some s') : a = .pass ∨ ∃ k t, a = .trigger k t := by
  obtain ⟨u, hc, -⟩ := State.step_core h
  cases hq : s.pending with
  | nil => exact absurd hq hp
  | cons p ps =>
    rw [State.stepCore_cons hr hq] at hc
    exact (State.pendStep_keeps hc).2

/-- **发动或者不发动之后，那个效果离开队列，其余的顺序不变**：不发动的只能是排在最前面的那个；
发动的可以是任何一个和它**同一类**的效果（同一方的，都是必发或者都是选发）——
同一类的几个效果组成连锁的顺序由控制者决定，不同类的顺序由规则决定（见 `segoc_sorted`） -/
theorem State.step_pending_pop {s s' : State} {a : Action} {p : Pend} {ps : List Pend}
    (hr : s.resolving = none) (hp : s.pending = p :: ps) (hc : s.stepCore a = some s') :
    (a = .pass ∧ s'.pending = ps) ∨
      ∃ k t q, a = .trigger k t ∧ (p :: ps)[k]? = some q ∧ p.sameClass q = true ∧
        s'.pending = (p :: ps).eraseIdx k := by
  rw [State.stepCore_cons hr hp] at hc
  have hap : ∀ u : State, u.afterPend.pending = u.pending := fun u => by unfold State.afterPend; split <;> rfl
  cases a with
  | trigger k t =>
    simp only [State.pendStep] at hc
    split at hc
    · rename_i q hq
      split at hc
      · rename_i hcl
        split at hc
        · simp only [Option.some.injEq] at hc
          subst hc
          exact Or.inr ⟨k, t, q, rfl, hq, hcl, hap _⟩
        · contradiction
      · contradiction
    · contradiction
  | pass =>
    simp only [State.pendStep] at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      exact Or.inl ⟨rfl, hap _⟩
    · contradiction
  | _ => simp [State.pendStep] at hc

/-- **同一类的诱发效果，由控制者决定顺序**：和排在最前面的效果同一类的**任何一个**效果，现在能发动的话，
都可以先发动，加入连锁 -/
theorem State.trigger_any_order {s : State} {p q : Pend} {ps : List Pend} {k : Nat} {t : Option Target}
    {r : Option Ref} (hg : s.gameOver = false) (hr : s.resolving = none) (hp : s.pending = p :: ps)
    (hq : (p :: ps)[k]? = some q) (hc : p.sameClass q = true) (ht : s.trigRef q t = some r) :
    ∃ s', s.step (.trigger k t) = some s' ∧
      s'.chain = { who := q.who, card := none, effect := q.effect.toEffect.named q.mon, speed := 1, isTrap := false,
                   ref := q.effect.selfRef q.self r, trig := some q.effect, mon := q.mon, onSummon := q.onSummon,
                   negated := s.negatedMon q.mon, spellFx := q.spellFx } :: s.chain := by
  have hap : ∀ u : State, u.afterPend.chain = u.chain := fun u => by unfold State.afterPend; split <;> rfl
  refine ⟨({ s.modifyPlayer q.who (·.spend q.effect.units) with
                    pending := (p :: ps).eraseIdx k,
                    chain := { who := q.who, card := none, effect := q.effect.toEffect.named q.mon, speed := 1,
                               isTrap := false, ref := q.effect.selfRef q.self r, trig := some q.effect,
                               mon := q.mon, onSummon := q.onSummon, negated := s.negatedMon q.mon,
                               spellFx := q.spellFx } :: s.chain,
                    used := if q.once then (q.who, q.name, .trigger) :: s.used else s.used } : State).afterPend.adjust
      s.battle.isSome, ?_, (State.adjust_chain _ _).trans (hap _)⟩
  unfold State.step
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  rw [State.stepCore_cons hr hp]
  simp only [State.pendStep, hq, hc, ↓reduceIte, ht, Option.map_some]

/-- **诱发效果用掉的次数**：发动的效果会让局面变大的话（`Effect.units`：以墓地的怪兽为对象特殊召唤、加入手卡，
回到手卡……），控制者这回合还能发动这样的效果的次数要够用，发动之后少了这么多；别的效果用掉 0 次 -/
theorem State.trigger_spends {s x : State} {p q : Pend} {ps : List Pend} {k : Nat} {t : Option Target}
    (hr : s.resolving = none) (hp : s.pending = p :: ps) (hq : (p :: ps)[k]? = some q)
    (h : s.stepCore (.trigger k t) = some x) :
    (x.player q.who).effectsLeft + q.effect.units = (s.player q.who).effectsLeft := by
  rw [State.stepCore_cons hr hp] at h
  simp only [State.pendStep, hq] at h
  split at h
  · split at h
    · rename_i r hu
      simp only [Option.some.injEq] at h
      subst h
      have h1 := State.trigRef_units hu
      have : ∀ u : State, u.afterPend.player q.who = u.player q.who := fun u => by
        unfold State.afterPend; split <;> rfl
      rw [this]
      have h2 : ((s.modifyPlayer q.who (·.spend q.effect.units)).player q.who).effectsLeft =
          (s.player q.who).effectsLeft - q.effect.units := by cases q.who <;> rfl
      show ((s.modifyPlayer q.who (·.spend q.effect.units)).player q.who).effectsLeft + _ = _
      omega
    · contradiction
  · contradiction

/-- **必发的诱发效果不能不发动**：排在最前面的是必发效果、现在能发动的话，不发动（`pass`）不合法 -/
theorem State.mandatory_trigger {s : State} {p : Pend} {ps : List Pend} (hr : s.resolving = none)
    (hp : s.pending = p :: ps) (hm : p.optional = false) (hc : s.canTrigger p = true) : s.step .pass = none := by
  unfold State.step
  split
  · rfl
  · rw [State.stepCore_cons hr hp]
    simp [State.pendStep, hm, hc]

/-- **1 回合只能使用 1 次**：这回合已经用过的效果不能再发动（同时诱发的两只三眼怪只有一只能检索） -/
theorem State.once_per_turn {s : State} {p q : Pend} {ps : List Pend} {k : Nat} (hr : s.resolving = none)
    (hp : s.pending = p :: ps) (hq : (p :: ps)[k]? = some q) (hu : s.usedUp q = true) (t : Option Target) :
    s.step (.trigger k t) = none := by
  unfold State.step
  split
  · rfl
  · rw [State.stepCore_cons hr hp]
    simp [State.pendStep, hq, State.trigRef, hu]

/-- 这回合已经用过的效果，即使是必发效果，也可以不发动 -/
theorem State.once_skip {s : State} {p : Pend} {ps : List Pend} (hr : s.resolving = none)
    (hp : s.pending = p :: ps) (hu : s.usedUp p = true) :
    s.step .pass = some (({ s with pending := ps } : State).afterPend.adjust s.battle.isSome) ∨
      s.gameOver = true := by
  unfold State.step
  split
  · exact Or.inr ‹_›
  · have hc : s.canTrigger p = false := by simp [State.canTrigger, State.trigRef, hu]
    rw [State.stepCore_cons hr hp]
    exact Or.inl (by simp [State.pendStep, hc])

/-- **用过一次就记下来**：发动「1 回合只能使用 1 次」的效果之后，这回合它就用过了 -/
theorem State.once_used {s s' : State} {p q : Pend} {ps : List Pend} {k : Nat} {t : Option Target}
    (hr : s.resolving = none) (hp : s.pending = p :: ps) (hq : (p :: ps)[k]? = some q) (ho : q.once = true)
    (hc : s.stepCore (.trigger k t) = some s') : s'.usedUp q = true := by
  rw [State.stepCore_cons hr hp] at hc
  simp only [State.pendStep, hq] at hc
  split at hc
  · split at hc
    · simp only [Option.some.injEq] at hc
      subst hc
      have : ∀ u : State, u.afterPend.used = u.used := fun u => by unfold State.afterPend; split <;> rfl
      simp [State.usedUp, this, ho]
    · contradiction
  · contradiction

/-- 待处理的诱发效果的顺序 -/
def Pend.rank (p : Pend) : Nat := (if p.optional then 2 else 0) + (if p.who == .mine then 0 else 1)

/-- **同时诱发的效果的顺序（SEGOC）**：回合玩家的必发效果 → 对方的必发效果 → 回合玩家的选发效果 →
对方的选发效果 -/
theorem segoc_sorted (l : List Pend) : (segoc l).Pairwise fun a b => a.rank ≤ b.rank := by
  have key : ∀ (k : Nat) (f : Pend → Bool), (∀ p, f p = true → p.rank = k) →
      (l.filter f).Pairwise fun a b => a.rank ≤ b.rank := by
    intro k f hf
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    intro a b ha hb _
    rw [hf a (List.mem_filter.mp ha).2, hf b (List.mem_filter.mp hb).2]
    exact Nat.le_refl _
  have hr : ∀ (f g : Pend → Bool) (j k : Nat), (∀ p, f p = true → p.rank = j) → (∀ p, g p = true → p.rank = k) →
      j ≤ k → ∀ a ∈ l.filter f, ∀ b ∈ l.filter g, a.rank ≤ b.rank := by
    intro f g j k hf hg hjk a ha b hb
    rw [hf a (List.mem_filter.mp ha).2, hg b (List.mem_filter.mp hb).2]
    exact hjk
  have h0 : ∀ p : Pend, (!p.optional && p.who == .mine) = true → p.rank = 0 := by
    intro p hp; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp; simp [Pend.rank, hp]
  have h1 : ∀ p : Pend, (!p.optional && p.who == .opp) = true → p.rank = 1 := by
    intro p hp; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp; simp [Pend.rank, hp]
  have h2 : ∀ p : Pend, (p.optional && p.who == .mine) = true → p.rank = 2 := by
    intro p hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; simp [Pend.rank, hp]
  have h3 : ∀ p : Pend, (p.optional && p.who == .opp) = true → p.rank = 3 := by
    intro p hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; simp [Pend.rank, hp]
  unfold segoc
  simp only [List.pairwise_append, List.mem_append]
  refine ⟨⟨⟨key 0 _ h0, key 1 _ h1, hr _ _ 0 1 h0 h1 (by decide)⟩, key 2 _ h2, ?_⟩, key 3 _ h3, ?_⟩
  · intro a ha b hb
    rcases ha with ha | ha
    · exact hr _ _ 0 2 h0 h2 (by decide) a ha b hb
    · exact hr _ _ 1 2 h1 h2 (by decide) a ha b hb
  · intro a ha b hb
    rcases ha with (ha | ha) | ha
    · exact hr _ _ 0 3 h0 h3 (by decide) a ha b hb
    · exact hr _ _ 1 3 h1 h3 (by decide) a ha b hb
    · exact hr _ _ 2 3 h2 h3 (by decide) a ha b hb

/-- 发动卡之后的局面里双方的玩家：就是支付了代价之后的（`State.paid`） -/
theorem State.pushLink_player (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref)
    (src : Option Nat) (d : List Nat) (side : Side) :
    (s.pushLink fromHand i c e r src d).player side = (s.paid fromHand i c d).player side := by
  cases side <;> rfl

theorem Player.put_locked (p : Player) (b : Bool) (cs : List Card) : (p.put b cs).locked = p.locked := by
  unfold Player.put
  split <;> rfl

/-- 怪兽、魔法陷阱卡离场不改变「这回合不能发动」的卡名 -/
theorem State.removeMonsters_locked (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').locked = (s.player side').locked := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

theorem State.removeSpellTraps_locked (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').locked = (s.player side').locked := by
  simp only [State.removeSpellTraps, State.dropBound, State.removeMonsters_locked]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- 怪兽、魔法陷阱卡离场不改变记下的誓约 -/
theorem State.removeMonsters_oaths (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').oaths = (s.player side').oaths := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

theorem State.removeSpellTraps_oaths (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').oaths = (s.player side').oaths := by
  simp only [State.removeSpellTraps, State.dropBound, State.removeMonsters_oaths]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- 作为代价解放怪兽不改变「这回合不能发动」的卡名 -/
theorem State.payTributes_locked (s : State) (who : Side) (c : Cost) (d : List Nat) (side : Side) :
    ((s.payTributes who c d).player side).locked = (s.player side).locked := by
  cases c with
  | sendST n f u m => exact State.removeSpellTraps_locked _ _ _ _ _ _
  | tribute n f a b =>
    simp only [State.payTributes, State.payCost, State.detach, State.dropSpellTraps, State.toGrave,
      State.addPending, State.releaseWith]
    cases who <;> cases side <;> simp [State.modifyPlayer, State.player, Side.other, Player.put_locked, Player.bury]
  | _ => rfl

theorem Player.put_oaths' (p : Player) (b : Bool) (cs : List Card) : (p.put b cs).oaths = p.oaths := by
  unfold Player.put
  split <;> rfl

/-- 作为代价解放怪兽不改变记下的誓约 -/
theorem State.payTributes_oaths (s : State) (who : Side) (c : Cost) (d : List Nat) (side : Side) :
    ((s.payTributes who c d).player side).oaths = (s.player side).oaths := by
  cases c with
  | sendST n f u m => exact State.removeSpellTraps_oaths _ _ _ _ _ _
  | tribute n f a b =>
    simp only [State.payTributes, State.payCost, State.detach, State.dropSpellTraps, State.toGrave,
      State.addPending, State.releaseWith]
    cases who <;> cases side <;> simp [State.modifyPlayer, State.player, Side.other, Player.put_oaths', Player.bury]
  | _ => rfl

/-- **「这回合不能发动同名卡」**（检索效果的限制，比如「这个效果加入手卡的卡以及同名卡这回合不能发动」）：
被限制的卡名的卡不能发动 -/
theorem State.locked_no_activate {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (h : (s.player s.priority).locked.contains c.name = true) :
    s.canActivate fromHand i c t d = false := by
  simp only [State.canActivate, h, Bool.not_true, Bool.and_false, Bool.false_and]

/-- 被限制的卡名的卡（手卡或者盖放的卡）发动不了 -/
theorem State.activateFrom_locked {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (h : (s.player s.priority).locked.contains c.name = true) : s.activateFrom fromHand i t d = none := by
  simp only [State.activateFrom, hs, State.activateCard, State.locked_no_activate h]
  split <;> rfl

/-- **「这个卡名的卡 1 回合只能发动 1 张」**（篝火）：发动了这样的卡，卡名就记了下来。
和 `State.activateFrom_locked` 合起来：这回合不能再发动同名卡（发动被无效的话这次不算：
`State.resolveBody_negated_once`） -/
theorem State.activateFrom_once {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (ho : c.once = true) (h : s.activateFrom fromHand i t d = some x) :
    (x.player s.priority).locked.contains c.name = true := by
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          rw [State.pushLink_player, State.paid, State.payTributes_locked]
          cases hp : s.priority <;>
            simp [State.modifyPlayer, State.player, hp, Player.payFor, Player.lockName, ho]
    · contradiction

/-- 不是「1 回合只能发动 1 张」的卡，发动时不记卡名：被限制的卡名和原来一样 -/
theorem State.activateFrom_not_once {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (ho : c.once = false) (h : s.activateFrom fromHand i t d = some x) :
    (x.player s.priority).locked = (s.player s.priority).locked := by
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          rw [State.pushLink_player, State.paid, State.payTributes_locked]
          cases hp : s.priority <;>
            simp [State.modifyPlayer, State.player, hp, Player.payFor, Player.lockName, ho,
              Cost.pay_locked, Player.leave_locked]
    · contradiction

/-- **被无效的发动不算**：「这个卡名的卡 1 回合只能发动 1 张」的卡的发动被无效的话，那一环离开连锁时
去掉发动时记下的卡名（只去掉一个：别的效果禁止发动这个卡名的记录还在），这回合还能再发动同名卡 -/
theorem State.resolveBody_negated_once {s : State} {neg : List Nat} {pos : Nat} {l : Link} {c : Card}
    (hn : pos ∈ neg) (hc : l.card = some c) (ho : c.once = true) :
    ((s.resolveBody neg pos l).1.player l.who).locked = (s.player l.who).locked.erase c.name := by
  unfold State.resolveBody State.skipLink
  simp only [hn, decide_true, Bool.or_true, ↓reduceIte, hc, ho, Bool.and_self]
  cases l.who <;> rfl

/-- 没有被无效的一环（决斗已经结束，不处理效果）离开连锁时，记下的卡名不变 -/
theorem State.skipLink_locked (s : State) (l : Link) (side : Side) :
    ((s.skipLink false l).player side).locked = (s.player side).locked := by
  unfold State.skipLink
  split <;> cases side <;> cases l.who <;> rfl

/-! ## 誓约（「发动的回合，自己不能……」） -/

theorem Player.put_oaths (p : Player) (b : Bool) (cs : List Card) : (p.put b cs).oaths = p.oaths := by
  unfold Player.put
  split <;> rfl

/-- 怪兽送去墓地不改变记下的誓约 -/
theorem State.toGrave_oaths (s : State) (side : Side) (ms : List Monster) (b d : Bool) (why : Gone)
    (side' : Side) : ((s.toGrave side ms b d why).player side').oaths = (s.player side').oaths := by
  unfold State.toGrave State.addPending
  cases side <;> cases side' <;> simp [State.modifyPlayer, State.player, Side.other, Player.put_oaths]

theorem State.detach_oaths (s : State) (pred : SetCard → Bool) (side : Side) :
    ((s.detach pred).player side).oaths = (s.player side).oaths := by
  unfold State.detach State.dropSpellTraps State.addPending
  cases side <;> simp [State.modifyPlayer, State.player, Player.put_oaths]

theorem State.detachMats_oaths (s : State) (who : Side) (i : Nat) (ds : List Nat) (side : Side) :
    ((s.detachMats who i ds).player side).oaths = (s.player side).oaths := by
  unfold State.detachMats
  split
  · cases who <;> cases side <;> simp [State.modifyPlayer, State.player, Side.other]
  · rfl

/-- 支付怪兽效果的代价（解放）不改变记下的誓约 -/
theorem State.payCost_oaths (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    (side : Side) {why : Gone} : ((s.payCost who i use ts why).player side).oaths = (s.player side).oaths := by
  unfold State.payCost
  dsimp only
  rw [State.detach_oaths, State.toGrave_oaths]
  cases who <;> cases side <;> simp [State.modifyPlayer, State.player, State.releaseWith]

/-- 发动起动效果、支付代价时记下誓约（没有誓约的话什么也不记） -/
theorem State.payIgn_oaths (s : State) (i : Nat) (g : IgnAbility) (ts : List Nat) :
    (s.payIgn i g ts).me.oaths = s.me.oaths ++ (if g.oath.any then [g.oath] else []) := by
  have h0 : ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine (g.cost.handCost.pay ts)).me.oaths =
      s.me.oaths := Cost.pay_oaths _ _ _
  unfold State.payIgn
  generalize (s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine (g.cost.handCost.pay ts) = s0 at h0 ⊢
  have h := State.payCost_oaths (s0.detachMats .mine i (g.cost.detachIdxs ts)) .mine i g.use
    (g.cost.tributeIdxs ts) .mine (why := g.cost.why)
  rw [State.detachMats_oaths] at h
  simp only [State.player] at h
  simp only [State.modifyPlayer, Player.swearOath, h, h0]
  split <;> simp

/-! ## 支付代价和「会让局面变大的效果」的次数（`Player.effectsLeft`） -/

/-- 支付代价不改变还能发动「会让局面变大的效果」的次数 -/
theorem Cost.pay_effectsLeft (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).effectsLeft = p.effectsLeft := by
  cases c <;> rfl

theorem Player.put_effectsLeft (p : Player) (b : Bool) (cs : List Card) :
    (p.put b cs).effectsLeft = p.effectsLeft := by
  unfold Player.put
  split <;> rfl

theorem State.toGrave_effectsLeft (s : State) (side : Side) (ms : List Monster) (b d : Bool) (why : Gone)
    (side' : Side) : ((s.toGrave side ms b d why).player side').effectsLeft = (s.player side').effectsLeft := by
  unfold State.toGrave State.addPending
  cases side <;> cases side' <;>
    simp [State.modifyPlayer, State.player, Side.other, Player.bury, Player.put_effectsLeft]

theorem State.detach_effectsLeft (s : State) (pred : SetCard → Bool) (side : Side) :
    ((s.detach pred).player side).effectsLeft = (s.player side).effectsLeft := by
  unfold State.detach State.dropSpellTraps State.addPending
  cases side <;> simp [State.modifyPlayer, State.player, Player.put_effectsLeft]

theorem State.detachMats_effectsLeft (s : State) (who : Side) (i : Nat) (ds : List Nat) (side : Side) :
    ((s.detachMats who i ds).player side).effectsLeft = (s.player side).effectsLeft := by
  unfold State.detachMats
  split
  · cases who <;> cases side <;> simp [State.modifyPlayer, State.player, Side.other]
  · rfl

theorem State.payCost_effectsLeft (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    (side : Side) {why : Gone} :
    ((s.payCost who i use ts why).player side).effectsLeft = (s.player side).effectsLeft := by
  unfold State.payCost
  dsimp only
  rw [State.detach_effectsLeft, State.toGrave_effectsLeft]
  cases who <;> cases side <;> simp [State.modifyPlayer, State.player, State.releaseWith]

/-- 发动起动效果、支付代价：用掉 `IgnAbility.units` 次 -/
theorem State.payIgn_effectsLeft (s : State) (i : Nat) (g : IgnAbility) (ts : List Nat) :
    (s.payIgn i g ts).me.effectsLeft = s.me.effectsLeft - g.units := by
  have h0 : ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine (g.cost.handCost.pay ts)).me.effectsLeft =
      s.me.effectsLeft - g.units := Cost.pay_effectsLeft _ _ _
  unfold State.payIgn
  generalize (s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine (g.cost.handCost.pay ts) = s0 at h0 ⊢
  have h := State.payCost_effectsLeft (s0.detachMats .mine i (g.cost.detachIdxs ts)) .mine i g.use
    (g.cost.tributeIdxs ts) .mine (why := g.cost.why)
  rw [State.detachMats_effectsLeft] at h
  exact h.trans h0

/-- 发动诱发即时效果、支付代价：用掉 `QuickAbility.units` 次 -/
theorem State.payQuick_effectsLeft (s : State) (who : Side) (i : Nat) (q : QuickAbility) (ds : List Nat) :
    ((s.payQuick who i q ds).player who).effectsLeft = (s.player who).effectsLeft - q.units := by
  unfold State.payQuick
  rw [State.payCost_effectsLeft, State.detachMats_effectsLeft]
  cases who <;> rfl

/-- 誓约禁止用方法 `how` 特殊召唤怪兽 `c`：誓约不能特殊召唤；只限额外卡组的话，是从额外卡组特殊召唤；
有「除了……以外」的话，这只怪兽不满足那个条件；召唤方法也不是例外的方法 -/
theorem Oath.forbids_iff {o : Oath} {c : Card} {how : SpHow} :
    o.forbids c how = true ↔ o.noSpecial = true ∧ (o.spExtra = true → how.fromExtra = true) ∧
      (∀ f, o.spExcept = some f → f.matches c = false) ∧ how ∉ o.spHows := by
  unfold Oath.forbids
  cases o.spExcept <;> cases o.spExtra <;> simp [and_assoc]

/-- 没有例外的「不能特殊召唤」禁止所有的怪兽、所有的召唤方法 -/
theorem Oath.forbids_of_none {o : Oath} (hn : o.noSpecial = true) (he : o.spExcept = none) (hh : o.spHows = [])
    (hx : o.spExtra = false) (c : Card) (how : SpHow) : o.forbids c how = true := by
  simp [Oath.forbids, hn, he, hh, hx]

/-- **除了……以外**：满足例外的条件的怪兽不被禁止 -/
theorem Oath.forbids_except {o : Oath} {f : CardFilter} {c : Card} {how : SpHow} (he : o.spExcept = some f)
    (hc : f.matches c = true) : o.forbids c how = false := by
  simp [Oath.forbids, he, hc]

/-- **除了超量召唤以外**：用例外的方法特殊召唤不被禁止（我我我学园的紧急联络网） -/
theorem Oath.forbids_how {o : Oath} {c : Card} {how : SpHow} (hh : how ∈ o.spHows) : o.forbids c how = false := by
  simp [Oath.forbids, hh]

/-- **不能从额外卡组特殊召唤**：只限额外卡组的誓约不禁止效果从卡组、手卡、墓地的特殊召唤 -/
theorem Oath.forbids_effect {o : Oath} {c : Card} (hx : o.spExtra = true) : o.forbids c .effect = false := by
  simp [Oath.forbids, hx, SpHow.fromExtra]

/-- 融合、同调、超量、连接召唤都是从额外卡组特殊召唤 -/
theorem ExtraKind.spHow_fromExtra (k : ExtraKind) : k.spHow.fromExtra = true := by
  cases k <;> rfl

/-- 这回合还能用方法 `how` 特殊召唤卡 `c`：记下的誓约都不禁止 -/
theorem Player.maySpecial_iff {p : Player} {c : Card} {how : SpHow} :
    p.maySpecial c how = true ↔ ∀ o ∈ p.oaths, o.forbids c how = false := by
  simp [Player.maySpecial]

/-- 记下了没有例外的「不能特殊召唤」的誓约，就什么都不能特殊召唤了 -/
theorem Player.maySpecial_none {p : Player} {o : Oath} (ho : o ∈ p.oaths) (hn : o.noSpecial = true)
    (he : o.spExcept = none) (hh : o.spHows = []) (hx : o.spExtra = false) (c : Card) (how : SpHow) :
    p.maySpecial c how = false := by
  cases h : p.maySpecial c how
  · rfl
  · have := Player.maySpecial_iff.1 h o ho
    rw [Oath.forbids_of_none hn he hh hx c how] at this
    contradiction

/-- 发动过的卡的誓约禁止的话，`State.maySpecial` 也不行（场上的怪兽的封锁只会再多禁止一些） -/
theorem State.maySpecial_of_player {s : State} {who : Side} {c : Card} {how : SpHow}
    (h : (s.player who).maySpecial c how = false) : s.maySpecial who c how = false := by
  simp [State.maySpecial, h]

/-- 誓约的条件：这回合的特殊召唤里没有誓约禁止的（不能特殊召唤的话；有例外的话，都是例外就可以）、
还没有进入过战斗阶段（不能进行战斗阶段的话；对手在回合玩家的回合里没有战斗阶段）、
还没有通常召唤或盖放过（不能通常召唤·盖放的话）、还没有通常召唤（表侧表示）或反转召唤过（不能召唤·反转召唤的话） -/
theorem State.oathOk_iff {s : State} {who : Side} {o : Oath} :
    s.oathOk who o = true ↔ (∀ x ∈ (s.player who).specials, o.forbids x.card x.how = false) ∧
      (o.noBattle = true → who = .opp ∨ s.phase = .main1) ∧
      (o.noNormal = true → (s.player who).normalSummoned = false) ∧
      (o.noSummon = true → (s.player who).summonedUp = false) := by
  unfold State.oathOk
  cases o.noBattle <;> cases o.noNormal <;> cases o.noSummon <;> cases who <;>
    simp [Bool.or_eq_true, beq_iff_eq, and_assoc]

/-- 没有例外的「发动的回合不能特殊召唤」：这回合特殊召唤过的话不能发动 -/
theorem State.oathOk_specialSummoned {s : State} {who : Side} {o : Oath} (hn : o.noSpecial = true)
    (he : o.spExcept = none) (hh : o.spHows = []) (hx : o.spExtra = false)
    (h : (s.player who).specialSummoned = true) : s.oathOk who o = false := by
  cases hk : s.oathOk who o
  · rfl
  · have h1 := (State.oathOk_iff.1 hk).1
    cases hs : (s.player who).specials with
    | nil => simp [Player.specialSummoned, hs] at h
    | cons x _ =>
      have := h1 x (by simp [hs])
      rw [Oath.forbids_of_none hn he hh hx] at this
      contradiction

/-- **除了……以外**：只有「除了满足 `f` 的怪兽以外不能特殊召唤」的誓约，能不能发动只看这回合特殊召唤过的怪兽
是不是都满足 `f`（特殊召唤过满足 `f` 的怪兽也还能发动） -/
theorem State.oathOk_except (s : State) (who : Side) (f : CardFilter) :
    s.oathOk who { noSpecial := true, spExcept := some f } = (s.player who).specials.all (f.matches ·.card) := by
  cases h : (s.player who).specials.all (f.matches ·.card)
  · simp only [List.all_eq_false] at h
    obtain ⟨x, hx, hf⟩ := h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spExcept := some f } x.card x.how) = true :=
      List.any_eq_true.2 ⟨x, hx, by simp [Oath.forbids, hf]⟩
    simp [State.oathOk, this]
  · simp only [List.all_eq_true] at h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spExcept := some f } x.card x.how) = false :=
      List.any_eq_false.2 fun x hx => by simp [Oath.forbids, h x hx]
    simp [State.oathOk, this]

/-- **除了超量召唤以外**：「除了用 `hs` 里的方法以外不能特殊召唤」的誓约，能不能发动只看这回合的特殊召唤
是不是都用了这些方法（超量召唤过也还能发动）。「除了这张卡的效果以外」（`spSelf`）不影响发动前的条件：
ygopro 的计数器也不管之前的特殊召唤是哪张卡的效果 -/
theorem State.oathOk_hows (s : State) (who : Side) (hs : List SpHow) (b : Bool) :
    s.oathOk who { noSpecial := true, spHows := hs, spSelf := b } =
      (s.player who).specials.all (hs.contains ·.how) := by
  cases h : (s.player who).specials.all (hs.contains ·.how)
  · simp only [List.all_eq_false] at h
    obtain ⟨x, hx, hf⟩ := h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spHows := hs, spSelf := b } x.card x.how) = true :=
      List.any_eq_true.2 ⟨x, hx, by simpa [Oath.forbids] using hf⟩
    simp [State.oathOk, this]
  · simp only [List.all_eq_true] at h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spHows := hs, spSelf := b } x.card x.how) = false :=
      List.any_eq_false.2 fun x hx => by simpa [Oath.forbids] using h x hx
    simp [State.oathOk, this]

/-- **不能从额外卡组特殊召唤**：只限额外卡组的誓约，能不能发动只看这回合有没有从额外卡组特殊召唤过 -/
theorem State.oathOk_extra (s : State) (who : Side) :
    s.oathOk who { noSpecial := true, spExtra := true } = (s.player who).specials.all (!·.how.fromExtra) := by
  cases h : (s.player who).specials.all (!·.how.fromExtra)
  · simp only [List.all_eq_false] at h
    obtain ⟨x, hx, hf⟩ := h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spExtra := true } x.card x.how) = true :=
      List.any_eq_true.2 ⟨x, hx, by simpa [Oath.forbids] using hf⟩
    simp [State.oathOk, this]
  · simp only [List.all_eq_true] at h
    have : (s.player who).specials.any
        (fun x => Oath.forbids { noSpecial := true, spExtra := true } x.card x.how) = false :=
      List.any_eq_false.2 fun x hx => by simpa [Oath.forbids] using h x hx
    simp [State.oathOk, this]

/-- **除了这张卡的效果以外**：誓约有 `spSelf` 的卡（效果）结算时，暂时去掉它记下的誓约（一个），结算完了再记回去 -/
theorem State.lift_oaths (s : State) (l : Link) :
    ((s.lift l).player l.who).oaths =
      if l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath then
        (s.player l.who).oaths.erase l.ownOath
      else (s.player l.who).oaths := by
  unfold State.lift
  by_cases hc : (l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath) = true
  · simp only [hc, ↓reduceIte]
    cases l.who <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem State.unlift_oaths (t s : State) (l : Link) :
    ((t.unlift s l).player l.who).oaths =
      if l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath then
        (t.player l.who).oaths ++ [l.ownOath]
      else (t.player l.who).oaths := by
  unfold State.unlift
  by_cases hc : (l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath) = true
  · simp only [hc, ↓reduceIte]
    cases l.who <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **除了这张卡的效果以外**：只有这一张卡的誓约禁止的话（别的誓约都不禁止），它自己的效果结算时照样能特殊召唤 -/
theorem State.lift_maySpecial {s : State} {l : Link} {c : Card} {how : SpHow} (hs : l.ownOath.spSelf = true)
    (h1 : (s.player l.who).oaths.count l.ownOath = 1)
    (ho : ∀ o ∈ (s.player l.who).oaths, o ≠ l.ownOath → o.forbids c how = false) :
    ((s.lift l).player l.who).maySpecial c how = true := by
  have hm : l.ownOath ∈ (s.player l.who).oaths := List.count_pos_iff.1 (by omega)
  have hc : (l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath) = true := by simp [hs, hm]
  rw [Player.maySpecial_iff, State.lift_oaths]
  simp only [hc, ↓reduceIte]
  intro o hoe
  by_cases he : o = l.ownOath
  · subst he
    have := List.count_pos_iff.2 hoe
    rw [List.count_erase_self] at this
    omega
  · exact ho o (List.mem_of_mem_erase hoe) he

/-- 另一张同名卡（或者再发动一次）记下的同样的誓约照样禁止：ygopro 里每次发动的誓约是各自的效果，
只免除这次发动的效果自己的特殊召唤 -/
theorem State.lift_other_copy {s : State} {l : Link} (h2 : 2 ≤ (s.player l.who).oaths.count l.ownOath) :
    l.ownOath ∈ ((s.lift l).player l.who).oaths := by
  rw [State.lift_oaths]
  split
  · rw [← List.count_pos_iff, List.count_erase_self]
    omega
  · exact List.count_pos_iff.1 (by omega)

/-- **「发动的回合，自己不能……」**：这回合已经做过誓约禁止的事（特殊召唤、进入战斗阶段、通常召唤或盖放）的话，
这张卡不能发动 -/
theorem State.oath_no_activate {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (h : s.oathOk s.priority c.oath = false) :
    s.canActivate fromHand i c t d = false := by
  simp only [State.canActivate, h, Bool.false_and, Bool.and_false]

/-- 誓约的条件不满足的卡（手卡或者盖放的卡）发动不了 -/
theorem State.activateFrom_oath {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (h : s.oathOk s.priority c.oath = false) : s.activateFrom fromHand i t d = none := by
  simp only [State.activateFrom, hs, State.activateCard, State.oath_no_activate h]
  split <;> rfl

/-- **发动条件**：「自己场上没有怪兽的场合才能发动」的卡，自己场上有怪兽的话不能发动 -/
theorem State.cond_no_activate {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (hc : c.ifNoMonsters = true) (hm : (s.player s.priority).monsters ≠ []) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by
    cases h : (s.player s.priority).monsters with
    | nil => exact absurd h hm
    | cons _ _ => simp [State.condOk, hc, h]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-- **发动条件**：「对方场上有怪兽的场合才能发动」的卡，对方场上没有怪兽的话不能发动 -/
theorem State.cond_no_activate_opp {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (hc : c.ifOppMonsters = true) (hm : (s.player s.priority.other).monsters = []) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by simp [State.condOk, hc, hm]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-- **发动条件**：「自己场上有……的场合才能发动」的卡（千把刀、我我我电击、暗黑灭绝切割、极炎舞-「辰斗」），
有一个条件不成立的话不能发动 -/
theorem State.cond_no_activate_ctl {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} {k : Control} (hc : k ∈ c.ifControl) (hk : k.holds s s.priority = false) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by
    have : c.ifControl.all (·.holds s s.priority) = false := List.all_eq_false.2 ⟨k, hc, by simp [hk]⟩
    simp [State.condOk, this]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-- **「自己场上有……」只看自己的场上**（千把刀、暗黑灭绝切割）：`both` 不是真的话，
对方场上有多少满足条件的卡都没关系 -/
theorem Control.holds_mine {k : Control} (hb : k.both = false) (hn : k.no = false) (s : State) (who : Side) :
    k.holds s who = decide (k.count ≤ (s.player who).ctlCount k (s.atkOf who)) := by
  simp [Control.holds, hb, hn]

/-- **「场上有……存在的场合」**（流星、神罚、王家长眠之谷的王墓）：`both` 的话，满足条件的卡在对方场上也可以 -/
theorem Control.holds_opp {k : Control} (hb : k.both = true) (hn : k.no = false) {s : State} {who : Side}
    (h : k.count ≤ (s.player who.other).ctlCount k (s.atkOf who.other)) : k.holds s who = true := by
  have : k.count ≤ (s.player who).ctlCount k (s.atkOf who) + (s.player who.other).ctlCount k (s.atkOf who.other) := by
    omega
  simp [Control.holds, hb, hn, this]

/-- **「自己场上没有……的场合」**（同调控制：没有同调怪兽）：`no` 的话，自己场上一张满足条件的都没有才能发动 -/
theorem Control.holds_no {k : Control} (hb : k.both = false) (hn : k.no = true) (hc : k.count = 1) (s : State)
    (who : Side) : k.holds s who = ((s.player who).ctlCount k (s.atkOf who) == 0) := by
  simp only [Control.holds, hb, hn, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases (s.player who).ctlCount k (s.atkOf who) <;> simp

/-- **魔法与陷阱区的卡只在条件不只看怪兽时才算**：条件的卡的种类是怪兽卡的话（千把刀、暗黑灭绝切割），
表侧表示的魔法陷阱卡（灵摆区的怪兽卡也是）不算，只数怪兽区 -/
theorem Player.ctlCount_monster {p : Player} {k : Control} {atk : Monster → Nat} (hs : k.filter.sort = .monster) :
    p.ctlCount k atk = (p.monsters.filter fun m =>
      (m.faceUp || k.faceDown) && (!k.attack || m.pos == .attack) && k.filter.matches m.seen &&
        (k.minAtk == 0 || decide (k.minAtk ≤ atk m))).length := by
  simp [Player.ctlCount, hs]

/-- **里侧表示的怪兽不算**（`faceDown` 不是真的话）：怪兽区里全是里侧表示的怪兽、条件只看怪兽的话，一张也不算 -/
theorem Player.ctlCount_faceDown {p : Player} {k : Control} {atk : Monster → Nat} (hd : k.faceDown = false)
    (hs : k.filter.sort = .monster) (h : ∀ m ∈ p.monsters, m.faceUp = false) : p.ctlCount k atk = 0 := by
  rw [Player.ctlCount_monster hs, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hm
  simp [h m hm, hd]

/-- **只算攻击表示的怪兽**（永火防护罩）：守备表示的怪兽不算 -/
theorem Player.ctlCount_attack {p : Player} {k : Control} {atk : Monster → Nat} (ha : k.attack = true)
    (hs : k.filter.sort = .monster) (h : ∀ m ∈ p.monsters, m.pos ≠ .attack) : p.ctlCount k atk = 0 := by
  rw [Player.ctlCount_monster hs, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hm
  simp [h m hm, ha]

/-- **「攻击力 2500 以上的……怪兽」看现在的攻击力**（朱罗纪冲击）：`minAtk` 是 `n + 1` 的条件，自己场上每只怪兽现在的攻击力
（`State.atkOf`，算上场地魔法、装备等的变化）都在 `n` 以下的话，一张也不算 -/
theorem Player.ctlCount_minAtk {p : Player} {k : Control} {atk : Monster → Nat} (hk : k.minAtk ≠ 0)
    (hs : k.filter.sort = .monster) (h : ∀ m ∈ p.monsters, atk m < k.minAtk) : p.ctlCount k atk = 0 := by
  rw [Player.ctlCount_monster hs, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hm
  simp [hk, Nat.not_le.2 (h m hm)]

/-- **同调怪兽、超量怪兽**（精神同调波、世代之力）：`how` 是 `some h` 的条件只有那种怪兽满足 -/
theorem CardFilter.matches_how {f : CardFilter} {h : SpHow} (hh : f.how = some h) {c : Card}
    (hm : f.matches c = true) (spec : MonsterSpec) (hk : c.kind = .monster spec) : spec.madeBy = some h := by
  unfold CardFilter.matches at hm
  rw [hk] at hm
  have ho : f.monsterOk spec = true := by
    cases hs : f.sort <;> simp_all
  unfold CardFilter.monsterOk at ho
  simp only [Bool.and_eq_true, hh, Option.all_some] at ho
  exact (beq_iff_eq.1 ho.2).symm

/-- **「6 阶以上的超量怪兽」**（超量爆发）：`minRank` 不是 0 的条件，只有阶级至少那么高的超量怪兽满足
（有等级的怪兽等级多高都不满足） -/
theorem CardFilter.matches_rank {f : CardFilter} (hf : f.minRank ≠ 0) {c : Card} (hm : f.matches c = true)
    (spec : MonsterSpec) (hk : c.kind = .monster spec) : spec.madeBy = some .xyz ∧ f.minRank ≤ spec.rank := by
  unfold CardFilter.matches at hm
  rw [hk] at hm
  have ho : f.monsterOk spec = true := by
    cases hs : f.sort <;> simp_all
  unfold CardFilter.monsterOk at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  refine ⟨?_, ho.1.1.2⟩
  have hr := ho.1.1.2
  unfold MonsterSpec.rank at hr
  unfold MonsterSpec.madeBy
  split at hr
  · next h => rw [h]; rfl
  · exact absurd (Nat.le_zero.1 hr) hf

/-- **「没有效果的」「可以通常召唤·盖放的」「以……为融合素材的」**（简素融合、牲祭人偶、电子革命）：`only` 是 `some x`
的条件，只有满足 `x` 的怪兽满足 -/
theorem CardFilter.matches_only {f : CardFilter} {x : SpecCond} (hf : f.only = some x) {c : Card}
    (hm : f.matches c = true) (spec : MonsterSpec) (hk : c.kind = .monster spec) : x.ok spec = true := by
  unfold CardFilter.matches at hm
  rw [hk] at hm
  have ho : f.monsterOk spec = true := by
    cases hs : f.sort <;> simp_all
  unfold CardFilter.monsterOk at ho
  simp only [Bool.and_eq_true, hf, Option.all_some] at ho
  exact ho.1.1.1.2

/-- **牲祭人偶**：「可以通常召唤·盖放的怪兽」不是额外卡组的怪兽，不是仪式怪兽，也不是「不能通常召唤」的怪兽 -/
theorem CardFilter.matches_summonable {f : CardFilter} (hf : f.only = some .summonable) {c : Card}
    (hm : f.matches c = true) (spec : MonsterSpec) (hk : c.kind = .monster spec) :
    spec.extra = none ∧ spec.ritual = false ∧ spec.nomi = false := by
  have h := CardFilter.matches_only hf hm spec hk
  simp only [SpecCond.ok, MonsterSpec.summonable, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **发动条件**：「自己手卡 0 张的时候才能发动」的卡（魔力爆发），自己有手卡的话不能发动 -/
theorem State.cond_no_activate_hand {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (hc : c.ifNoHand = true) (hh : (s.player s.priority).hand ≠ []) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by
    cases h : (s.player s.priority).hand with
    | nil => exact absurd h hh
    | cons _ _ => simp [State.condOk, hc, h]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-- 发动条件不满足的卡（手卡或者盖放的卡）发动不了 -/
theorem State.activateFrom_cond {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (hc : c.ifNoMonsters = true) (hm : (s.player s.priority).monsters ≠ []) :
    s.activateFrom fromHand i t d = none := by
  simp only [State.activateFrom, hs, State.activateCard, State.cond_no_activate hc hm]
  split <;> rfl

/-- 发动了有誓约的卡，誓约就记了下来（没有誓约的卡什么也不记）：这回合之后不能做誓约禁止的事
（发动被无效的话这次不算：`State.resolveBody_negated_oath`） -/
theorem State.activateFrom_swear {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (h : s.activateFrom fromHand i t d = some x) :
    (x.player s.priority).oaths = (s.player s.priority).oaths ++ (if c.oath.any then [c.oath] else []) := by
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          have h1 := Cost.pay_oaths c.kind.cost d ((s.player s.priority).leave fromHand i c)
          have h2 := Player.leave_oaths (s.player s.priority) fromHand i c
          rw [State.pushLink_player, State.paid, State.payTributes_oaths]
          cases hp : s.priority <;>
            simp only [State.modifyPlayer, State.player, hp, Player.payFor, Player.swear,
              Player.swearOath, Player.lockName] <;> rw [hp] at h1 h2 <;> simp only [State.player] at h1 h2 <;>
            split <;> simp [h1, h2]
    · contradiction

/-- **不能特殊召唤**：这回合不能特殊召唤的额外卡组的怪兽，不能同调、超量、连接召唤 -/
theorem State.extraSummon_maySpecial {s : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    (hc : s.me.extra[i]? = some c) (h : ∀ how, how.fromExtra = true → s.me.maySpecial c how = false) :
    s.extraSummon i ts d z = none := by
  unfold State.extraSummon
  split
  · simp only [hc]
    split
    · split
      · rename_i k _
        simp only [State.maySpecial_of_player (who := .mine) (h k.spHow (ExtraKind.spHow_fromExtra k)),
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · rfl
    · rfl
  · rfl

/-- **不能特殊召唤**：这回合不能特殊召唤的卡，从卡组、手卡特殊召唤的效果结算时选不到 -/
theorem State.pickMonster_oath (s : State) (who : Side) (fromDeck : Bool) (f : CardFilter)
    (pos : Option Position) (i : Nat) (d : Bool) {c : Card}
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand)[i]? = some c)
    (hs : (s.player who).maySpecial c .effect = false) : s.pickMonster who fromDeck f pos i d = none := by
  unfold State.pickMonster
  simp only at hc ⊢
  rw [hc]
  simp [State.maySpecial_of_player hs]

/-- 从墓地特殊召唤的效果也选不到 -/
theorem State.pickGrave_oath (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d : Bool) {c : Card} (hc : (s.player who).grave[i]? = some c) (hs : (s.player who).maySpecial c .effect = false) :
    s.pickGrave who f pos i d = none := by
  unfold State.pickGrave
  simp only at hc ⊢
  rw [hc]
  simp [State.maySpecial_of_player hs]

/-- **不能特殊召唤**：什么都不能特殊召唤的话（没有例外的「不能特殊召唤」，`Player.maySpecial_none`），
从卡组、手卡、墓地特殊召唤的效果、融合召唤和仪式召唤，结算时选不到卡（所以发动时也不能发动：`State.refFor` 要有
可以选的卡） -/
theorem State.choiceRef_noSpecial {s : State} {who : Side} {src : SummonFrom} {f : CardFilter}
    {pos : Option Position} {h e : Bool} {t : Option Target} (hn : ∀ c how, (s.player who).maySpecial c how = false) :
    s.choiceRef who (.summonCard src f pos) t = none ∧ s.choiceRef who (.fusion f h) t = none ∧
      s.choiceRef who (.ritual f e) t = none := by
  replace hn : ∀ c how, s.maySpecial who c how = false := fun c how => State.maySpecial_of_player (hn c how)
  refine ⟨?_, ?_, ?_⟩
  · rcases t with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨i, dd⟩ | ⟨i, dd⟩ | ⟨i, dd⟩ | ⟨_⟩ <;> simp only [State.choiceRef] <;>
      (try split) <;> (try rfl) <;>
      simp only [State.pickMonster, State.pickGrave] <;> split <;> simp [hn]
  · rcases t with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨i, hs, fs, dd, z⟩ <;> simp only [State.choiceRef]
    have : s.fusionOk who f h i hs fs z = false := by
      unfold State.fusionOk
      dsimp only
      split
      · split
        · split <;> simp [hn]
        · rfl
      · rfl
    simp [this]
  · rcases t with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨i, hs, fs, dd⟩ <;> simp only [State.choiceRef]
    have : s.ritualOk who f e i hs fs = false := by
      unfold State.ritualOk
      dsimp only
      split
      · split
        · simp [hn]
        · rfl
      · rfl
    simp [this]

/-- **不能特殊召唤**：死者苏生这类以墓地的怪兽为对象特殊召唤的卡，不能以这回合不能特殊召唤的怪兽为对象；
已经以它为对象发动了的（连锁上后面的卡的誓约），结算时也不特殊召唤 -/
theorem State.reborn_oath {s : State} {who : Side} {own : Bool} {f : CardFilter} {dfn neg : Bool} {side : Side}
    {i : Nat} {z : Zone} {c : Card} (hc : (s.player side).grave[i]? = some c)
    (hn : (s.player who).maySpecial c .effect = false) :
    s.refFor who (.reborn own f dfn neg) (some (.grave side i z)) = none ∧
      s.resolve who (.reborn own f dfn neg) (some (.grave side i c z)) = s := by
  replace hn := State.maySpecial_of_player hn
  constructor
  · simp [State.refFor, hc, hn]
  · simp only [State.resolve]
    split
    · split
      · simp [hn]
      · rfl
    · rfl

/-- **不能进行战斗阶段**：不能进入战斗阶段 -/
theorem State.toBattle_noBattle {s : State} (h : s.me.noBattle = true) : s.turnAction .toBattle = none := by
  simp [State.turnAction, h]

/-- **不能通常召唤·盖放** -/
theorem State.normalSummon_noNormal {s : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.me.noNormal = true) : s.normalSummon i ts pos = none := by
  simp [State.normalSummon, h]

/-- 同调、超量、连接召唤之后，这回合特殊召唤过了（「发动的回合不能特殊召唤」的卡不能发动了）。
对方可以无效这次召唤的话（召唤之际的窗口），召唤成功之后才算 -/
theorem State.extraSummon_specialSummoned {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) (hs : x.summoning = false) : x.me.specialSummoned = true := by
  obtain ⟨-, t, m, _, b, ps, -, -, rfl⟩ := State.extraSummon_post h
  rw [State.endSummon_of_not_summoning hs]
  simp [Player.specialSummoned, State.openWindow, State.modifyPlayer, State.addPending]

/-- **被无效的发动不算**：发动被无效的一环离开连锁时去掉发动时记下的誓约（只去掉一个），
这回合又可以做那件事了 -/
theorem State.resolveBody_negated_oath {s : State} {neg : List Nat} {pos : Nat} {l : Link} {c : Card}
    (hn : pos ∈ neg) (hc : l.card = some c) :
    ((s.resolveBody neg pos l).1.player l.who).oaths = (s.player l.who).oaths.erase c.oath := by
  unfold State.resolveBody State.skipLink
  simp only [hn, decide_true, Bool.or_true, ↓reduceIte, hc]
  cases l.who <;> rfl

/-- 怪兽效果的发动被无效的话也一样：去掉这一环记下的誓约（`Link.oath`） -/
theorem State.resolveBody_negated_oath_effect {s : State} {neg : List Nat} {pos : Nat} {l : Link}
    (hn : pos ∈ neg) (hc : l.card = none) :
    ((s.resolveBody neg pos l).1.player l.who).oaths = (s.player l.who).oaths.erase l.oath := by
  unfold State.resolveBody State.skipLink
  simp only [hn, decide_true, Bool.or_true, ↓reduceIte, hc]
  cases l.who <;> rfl

/-- 没有被无效的一环（决斗已经结束，不处理效果）离开连锁时，记下的誓约不变 -/
theorem State.skipLink_oaths (s : State) (l : Link) (side : Side) :
    ((s.skipLink false l).player side).oaths = (s.player side).oaths := by
  unfold State.skipLink
  split <;> cases side <;> cases l.who <;> rfl

/-! ## 结算时选卡 -/

/-- **连锁停下来等着选卡时，只能选卡** -/
theorem State.step_resolving {s s' : State} {a : Action} (hr : s.resolving.isSome = true)
    (h : s.step a = some s') : ∃ t, a = .choose t := by
  obtain ⟨u, hc, -⟩ := State.step_core h
  cases hrr : s.resolving with
  | none => simp [hrr] at hr
  | some neg =>
    cases a with
    | choose t => exact ⟨t, rfl⟩
    | _ => simp [State.stepCore, hrr] at hc

/-- **结算到要选卡的一环时停下来，由那一环的控制者选**：这一环没有被无效、决斗还没结束、
现在有可以选的卡的话，连锁的结算停在这一环上，轮到它的控制者行动（`Link.chooser`；「对方选 1 只怪兽和这张卡交换
控制权」的 `Effect.cede` 是对方） -/
theorem State.resolveFrom_stops {s : State} {neg : List Nat} {l : Link} {ls : List Link}
    (h : s.needsChoice neg ls.length l = true) :
    (s.resolveFrom neg (l :: ls)).resolving = some neg ∧ (s.resolveFrom neg (l :: ls)).chain = l :: ls ∧
      (s.resolveFrom neg (l :: ls)).actor = l.chooser := by
  rw [State.resolveFrom_cons]
  simp [h, State.actor]

/-- **结算时才选卡，有可以选的卡就必须选**：连锁停在要选卡的一环上时，选的必须是**现在**
卡组（手卡）里满足条件的卡。所以同一个连锁上先结算的效果拿走的卡、魔宫的贿赂让自己抽到的卡都不能再选 -/
theorem State.choose_forced {s s' : State} {neg : List Nat} {l : Link} {ls : List Link} {t : Option Target}
    (hr : s.resolving = some neg) (hch : s.chain = l :: ls) (hc : (s.lift l).canChoose l.who l.effect = true)
    (h : s.step (.choose t) = some s') : ∃ r, (s.lift l).choiceRef l.who l.effect t = some r := by
  obtain ⟨u, hs, -⟩ := State.step_core h
  simp only [State.stepCore, hr, State.chooseStep, hch] at hs
  split at hs
  · rename_i l' hl
    unfold State.chooseFor at hl
    split at hl
    · rename_i r hr'
      exact ⟨r, hr'⟩
    · simp [hc] at hl
  · contradiction

/-- 有可以选的卡时，「不选」不合法 -/
theorem State.choose_none {s : State} {neg : List Nat} {l : Link} {ls : List Link}
    (hr : s.resolving = some neg) (hch : s.chain = l :: ls) (hc : (s.lift l).canChoose l.who l.effect = true) :
    s.step (.choose none) = none := by
  cases h : s.step (.choose none) with
  | none => rfl
  | some s' =>
    obtain ⟨r, hr'⟩ := State.choose_forced hr hch hc h
    rw [State.choiceRef_none] at hr'
    contradiction

/-! ## 错过时点 -/

theorem mem_segoc {p : Pend} {l : List Pend} : p ∈ segoc l ↔ p ∈ l := by
  unfold segoc
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro h
    cases ho : p.optional <;> cases hw : p.who <;> simp_all

theorem Monster.fires_name {m : Monster} {side : Side} {ev : TrigEvent} {p : Pend} (h : p ∈ m.fires side ev) :
    p.name = m.name := by
  unfold Monster.fires at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      rw [h]
    · simp at h
  · simp at h

/-- 素材诱发的效果记着用它召唤的怪兽（`Pend.sum`） -/
theorem matFires_sum {side : Side} {how : MatFor} {ms : List Monster} {x : Monster} {p : Pend}
    (h : p ∈ matFires side how ms x) : p.sum = some x.id := by
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
  rfl

/-- 怪兽诱发的效果不是魔法·陷阱卡的效果（`Pend.spellFx` 是 `false`） -/
theorem Monster.fires_spellFx {m : Monster} {side : Side} {ev : TrigEvent} {p : Pend} (h : p ∈ m.fires side ev) :
    p.spellFx = false := by
  unfold Monster.fires at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      rw [h]
    · simp at h
  · simp at h

/-- **错过时点**：错过时点的只有「……时，可以……」的选发效果，别的效果都留下来 -/
theorem State.mem_missTiming {s : State} {p : Pend} :
    p ∈ s.missTiming.pending ↔ p ∈ s.pending ∧ p.misses = false := by
  simp [State.missTiming]

/-- **必发效果不会错过时点** -/
theorem State.mandatory_no_miss {s : State} {p : Pend} (hp : p ∈ s.pending) (ho : p.optional = false) :
    p ∈ s.missTiming.pending :=
  State.mem_missTiming.2 ⟨hp, by simp [Pend.misses, ho]⟩

/-- **解放召唤会让解放的怪兽的效果错过时点**：通常召唤、盖放时，解放的怪兽送去墓地之后才召唤，
所以它们「……时，可以……」的效果错过时点；之后还能错过时点的效果只剩下召唤的怪兽自己的
「召唤成功时，可以……」（盖放的话一个也没有），和解放的怪兽「为……的上级召唤而解放时，可以……」的效果
（`TrigWhen.material`：它在召唤成功时才诱发，`Pend.sum` 记着召唤的怪兽，不会错过时点） -/
theorem State.normalSummon_misses {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    ∀ p ∈ x.pending, p.misses = true →
      pos = .attack ∧ ((∃ c, s.me.hand[i]? = some c ∧ p.name = c.name) ∨ p.sum = some s.nextId) := by
  intro p hpx hm
  unfold State.normalSummon at h
  split at h
  · cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | trap _ _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          generalize hX : ((((s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true, summonedUp := p.summonedUp || pos != .faceDown }).releaseWith
                  ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff).toGrave
                .mine (pickIdxs ts s.me.monsters) false false).detach
              (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))) = X at hpx
          have hno : ∀ q ∈ X.missTiming.pending, q.misses = false := fun q hq => (State.mem_missTiming.1 hq).2
          split at hpx
          · rename_i hpos
            split at hpx
            · simp [State.beginSummon] at hpx
            simp only [State.summonSuccess, State.openWindow, State.addPending, mem_segoc, List.mem_append,
              State.modifyPlayer_pending] at hpx
            rcases hpx with hpx | hpx | hpx
            · rw [hno p hpx] at hm; contradiction
            · exact ⟨by simpa using hpos, .inr (matFires_sum hpx)⟩
            · exact ⟨by simpa using hpos, .inl ⟨c, rfl, Monster.fires_name hpx⟩⟩
          · split at hpx <;>
            · simp only [State.openTriggers, State.modifyPlayer_pending] at hpx
              rw [hno p hpx] at hm; contradiction
        · contradiction
  · contradiction

/-! ## 起动效果 -/

/-- 起动效果的发动条件和发动之后的场上 -/
theorem State.ignite_cond {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    ∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧ m.faceUp = true ∧ g.units ≤ s.me.effectsLeft ∧
      (g.perCopy = true → m.onceUsed = false) ∧
      (g.nameOnce = true → s.used.contains (.mine, m.name, .ignition) = false) ∧
      (g.noAttack = true → m.attacks = 0) ∧
      s.me.locked.contains m.name = false ∧ s.ignTributesOk i g.cost ts = true ∧ s.oathOk .mine g.oath = true ∧
      x.me = (s.payIgn i g ts).me ∧
      x.used = if g.nameOnce then (.mine, m.name, .ignition) :: s.used else s.used := by
  unfold State.ignite at h
  split at h
  · rename_i m hm
    split at h
    · rename_i g hg
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩, hn⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hok
        dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨m, g, hm, hg, h3.1.1, by simpa using h4, fun ho => by simpa [ho] using h5,
              fun ho => by simpa [ho] using hn, fun hn => by simpa [hn] using h6, by simpa using h7, h8, h9, rfl, by
                simp only [State.payIgn, State.modifyPlayer, State.payCost_used, State.detachMats_used]⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **起动效果的发动**：只能在自己的主要阶段、开放状态（没有连锁，没有待处理的诱发效果，自己有优先权）下发动
表侧表示的怪兽的起动效果；这回合用过的「1 回合 1 次」不行，这回合同名卡用过的「这个卡名的效果 1 回合只能使用 1 次」
不行，攻击过的「发动的回合不能攻击」不行，被「这回合不能发动同名卡」限制的不行；代价必须合法（解放的数量、种类）。
发动之后它是**连锁 1**，咒文速度 1，对方先得到优先权（可以连锁）；作为代价解放的怪兽的「……时，可以……」的效果
错过时点，其他的效果在连锁结算之后才处理 -/
theorem State.step_ignite {s s' : State} {i : Nat} {ts : List Nat} {t : Option Target} (hs : s.WF)
    (h : s.step (.ignite i ts t) = some s') :
    s.isMain = true ∧ s.window = none ∧ s.pending = [] ∧ s.priority = .mine ∧
    (∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧ m.faceUp = true ∧
      (g.perCopy = true → m.onceUsed = false) ∧
      (g.nameOnce = true → s.used.contains (.mine, m.name, .ignition) = false) ∧
      (g.noAttack = true → m.attacks = 0) ∧
      s.me.locked.contains m.name = false ∧ s.ignTributesOk i g.cost ts = true) ∧
    s'.window = some .activation ∧ s'.priority = .opp ∧ s'.pending = [] ∧
    ∃ l, s'.chain = [l] ∧ l.speed = 1 ∧ l.who = .mine ∧ ∀ p ∈ l.after, p.misses = false := by
  obtain ⟨u, hu, rfl⟩ := State.step_core h
  obtain ⟨hp, hw, hpr, hc⟩ := State.stepCore_turn hu rfl
  simp only [State.turnAction] at hc
  obtain ⟨-, hmain, -, hpe, hw', hpr', -, l, hl, hsp, -, hwho, haf⟩ := State.ignite_spec hc
  obtain ⟨m, g, hm, hg, hf, -, h5, hn, h6, h7, h8, -⟩ := State.ignite_cond hc
  have hch := (hs.idle hw).1
  rw [hch] at hl
  have hadj := State.adjust_window (s := u) (by rw [hw']; rfl) s.battle.isSome
  exact ⟨hmain, hw, hp, hpr, ⟨m, g, hm, hg, hf, h5, hn, h6, h7, h8⟩, hadj.1.trans hw', hadj.2.trans hpr',
    (State.adjust_pending (by simp [hl]) _).trans hpe, l, (State.adjust_chain _ _).trans hl, hsp, hwho, haf⟩

/-- **「1 回合 1 次」**：这回合用过起动效果的怪兽不能再发动（「这个卡名的效果 1 回合只能使用 1 次」的也一样） -/
theorem State.ignite_once {s : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster} {g : IgnAbility}
    (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g) (ho : g.perCopy = true)
    (hu : m.onceUsed = true) : s.ignite i ts t = none := by
  simp [State.ignite, hm, hg, ho, hu]

/-- **「这个效果发动的回合，这张卡不能攻击」**：攻击过的怪兽不能发动 -/
theorem State.ignite_attacked {s : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g) (hn : g.noAttack = true)
    (ha : m.attacks ≠ 0) : s.ignite i ts t = none := by
  simp [State.ignite, hm, hg, hn, ha]

/-- **「这个卡名的效果 1 回合只能使用 1 次」**（光子蜥蜴）：这回合自己发动过同名卡的这个起动效果的话，
哪一只都不能再发动（同名的另一只怪兽、离场之后再回来的这一只都一样） -/
theorem State.ignite_nameOnce_used {s : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g) (hn : g.nameOnce = true)
    (hu : s.used.contains (.mine, m.name, .ignition) = true) : s.ignite i ts t = none := by
  have hu' : (Side.mine, m.name, Ability.ignition) ∈ s.used := by simpa using hu
  simp [State.ignite, hm, hg, hn, hu']

/-- 发动「这个卡名的效果 1 回合只能使用 1 次」的起动效果之后，卡名记了下来（之后发动被无效也一样）；
和 `State.ignite_nameOnce_used` 合起来：这回合同名卡不能再发动这个效果 -/
theorem State.ignite_nameOnce {s x : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g) (hn : g.nameOnce = true)
    (h : s.ignite i ts t = some x) : x.used.contains (.mine, m.name, .ignition) = true := by
  obtain ⟨m', g', hm', hg', -, -, -, -, -, -, -, -, -, hx⟩ := State.ignite_cond h
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  simp [hx, hn]

/-- 别的起动效果发动时不记卡名 -/
theorem State.ignite_not_nameOnce {s x : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g) (hn : g.nameOnce = false)
    (h : s.ignite i ts t = some x) : x.used = s.used := by
  obtain ⟨m', g', hm', hg', -, -, -, -, -, -, -, -, -, hx⟩ := State.ignite_cond h
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  simp [hx, hn]


theorem mem_dropIdxs_of_getElem? {α : Type} (idxs : List Nat) : ∀ (l : List α) (base k : Nat) (a : α),
    l[k]? = some a → base + k ∉ idxs → a ∈ dropIdxs idxs l base
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, b, 0, a, h, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Nat.add_zero] at hn
    simp [dropIdxs, hn]
  | x :: xs, b, k + 1, a, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_dropIdxs_of_getElem? idxs xs (b + 1) k a h (by rw [show b + 1 + k = b + (k + 1) by omega]; exact hn)
    simp only [dropIdxs]
    split
    · exact this
    · exact List.mem_cons_of_mem _ this

/-- 发动之后，这只怪兽（没有作为代价被解放的话）还在场上，记下了「这回合用过了」；
「发动的回合不能攻击」的记下了「不能攻击」（`State.attackBlocked_noAttack`） -/
theorem State.ignite_marks {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) (hi : i ∉ ts) :
    ∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧
      ∃ m' ∈ x.me.monsters, m'.id = m.id ∧ (g.perCopy = true → m'.onceUsed = true) ∧
        (g.noAttack = true → m'.limit = .noAttack) := by
  obtain ⟨m, g, hm, hg, -, -, -, -, -, -, -, -, hx, -⟩ := State.ignite_cond h
  refine ⟨m, g, hm, hg, g.use (m.dropMats (g.cost.detachIdxs ts)), ?_, rfl,
    fun ho => by simp [IgnAbility.use, Monster.dropMats, ho], fun hn => by simp [IgnAbility.use, Monster.dropMats, hn]⟩
  have hmon : ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine (g.cost.handCost.pay ts)).me.monsters =
      s.me.monsters := Cost.pay_monsters _ _ _
  have hm0 : ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
      (g.cost.handCost.pay ts)).me.monsters[i]? = some m := by rw [hmon]; exact hm
  have := State.payCost_monsters (((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    (g.cost.handCost.pay ts)).detachMats .mine i (g.cost.detachIdxs ts)) .mine i g.use (g.cost.tributeIdxs ts)
    (why := g.cost.why)
  rw [State.detachMats_monsters _ .mine i _ hm0] at this
  simp only [State.player, hmon] at this
  rw [hx]
  unfold State.payIgn
  rw [show ∀ (t : State), (t.modifyPlayer .mine (·.swearOath g.oath)).me.monsters = t.me.monsters from
    fun _ => rfl, this]
  refine mem_dropIdxs_of_getElem? _ _ 0 i _ (by rw [getElem?_updateAt_self, getElem?_updateAt_self, hm]; rfl) ?_
  cases g.cost <;> simp [IgnCost.tributeIdxs, hi]

/-! ## 诱发即时效果 -/


theorem State.quickEffect_cond {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    ∃ m q, (s.player s.priority).monsters[i]? = some m ∧ m.spec.quick = some q ∧ m.faceUp = true ∧
      q.units ≤ (s.player s.priority).effectsLeft ∧ (q.perCopy = true → m.onceUsed = false) ∧
      (q.nameOnce = true → s.used.contains (s.priority, m.name, .quick) = false) ∧
      s.quickOk s.priority m q = true ∧
      (s.player s.priority).locked.contains m.name = false ∧ m.detachOk q.detach ds = true ∧
      x.me = (s.payQuick s.priority i q ds).me ∧ x.opp = (s.payQuick s.priority i q ds).opp ∧
      x.used = if q.nameOnce then (s.priority, m.name, .quick) :: s.used else s.used := by
  unfold State.quickEffect at h
  dsimp only at h
  cases hm : (s.player s.priority).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hq : m.spec.quick with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, hn⟩, h5⟩, -⟩, h7⟩, -⟩, h8⟩ := hok
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨m, q, rfl, hq, h2, by simpa using h3, fun ho => by simpa [ho] using h4,
              fun ho => by simpa [ho] using hn, h5, by simpa using h7, h8, rfl, rfl, by
                simp only [State.payQuick, State.payCost_used, State.detachMats_used]
                generalize s.priority = who
                cases who <;> rfl⟩
          · contradiction
        · contradiction
      · contradiction

/-- **诱发即时效果的发动**：有优先权的一方（哪一方的回合都可以；开放状态下只有回合玩家）在没有待处理的诱发效果、
连锁没有停下来的时候，发动自己场上表侧表示的怪兽的诱发即时效果。必须满足时点（`State.quickOk`：卡上写的时点，
「对方回合」只有对手能发动，「这张卡被攻击时」）；不能连锁到反击陷阱（咒文速度 3）上；
「1 回合 1 次」的这回合没有发动过，「这个卡名的效果 1 回合只能使用 1 次」的这回合同名卡没有发动过；
不能被「这回合不能发动同名卡」限制；会让局面变大的效果，`Player.effectsLeft` 要够用（`QuickAbility.units`）。
发动之后加入连锁（咒文速度 2），另一方得到优先权；作为代价解放的这张卡的「……时，可以……」错过时点，
其他的效果在连锁结算之后才处理 -/
theorem State.step_quick {s s' : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.step (.quick i t ds) = some s') :
    s.pending = [] ∧ s.resolving = none ∧ (s.window.isSome = true ∨ s.priority = .mine) ∧ s.topSpeed ≤ 2 ∧
    (∃ m q, (s.player s.priority).monsters[i]? = some m ∧ m.spec.quick = some q ∧ m.faceUp = true ∧
      q.units ≤ (s.player s.priority).effectsLeft ∧ (q.perCopy = true → m.onceUsed = false) ∧
      (q.nameOnce = true → s.used.contains (s.priority, m.name, .quick) = false) ∧
      s.quickOk s.priority m q = true ∧
      (s.player s.priority).locked.contains m.name = false ∧ m.detachOk q.detach ds = true) ∧
    s'.window.isSome = true ∧ s'.priority = s.priority.other ∧ s'.pending = [] ∧
    ∃ l, s'.chain = l :: s.chain ∧ l.speed = 2 ∧ l.who = s.priority ∧ ∀ p ∈ l.after, p.misses = false := by
  obtain ⟨u, hc, rfl⟩ := State.step_core h
  cases hr : s.resolving with
  | some neg => simp [State.stepCore, hr] at hc
  | none =>
  cases hp : s.pending with
  | cons p ps =>
    rw [State.stepCore_cons hr hp] at hc
    simp [State.pendStep] at hc
  | nil =>
    replace hc := State.stepCore_main hr hp hc
    simp only [State.stepMain] at hc
    obtain ⟨-, hwm, hsp, hpe, hw, hpr, -, -, l, hl, hls, -, hwho, -, haf⟩ := State.quickEffect_spec hc
    obtain ⟨m, q, hm, hq, h3, h4, h5, hn, h6, h7, h8, -, -, -⟩ := State.quickEffect_cond hc
    have hadj := State.adjust_window (s := u) (by rw [hw]; rfl) s.battle.isSome
    exact ⟨rfl, rfl, hwm, hsp, ⟨m, q, hm, hq, h3, h4, h5, hn, h6, h7, h8⟩, by rw [hadj.1, hw]; rfl,
      hadj.2.trans hpr, (State.adjust_pending (by simp [hl]) _).trans hpe, l, (State.adjust_chain _ _).trans hl,
      hls, hwho, haf⟩

/-- **「1 回合 1 次」**：这回合用过诱发即时效果的怪兽不能再发动（「这个卡名的效果 1 回合只能使用 1 次」的也一样） -/
theorem State.quickEffect_once {s : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster} {q : QuickAbility}
    (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q) (ho : q.perCopy = true)
    (hu : m.onceUsed = true) : s.quickEffect i t ds = none := by
  simp [State.quickEffect, hm, hq, ho, hu]

/-- **「对方回合才能发动」**（魔力吸收球体、雷魔神-桑迦）：回合玩家不能发动 -/
theorem State.quickEffect_oppTurn {s : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster} {q : QuickAbility}
    (hp : s.priority = .mine) (hm : s.me.monsters[i]? = some m) (hq : m.spec.quick = some q)
    (ho : q.oppTurn = true) : s.quickEffect i t ds = none := by
  simp [State.quickEffect, State.quickOk, State.player, hp, hm, hq, ho]

/-- **「这张卡被攻击时」**（雷魔神-桑迦）：不是这只怪兽被攻击的话不能发动 -/
theorem State.quickEffect_attacked {s : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster} {q : QuickAbility}
    (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q) (ha : q.attacked = true)
    (hb : ∀ b, s.battle = some b → b.target ≠ some m.id) : s.quickEffect i t ds = none := by
  have : s.quickOk s.priority m q = false := by
    unfold State.quickOk
    cases hbt : s.battle with
    | none => simp [ha]
    | some b => simp [ha, hb b hbt]
  simp [State.quickEffect, hm, hq, this]

/-- **「这个卡名的效果 1 回合只能使用 1 次」**：这回合发动的一方发动过同名卡的这个诱发即时效果的话，
哪一只都不能再发动 -/
theorem State.quickEffect_nameOnce_used {s : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster} {q : QuickAbility}
    (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q) (hn : q.nameOnce = true)
    (hu : s.used.contains (s.priority, m.name, .quick) = true) : s.quickEffect i t ds = none := by
  have hu' : (s.priority, m.name, Ability.quick) ∈ s.used := by simpa using hu
  simp [State.quickEffect, hm, hq, hn, hu']

/-- 发动「这个卡名的效果 1 回合只能使用 1 次」的诱发即时效果之后，发动的一方和卡名记了下来 -/
theorem State.quickEffect_nameOnce {s x : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster} {q : QuickAbility}
    (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q) (hn : q.nameOnce = true)
    (h : s.quickEffect i t ds = some x) : x.used.contains (s.priority, m.name, .quick) = true := by
  obtain ⟨m', q', hm', hq', -, -, -, -, -, -, -, -, -, hx⟩ := State.quickEffect_cond h
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  rw [hq, Option.some.injEq] at hq'
  subst hq'
  simp [hx, hn]

theorem dropIdxs_single_lt {α : Type} (i : Nat) : ∀ (l : List α) (b : Nat), i < b → dropIdxs [i] l b = l
  | [], _, _ => rfl
  | x :: xs, b, h => by
    have hb : b ≠ i := by omega
    simp only [dropIdxs, List.mem_singleton, hb, ↓reduceIte, dropIdxs_single_lt i xs (b + 1) (by omega)]

theorem length_dropIdxs_single {α : Type} (i : Nat) : ∀ (l : List α) (b : Nat), b ≤ i → i < b + l.length →
    (dropIdxs [i] l b).length + 1 = l.length
  | [], _, _, h => by simp at h; omega
  | x :: xs, b, h1, h2 => by
    simp only [dropIdxs, List.mem_singleton]
    by_cases hb : b = i
    · simp only [hb, ↓reduceIte, dropIdxs_single_lt i xs (i + 1) (by omega), List.length_cons]
    · have := length_dropIdxs_single i xs (b + 1) (by omega) (by simp at h2; omega)
      simp only [hb, ↓reduceIte, List.length_cons]
      omega

/-- 发动之后：代价是解放这张卡的话，它离开了怪兽区（怪兽区少了一只）；否则它还在场上，
「1 回合 1 次」的记下了「这回合用过了」 -/
theorem State.quickEffect_marks {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    ∃ m q, (s.player s.priority).monsters[i]? = some m ∧ m.spec.quick = some q ∧
      (q.tribute = true → (x.player s.priority).monsters.length + 1 = (s.player s.priority).monsters.length) ∧
      (q.tribute = false → ∃ m' ∈ (x.player s.priority).monsters, m'.id = m.id ∧
        (q.perCopy = true → m'.onceUsed = true)) := by
  obtain ⟨m, q, hm, hq, -, -, -, -, -, -, -, hme, hopp, -⟩ := State.quickEffect_cond h
  have hx : (x.player s.priority).monsters =
      dropIdxs (q.tributes i) (updateAt q.use (updateAt (Monster.dropMats ds) (s.player s.priority).monsters i) i) := by
    have hp : x.player s.priority = (s.payQuick s.priority i q ds).player s.priority := by
      generalize s.priority = who at hme hopp ⊢
      cases who <;> simp [State.player, hme, hopp]
    rw [hp]
    unfold State.payQuick
    rw [State.payCost_monsters, State.detachMats_monsters (s.modifyPlayer s.priority (·.spend q.units)) s.priority i ds
      (by rw [State.spend_monsters]; exact hm), State.spend_monsters]
  have hi := lt_length_of_getElem? hm
  refine ⟨m, q, hm, hq, fun ht => ?_, fun ht => ⟨q.use (m.dropMats ds), ?_, rfl,
    fun ho => by simp [QuickAbility.use, Monster.dropMats, ho]⟩⟩
  · rw [hx, show q.tributes i = [i] by simp [QuickAbility.tributes, ht]]
    have := length_dropIdxs_single i (updateAt q.use (updateAt (Monster.dropMats ds) (s.player s.priority).monsters i) i)
      0 (Nat.zero_le _) (by rw [length_updateAt, length_updateAt]; omega)
    rw [length_updateAt, length_updateAt] at this
    exact this
  · rw [hx, show q.tributes i = [] by simp [QuickAbility.tributes, ht]]
    exact mem_dropIdxs_of_getElem? [] _ 0 i _ (by rw [getElem?_updateAt_self, getElem?_updateAt_self, hm]; rfl)
      (by simp)

/-! ## 取除超量素材 -/

/-- **取除超量素材**：超量怪兽还在原来的位置，少了取除的那几个素材（`ds` 是第几个）；
取除的素材送去**持有者**的墓地（自己的卡去自己的墓地，夺来的对方的卡去对方的墓地）；
这不是「从场上送去墓地」，什么都不诱发，连锁也不变 -/
theorem State.detachMats_spec (s : State) (who : Side) (i : Nat) (ds : List Nat) {m : Monster}
    (hm : (s.player who).monsters[i]? = some m) :
    ((s.detachMats who i ds).player who).monsters[i]? = some { m with xyzMats := dropIdxs ds m.xyzMats } ∧
    ((s.detachMats who i ds).player who).grave =
      (s.player who).grave ++ ((pickIdxs ds m.xyzMats).filter fun x => !x.2).map Prod.fst ∧
    ((s.detachMats who i ds).player who.other).grave =
      (s.player who.other).grave ++ ((pickIdxs ds m.xyzMats).filter fun x => x.2).map Prod.fst ∧
    (s.detachMats who i ds).pending = s.pending ∧ (s.detachMats who i ds).chain = s.chain := by
  refine ⟨State.detachMats_getElem s who i ds hm, ?_, ?_, State.detachMats_pending s who i ds,
    State.detachMats_chain s who i ds⟩ <;>
    unfold State.detachMats <;> rw [hm] <;> cases who <;> rfl

/-- 取除的个数和素材的个数 -/
theorem Monster.detachOk_le {m : Monster} {n : Nat} {ds : List Nat} (h : m.detachOk n ds = true) :
    ds.length = n ∧ n ≤ m.xyzMats.length := by
  simp only [Monster.detachOk, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.2, ?_⟩
  rw [← h.2]
  exact (mem_combos_range h.1.1 h.1.2).2

/-- 同时诱发的效果排过一次顺序之后再排，顺序不变 -/
theorem segoc_segoc (l : List Pend) : segoc (segoc l) = segoc l := by
  let F (a : Bool × Side) (l : List Pend) := l.filter fun p => decide ((p.optional, p.who) = a)
  have hs : ∀ l, segoc l = F (false, .mine) l ++ F (false, .opp) l ++ F (true, .mine) l ++ F (true, .opp) l := by
    intro l
    have e : ∀ (o : Bool) (w : Side), (fun p : Pend => (if o then p.optional else !p.optional) && p.who == w) =
        fun p => decide ((p.optional, p.who) = (o, w)) := by
      intro o w; funext p; cases o <;> cases p.optional <;> cases p.who <;> cases w <;> simp
    have e1 := e false .mine
    have e2 := e false .opp
    have e3 := e true .mine
    have e4 := e true .opp
    simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2 e3 e4
    simp only [segoc, F, e1, e2, e3, e4]
  have hfa : ∀ a x y, F a (x ++ y) = F a x ++ F a y := fun _ x y => List.filter_append x y
  have hff : ∀ a b l, F a (F b l) = if a = b then F b l else [] := by
    intro a b l
    simp only [F, List.filter_filter]
    split
    · subst_vars; exact List.filter_congr fun p _ => Bool.and_self _
    · rename_i hab
      exact List.filter_eq_nil_iff.2 fun p _ h => hab (by simp at h; rw [← h.1, h.2])
  rw [hs (segoc l), hs l]
  simp only [hfa, hff]
  simp

/-- 没有连着任何怪兽的卡：`SetCard.attachedTo []` 一张也不选 -/
theorem filter_attachedTo_nil (l : List SetCard) : l.filter (SetCard.attachedTo []) = [] :=
  List.filter_eq_nil_iff.2 fun c _ => by unfold SetCard.attachedTo; split <;> simp

/-- 不解放怪兽的话，支付代价不诱发效果 -/
theorem State.payCost_nil_pending (s : State) (who : Side) (i : Nat) (use : Monster → Monster)
    {why : Gone} : (s.payCost who i use [] why).pending = segoc s.pending := by
  cases who <;>
    simp [State.payCost, State.toGrave, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
      State.releaseWith, pickIdxs_nil, Side.other, filter_attachedTo_nil, segoc_segoc] <;> split <;> rfl

/-- 代价是取除超量素材的起动效果，支付代价之后：这只怪兽还在原来的位置，少了取除的素材；没有诱发的效果 -/
theorem State.payIgn_detach {s : State} {i : Nat} {g : IgnAbility} {ts : List Nat} {m : Monster} {n : Nat}
    (hm : s.me.monsters[i]? = some m) (hc : g.cost = .detach n) :
    (s.payIgn i g ts).me.monsters = updateAt g.use (updateAt (Monster.dropMats ts) s.me.monsters i) i ∧
    (s.payIgn i g ts).pending = segoc s.pending := by
  have hm0 : (s.modifyPlayer .mine (·.spend g.units)).me.monsters[i]? = some m := hm
  have h1 := State.payCost_monsters ((s.modifyPlayer .mine (·.spend g.units)).detachMats .mine i ts) .mine i g.use []
    (why := .released)
  rw [State.detachMats_monsters _ .mine i _ hm0, dropIdxs_nil] at h1
  simp only [State.player] at h1
  unfold State.payIgn
  rw [hc, show ∀ t : State, t.modifyPlayer .mine ((IgnCost.detach n).handCost.pay ts) = t from fun _ => rfl]
  simp only [IgnCost.detachIdxs, IgnCost.tributeIdxs, IgnCost.why]
  exact ⟨h1, by rw [State.modifyPlayer_pending, State.payCost_nil_pending, State.detachMats_pending,
    State.modifyPlayer_pending]⟩

/-- 起动效果的一环上放的是支付代价时诱发的效果（解放的怪兽的，丢弃的手卡的） -/
theorem State.ignite_after {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    ∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧ ∃ l, x.chain = l :: s.chain ∧
      l.after = ((s.payIgn i g ts).pending ++ if g.send then [] else
        discardFires .mine false false (g.cost.handCost.discarded ts s.me)).filter fun p => !p.misses := by
  unfold State.ignite at h
  split at h
  · rename_i m hm
    split at h
    · rename_i g hg
      split at h
      · dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            refine ⟨m, g, hm, hg, _, by rw [(State.payIgn_frame s i g ts).chain], ?_⟩
            dsimp only
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **起动效果的誓约**：这回合已经做过誓约禁止的事的话（幻奏的音姬 天才之莫扎特：特殊召唤过光属性以外的怪兽），
这个起动效果不能发动 -/
theorem State.ignite_oath {s : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (h : s.oathOk .mine g.oath = false) : s.ignite i ts t = none := by
  simp [State.ignite, hm, hg, h]

/-- 发动了有誓约的起动效果，誓约就记了下来（没有誓约的话什么也不记），也记在连锁的这一环上
（发动被无效的话去掉：`State.resolveBody_negated_oath_effect`） -/
theorem State.ignite_swear {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    ∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧
      x.me.oaths = s.me.oaths ++ (if g.oath.any then [g.oath] else []) ∧
      ∃ l, x.chain = l :: s.chain ∧ l.card = none ∧ l.oath = g.oath := by
  unfold State.ignite at h
  split at h
  · rename_i m hm
    split at h
    · rename_i g hg
      split at h
      · dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨m, g, hm, hg, State.payIgn_oaths s i g ts, _,
              by rw [(State.payIgn_frame s i g ts).chain], rfl, rfl⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **取除超量素材作为代价的起动效果**（手甲射手「把这张卡 1 个超量素材取除才能发动」）：
超量素材不够的话不能发动 -/
theorem State.ignite_detach_short {s : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} {n : Nat} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (hc : g.cost = .detach n) (hn : m.xyzMats.length < n) : s.ignite i ts t = none := by
  cases h : s.ignite i ts t with
  | none => rfl
  | some x =>
    obtain ⟨m', g', hm', hg', -, -, -, -, -, -, hok, -, -⟩ := State.ignite_cond h
    rw [hm, Option.some.injEq] at hm'
    subst hm'
    rw [hg, Option.some.injEq] at hg'
    subst hg'
    rw [hc] at hok
    simp only [State.ignTributesOk, hm] at hok
    have := (Monster.detachOk_le hok).2
    omega

/-- **取除超量素材作为代价的起动效果的发动**：正好取除 `n` 个（素材至少要有 `n` 个；取除哪几个由自己选），
这只怪兽留在场上，少了取除的素材；取除的素材送去墓地不是「从场上送去墓地」，什么都不诱发：
连锁 1 上没有别的效果（解放怪兽作为代价的话，解放的怪兽诱发的效果放在这一环上） -/
theorem State.step_ignite_detach {s s' : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} {n : Nat} (hs : s.WF) (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (hc : g.cost = .detach n) (h : s.stepCore (.ignite i ts t) = some s') :
    ts.length = n ∧ n ≤ m.xyzMats.length ∧
    (∃ m' ∈ s'.me.monsters, m'.id = m.id ∧ m'.xyzMats = dropIdxs ts m.xyzMats) ∧
    ∃ l, s'.chain = [l] ∧ l.after = [] := by
  obtain ⟨hp, hw, -, hc'⟩ := State.stepCore_turn h rfl
  simp only [State.turnAction] at hc'
  obtain ⟨m1, g1, hm1, hg1, -, -, -, -, -, -, hok, -, hx, -⟩ := State.ignite_cond hc'
  rw [hm, Option.some.injEq] at hm1
  subst hm1
  rw [hg, Option.some.injEq] at hg1
  subst hg1
  rw [hc] at hok
  simp only [State.ignTributesOk, hm] at hok
  obtain ⟨hl, hle⟩ := Monster.detachOk_le hok
  obtain ⟨hmon, hpend⟩ := State.payIgn_detach (ts := ts) hm hc
  obtain ⟨m2, g2, hm2, hg2, l, hl2, haf⟩ := State.ignite_after hc'
  rw [hm, Option.some.injEq] at hm2
  subst hm2
  rw [hg, Option.some.injEq] at hg2
  subst hg2
  refine ⟨hl, hle, ⟨g.use (m.dropMats ts), ?_, rfl, rfl⟩, l, ?_, ?_⟩
  · rw [hx, hmon]
    exact List.mem_of_getElem? (by rw [getElem?_updateAt_self, getElem?_updateAt_self, hm]; rfl)
  · rw [hl2, (hs.idle hw).1]
  · rw [haf, hpend, hp, hc]
    cases g.send <;> rfl

theorem SetCard.attachedTo_nil (c : SetCard) : SetCard.attachedTo [] c = false := by
  unfold SetCard.attachedTo
  split <;> rfl

theorem State.payCost_nil_hand (s : State) (i : Nat) (use : Monster → Monster)
    {why : Gone} :
    (s.payCost .mine i use [] why).me.hand = s.me.hand ∧ (s.payCost .mine i use [] why).me.grave = s.me.grave := by
  simp [State.payCost, State.toGrave, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
    State.releaseWith, pickIdxs_nil, Side.other, Player.put, Player.bury, SetCard.attachedTo_nil]

theorem State.detachMats_nil_hand (s : State) (i : Nat) :
    (s.detachMats .mine i []).me.hand = s.me.hand ∧ (s.detachMats .mine i []).me.grave = s.me.grave := by
  unfold State.detachMats
  split <;> simp [State.modifyPlayer, Side.other, pickIdxs_nil]

/-- 代价是丢弃手卡的起动效果，支付代价之后：丢弃的手卡送去墓地（「被丢弃时」诱发的效果不在 `pending` 里，
直接放在连锁的这一环上，见 `State.ignite_after`） -/
theorem State.payIgn_discard {s : State} {i : Nat} {g : IgnAbility} {ts : List Nat} {n : Nat} {f : CardFilter}
    (hc : g.cost = .discard n f) :
    (s.payIgn i g ts).me.hand = dropIdxs ts s.me.hand ∧
    (s.payIgn i g ts).me.grave = s.me.grave ++ pickIdxs ts s.me.hand ∧
    (s.payIgn i g ts).pending = segoc s.pending := by
  unfold State.payIgn
  rw [hc]
  simp only [IgnCost.detachIdxs, IgnCost.tributeIdxs, IgnCost.handCost, IgnCost.why]
  have h1 := State.payCost_nil_hand (((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.discard n f).pay ts)).detachMats .mine i []) i g.use (why := .released)
  have h2 := State.detachMats_nil_hand ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.discard n f).pay ts)) i
  refine ⟨?_, ?_, by rw [State.modifyPlayer_pending, State.payCost_nil_pending, State.detachMats_pending,
    State.modifyPlayer_pending, State.modifyPlayer_pending]⟩
  · simp only [State.modifyPlayer, Player.swearOath] at h1 h2 ⊢
    rw [h1.1, h2.1]
    rfl
  · simp only [State.modifyPlayer, Player.swearOath] at h1 h2 ⊢
    rw [h1.2, h2.2]
    rfl

/-- **丢弃手卡作为代价的起动效果的发动**（贤者 喀戎「丢弃 1 张魔法卡」、命运英雄 扣杀人「从手卡把 1 张「命运英雄」卡送去墓地」）：
正好丢弃 `n` 张满足条件的手卡（手卡不够就不能发动；丢弃哪几张由自己选），丢弃的手卡送去墓地：
连锁 1 上放的只有丢弃的卡「被丢弃时」诱发的、不会错过时点的效果（`Card.discardFires`；「从手卡送去墓地」的代价
（`IgnAbility.send`）什么都不诱发），连锁结算之后发动。没有「1 回合 1 次」的话，有手卡就可以一直发动（每次少一张手卡） -/
theorem State.step_ignite_discard {s s' : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} {n : Nat} {f : CardFilter} (hs : s.WF) (hm : s.me.monsters[i]? = some m)
    (hg : m.spec.ignition = some g) (hc : g.cost = .discard n f)
    (h : s.stepCore (.ignite i ts t) = some s') :
    ts.length = n ∧ n ≤ s.me.hand.length ∧ (∀ c ∈ pickIdxs ts s.me.hand, f.matches c = true) ∧
    s'.me.hand = dropIdxs ts s.me.hand ∧ s'.me.grave = s.me.grave ++ pickIdxs ts s.me.hand ∧
    ∃ l, s'.chain = [l] ∧
      l.after = (if g.send then [] else discardFires .mine false false (pickIdxs ts s.me.hand)).filter
        fun p => !p.misses := by
  obtain ⟨hp, hw, -, hc'⟩ := State.stepCore_turn h rfl
  simp only [State.turnAction] at hc'
  obtain ⟨m1, g1, hm1, hg1, -, -, -, -, -, -, hok, -, hx, -⟩ := State.ignite_cond hc'
  rw [hm, Option.some.injEq] at hm1
  subst hm1
  rw [hg, Option.some.injEq] at hg1
  subst hg1
  rw [hc] at hok
  simp only [State.ignTributesOk, Cost.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hinc, hlen⟩, hall⟩, hf⟩ := hok
  have hle := (mem_combos_range hinc (List.all_eq_true.2 hall)).2
  obtain ⟨hhand, hgrave, hpend⟩ := State.payIgn_discard (s := s) (i := i) (ts := ts) hc
  obtain ⟨m2, g2, hm2, hg2, l, hl2, haf⟩ := State.ignite_after hc'
  rw [hm, Option.some.injEq] at hm2
  subst hm2
  rw [hg, Option.some.injEq] at hg2
  subst hg2
  refine ⟨hlen, hlen ▸ hle, hf, by rw [hx, hhand], by rw [hx, hgrave], l, ?_, ?_⟩
  · rw [hl2, (hs.idle hw).1]
  · rw [haf, hpend, hp, hc]
    rfl

/-- **取除超量素材作为代价的诱发即时效果**（龙卷龙、风纪宫司 祝词「把这张卡 1 个超量素材取除才能发动」）：
发动的话正好取除 `q.detach` 个，素材至少要有这么多个 -/
theorem State.quickEffect_detach {s x : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster}
    {q : QuickAbility} (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q)
    (h : s.quickEffect i t ds = some x) : ds.length = q.detach ∧ q.detach ≤ m.xyzMats.length := by
  obtain ⟨m', q', hm', hq', -, -, -, -, -, -, hd, -, -, -⟩ := State.quickEffect_cond h
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  rw [hq, Option.some.injEq] at hq'
  subst hq'
  exact Monster.detachOk_le hd

/-- 超量素材不够的话不能发动 -/
theorem State.quickEffect_detach_short {s : State} {i : Nat} {t : Option Target} {ds : List Nat} {m : Monster}
    {q : QuickAbility} (hm : (s.player s.priority).monsters[i]? = some m) (hq : m.spec.quick = some q)
    (hn : m.xyzMats.length < q.detach) : s.quickEffect i t ds = none := by
  cases h : s.quickEffect i t ds with
  | none => rfl
  | some x =>
    have := (State.quickEffect_detach hm hq h).2
    omega

/-- **雷魔神-桑迦的效果**：以攻击的怪兽为对象结算，记下它现在的攻击力 -/
theorem State.resolve_zeroAttacker (s : State) (who : Side) (b : Attack) (a : Monster) (hb : s.battle = some b)
    (ha : s.me.monster? b.attacker = some a) :
    s.resolve who .zeroAttacker (some (.monster b.attacker)) =
      { s with battle := some { b with zeroAtk := some (s.atkOf .mine a) } } := by
  simp [State.resolve, hb, ha]

/-- 记下桑迦的效果结算时的攻击力不改变「只在伤害步骤内」的变化（它只看攻击的怪兽、攻击对象和这是哪一步） -/
theorem State.battleMod_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) :
    ({ s with battle := some { b with zeroAtk := z } } : State).battleMod side m = s.battleMod side m := by
  simp only [State.battleMod, hb]

/-- 也不改变按条件的持续变化 -/
theorem State.flux_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) (l : List Nat) :
    ({ s with battle := some { b with zeroAtk := z } } : State).flux side m l = s.flux side m l := by
  cases s
  cases hb
  rfl

/-- 也不改变怪兽不受哪些卡的影响 -/
theorem State.deaf_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) :
    ({ s with battle := some { b with zeroAtk := z } } : State).deaf side m = s.deaf side m := by
  cases s
  cases hb
  rfl

theorem State.atkWith_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) (c : Mods) :
    ({ s with battle := some { b with zeroAtk := z } } : State).atkWith side m c = s.atkWith side m c := by
  simp only [State.atkWith, State.battleMod_zeroAtk s b z hb, State.deaf_zeroAtk s b z hb, State.flux_zeroAtk s b z hb]
  rfl

/-- 记下桑迦的效果结算时的攻击力也不改变「只在伤害计算时」的变化 -/
theorem State.clashMods_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) :
    ({ s with battle := some { b with zeroAtk := z } } : State).clashMods side m = s.clashMods side m := by
  simp only [State.clashMods, State.atkNoClash, State.atkWith_zeroAtk s b z hb, State.deaf_zeroAtk s b z hb, hb]
  rfl

theorem State.atkOf_zeroAtk (s : State) (b : Attack) (z : Option Nat) (hb : s.battle = some b) (side : Side)
    (m : Monster) : ({ s with battle := some { b with zeroAtk := z } } : State).atkOf side m = s.atkOf side m := by
  simp only [State.atkOf, State.clashMods_zeroAtk s b z hb, State.atkWith_zeroAtk s b z hb]

/-- 结算之后，这次伤害计算时攻击的怪兽的攻击力是 0 -/
theorem State.battleAtk_zero (s : State) (who : Side) (b : Attack) (a : Monster) (hb : s.battle = some b)
    (ha : s.me.monster? b.attacker = some a) :
    (s.resolve who .zeroAttacker (some (.monster b.attacker))).battleAtk
      { b with zeroAtk := some (s.atkOf .mine a) } a = 0 := by
  rw [State.resolve_zeroAttacker s who b a hb ha]
  simp [State.battleAtk, State.atkOf_zeroAtk s b _ hb]

/-- 之后再有攻击力的修正的话照样加减：伤害计算时的攻击力是那时的攻击力减去桑迦的效果结算时的攻击力
（真实的规则：先变成 0，之后的修正加在 0 上面） -/
theorem State.battleAtk_some (s : State) (b : Attack) (a : Monster) (z : Nat) (hz : b.zeroAtk = some z) :
    s.battleAtk b a = s.atkOf .mine a - z := by
  simp [State.battleAtk, hz]

/-! ## 怪兽效果的发动无效 -/

/-- **「怪兽的效果发动时」**：连锁上最后一环是怪兽的效果（没有发动的卡：手坑、诱发效果、起动效果、诱发即时效果；
不是在墓地发动的魔法·陷阱卡的效果 `Link.spellFx`）；`opp` 为真时只限对方发动的 -/
theorem State.triggerOk_monsterEffect (s : State) (who : Side) (opp : Bool) :
    s.triggerOk who (.monsterEffect opp) = true ↔
      ∃ l ls, s.chain = l :: ls ∧ l.card = none ∧ l.spellFx = false ∧ (opp = true → l.who ≠ who) := by
  unfold State.triggerOk
  cases h : s.chain with
  | nil => simp
  | cons l ls => cases opp <;> simp [Option.isNone_iff_eq_none, and_assoc]

/-- 在场上发动的诱发效果（反转效果、召唤成功时的效果）记住这只怪兽 -/
theorem Monster.fires_field_mon {m : Monster} {side : Side} {ev : TrigEvent} {p : Pend}
    (hev : ∀ b, ev ≠ .toGrave b) (hn : ev ≠ .negated)
    (hm : ∀ h c, ev ≠ .material h c) (hp : p ∈ m.fires side ev) : p.mon = some m.id := by
  unfold Monster.fires at hp
  split at hp
  · split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      cases ev with
      | toGrave b => exact absurd rfl (hev b)
      | negated => exact absurd rfl hn
      | material h c => exact absurd rfl (hm h c)
      | _ => rfl
    · simp at hp
  · simp at hp

/-- 离场时诱发、在墓地里发动的效果不记（「那只怪兽破坏」破坏不了墓地里的卡） -/
theorem Monster.fires_grave_mon {m : Monster} {side : Side} {g : Gone} {p : Pend}
    (hp : p ∈ m.fires side (.toGrave g)) : p.mon = none := by
  unfold Monster.fires at hp
  split at hp
  · split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      rfl
    · simp at hp
  · simp at hp

/-- 诱发即时效果的一环记住发动效果的怪兽 -/
theorem State.quickEffect_mon {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    ∃ m l, (s.player s.priority).monsters[i]? = some m ∧ x.chain = l :: s.chain ∧ l.mon = some m.id ∧
      l.onSummon = false := by
  unfold State.quickEffect at h
  dsimp only at h
  cases hm : (s.player s.priority).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hq : m.spec.quick with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      simp only at h
      split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨m, _, rfl, by rw [(State.payQuick_frame s s.priority i q ds).chain], rfl, rfl⟩
          · contradiction
        · contradiction
      · contradiction

/-- 起动效果的一环记住发动效果的怪兽 -/
theorem State.ignite_mon {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    ∃ m l, s.me.monsters[i]? = some m ∧ x.chain = l :: s.chain ∧ l.mon = some m.id ∧ l.onSummon = false := by
  unfold State.ignite at h
  split at h
  · rename_i m hm
    split at h
    · rename_i g hg
      split at h
      · dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨m, _, hm, by rw [(State.payIgn_frame s i g ts).chain], rfl, rfl⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 「那只怪兽破坏」：编号是 `id` 的表侧表示的怪兽离场（不会被这个效果破坏的留着，`State.spares`），其他的怪兽都留着 -/
theorem State.destroyFaceUp_monsters (s : State) (id : Nat) (src : Option Source) (side : Side) :
    ((s.destroyFaceUp id src).player side).monsters =
      (s.player side).monsters.filter fun m => !(m.id == id && m.faceUp && !s.spares src side m) := by
  cases side <;> simp [State.destroyFaceUp, State.breaks, State.removeMonsters, State.release, State.dropMonsters,
    State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other]

/-- 已经变成里侧表示的怪兽是另一张卡了，不会被破坏 -/
theorem State.destroyFaceUp_faceDown (s : State) (id : Nat) (src : Option Source) (side : Side) {m : Monster}
    (hm : m ∈ (s.player side).monsters) (hf : m.faceUp = false) :
    m ∈ ((s.destroyFaceUp id src).player side).monsters := by
  rw [State.destroyFaceUp_monsters]
  simp [hm, hf]

theorem State.finishLink_monsters (s : State) (l : Link) (side : Side) :
    ((s.finishLink l).player side).monsters = (s.player side).monsters := by
  unfold State.finishLink
  split
  · cases side <;> cases l.who <;> rfl
  · rfl

/-- **发动无效**（死灵骑士、无偿交换、盗贼的七道具……）：被无效的那一环记下来（结算到它的时候不处理效果）；
被无效的是怪兽的效果的话，结算之后场上没有发动效果的那只怪兽了（还表侧表示在场上的话被破坏；
不会被这个效果破坏的话留在场上，`State.spares`） -/
theorem State.resolveBody_negate {s : State} {neg : List Nat} {pos : Nat} {l : Link} {bribe : Bool} {k : Nat}
    {victim : Side} {mon : Option Nat} (hg : s.gameOver = false) (hn : pos ∉ neg) (hm : s.monNegated l = false)
    (hx : s.trapNegated l = false)
    (ht : l.trig = none) (he : l.effect = .negateActivation bribe) (hr : l.ref = some (.link k victim mon)) :
    (s.resolveBody neg pos l).2 = k :: neg ∧
      ∀ id, mon = some id → ∀ side, ∀ m ∈ ((s.resolveBody neg pos l).1.player side).monsters,
        m.id = id → m.faceUp = false ∨
          (if bribe then s.modifyPlayer victim (·.draw 1) else s).spares (some l.source) side m = true := by
  unfold State.resolveBody
  simp only [hg, hn, hm, hx, ht, he, hr, Bool.or_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, fun id hid side m hm hmid => ?_⟩
  subst hid
  simp only [State.finishLink_monsters, State.destroyFaceUp_monsters, List.mem_filter] at hm
  have h := hm.2
  simp only [hmid, beq_self_eq_true, Bool.true_and, Bool.not_and, Bool.not_not, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  exact h

/-- **魔宫的贿赂、无偿交换让对方抽 1 张**：对方（连锁上最后一环的控制者）卡组没有卡的话不能发动 -/
theorem State.refFor_bribe_empty {s : State} {who : Side} {l : Link} {ls : List Link} (hc : s.chain = l :: ls)
    (hd : (s.player l.who).deck = []) (t : Option Target) : s.refFor who (.negateActivation true) t = none := by
  cases t <;> simp [State.refFor, hc, hd]

/-- **必发的诱发即时效果**（死灵骑士）：有优先权的一方现在能发动它的话，只能发动它：放弃、发动别的卡、
召唤、攻击……都不合法 -/
theorem State.must_quick {s : State} {a : Action} (hr : s.resolving = none) (hp : s.pending = [])
    (hm : s.mustQuick = true) (ha : a.forcedQuick s = false) : s.step a = none := by
  unfold State.step
  split
  · rfl
  · rw [State.stepCore_nil hr hp]
    simp [State.stepPrio, hm, ha]

/-- **不能特殊召唤的怪兽**（死灵骑士）不能被死者苏生、活死人的呼声、过早的埋葬从墓地特殊召唤 -/
theorem State.refFor_reborn_noSpecial (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) {c : Card} (hc : (s.player side).grave[i]? = some c) (hs : c.canSpecial = false) :
    s.refFor who (.reborn own f dfn neg) (some (.grave side i)) = none := by
  simp [State.refFor, hc, hs]

/-- **以满足条件的怪兽为对象**：苏生纹章、银龙的轰咆这类卡只能以墓地里满足条件的怪兽为对象
（「纹章兽」怪兽、龙族通常怪兽，看的是卡上原本的数值，`CardFilter.matches`） -/
theorem State.refFor_reborn_filter (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) {c : Card} (hc : (s.player side).grave[i]? = some c) (hf : f.matches c.lying = false) :
    s.refFor who (.reborn own f dfn neg) (some (.grave side i)) = none := by
  simp [State.refFor, hc, hf]

/-- 只以自己墓地为对象的卡（`own` 为真）不能以对方墓地的怪兽为对象 -/
theorem State.refFor_reborn_own (s : State) (who : Side) (f : CardFilter) (dfn neg : Bool) (i : Nat) :
    s.refFor who (.reborn true f dfn neg) (some (.grave who.other i)) = none := by
  cases hc : (s.player who.other).grave[i]? <;> cases who <;> simp_all [State.refFor, Side.other]

/-- **破坏全部满足条件的怪兽**（战士抹杀、神之息吹、黑·魔·导·爆·裂·破）：
范围里没有满足条件的怪兽的话不能发动（「表侧表示的」岩石族怪兽只有里侧表示的也不行） -/
theorem State.refFor_destroyMonsters_none (s : State) (who : Side) (mine opp : Bool) (f : MonsterFilter)
    (hm : mine = false ∨ (s.player who).monsters.any (f.matches who who) = false)
    (ho : opp = false ∨ (s.player who.other).monsters.any (f.matches who who.other) = false) :
    s.refFor who (.destroyMonsters mine opp f) none = none := by
  rcases hm with hm | hm <;> rcases ho with ho | ho <;> simp [State.refFor, hm, ho]

/-- **以场上的卡为对象破坏（除外）**（雷破、龙卷、地帝 格兰玛格、黑核）：只能以条件里那一方的卡为对象
（「对方场上的卡」不能以自己的卡为对象） -/
theorem State.refFor_destroyCard_side (s : State) (who : Side) (f : FieldFilter) (b : Bool) (hf : f.side = some .opp)
    (i : Nat) : s.refFor who (.destroyCard f b) (some (.monster who i)) = none ∧
      s.refFor who (.destroyCard f b) (some (.spellTrap who i)) = none := by
  constructor
  · cases h : (s.player who).monsters[i]? <;> cases who <;> simp_all [State.refFor, FieldFilter.ok, Side.other]
  · cases h : (s.player who).spellTraps[i]? <;> cases who <;> simp_all [State.refFor, FieldFilter.ok, Side.other]

/-- 「盖放的卡」（地帝 格兰玛格）不能以表侧表示的卡为对象，「表侧表示的卡」（龙卷）不能以盖放的卡为对象 -/
theorem State.refFor_destroyCard_face (s : State) (who side : Side) (f : FieldFilter) (b : Bool) (i : Nat) :
    (∀ m, (s.player side).monsters[i]? = some m → (if m.faceUp then f.faceUp else f.faceDown) = false →
      s.refFor who (.destroyCard f b) (some (.monster side i)) = none) ∧
    (∀ c, (s.player side).spellTraps[i]? = some c → (if c.faceUp then f.faceUp else f.faceDown) = false →
      s.refFor who (.destroyCard f b) (some (.spellTrap side i)) = none) := by
  constructor
  · intro m hm hf
    simp [State.refFor, hm, FieldFilter.ok, hf]
  · intro c hc hf
    simp [State.refFor, hc, FieldFilter.ok, hf]

/-- **以场上的怪兽为对象破坏（除外）的结算**：编号是 `id` 的怪兽在结算时还是对象的条件里的表示形式的话离场，其他的怪兽都留着 -/
theorem State.resolve_destroyCard_monsters (s : State) (who : Side) (f : FieldFilter) (b : Bool) (id : Nat) (side : Side) :
    ((s.resolve who (.destroyCard f b) (some (.monster id))).player side).monsters =
      (s.player side).monsters.filter fun m => !(m.id == id && (if m.faceUp then f.faceUp else f.faceDown)) := by
  cases b <;> cases side <;> simp [State.resolve, State.burnIf, State.removeMonsters, State.release,
    State.dropMonsters, State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer,
    State.player, Side.other]

/-- 结算前对象的表示形式变了（地帝 格兰玛格以盖放的怪兽为对象，它被反转召唤了；雪人食人怪以表侧表示的怪兽为对象，
它被月之书变成了里侧表示；黑核以表侧表示的怪兽为对象，它被月之书变成了里侧表示），就不破坏（不除外） -/
theorem State.resolve_destroyCard_flipped (s : State) (who : Side) (f : FieldFilter) (b : Bool) (id : Nat) (side : Side)
    {m : Monster} (hm : m ∈ (s.player side).monsters) (hf : (if m.faceUp then f.faceUp else f.faceDown) = false) :
    m ∈ ((s.resolve who (.destroyCard f b) (some (.monster id))).player side).monsters := by
  rw [State.resolve_destroyCard_monsters]
  simp [hm, hf]

/-- **以场上的怪兽为对象破坏的结算**（雷击、盾碎、融合体驱除装置）：编号是 `id`、结算时还满足 `MonsterFilter.stillOk` 的
怪兽被破坏（`b` 为真时除外：东方龙），其他的怪兽都留着 -/
theorem State.resolve_destroyMonster_monsters (s : State) (who : Side) (f : MonsterFilter) (b : Bool) (id : Nat)
    (side : Side) : ((s.resolve who (.destroyMonster f b) (some (.monster id))).player side).monsters =
      (s.player side).monsters.filter fun m => !(m.id == id && f.stillOk m) := by
  cases b <;> cases side <;>
    simp [State.resolve, State.removeMonsters, State.release, State.dropMonsters, State.detach, Player.put, Player.bury,
      State.dropSpellTraps, State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other]

/-- 结算前对象不再满足条件（盾碎以守备表示的怪兽为对象，它被变成了攻击表示；融合体驱除装置以融合怪兽为对象，
它被变成了里侧表示；东方龙以同调怪兽为对象，它被月之书变成了里侧表示），就不破坏（不除外） -/
theorem State.resolve_destroyMonster_kept (s : State) (who : Side) (f : MonsterFilter) (b : Bool) (id : Nat)
    (side : Side) {m : Monster} (hm : m ∈ (s.player side).monsters) (hf : f.stillOk m = false) :
    m ∈ ((s.resolve who (.destroyMonster f b) (some (.monster id))).player side).monsters := by
  rw [State.resolve_destroyMonster_monsters]
  simp [hm, hf]

/-- 「魔法·陷阱卡」（龙卷、入魔鲸人）不能以怪兽为对象，「怪兽」（雪人食人怪）不能以魔法陷阱卡为对象 -/
theorem State.refFor_destroyCard_kind (s : State) (who side : Side) (f : FieldFilter) (b : Bool) (i : Nat) :
    (f.monsters = false → s.refFor who (.destroyCard f b) (some (.monster side i)) = none) ∧
    (f.spellTraps = false → s.refFor who (.destroyCard f b) (some (.spellTrap side i)) = none) := by
  constructor
  · intro hf
    cases h : (s.player side).monsters[i]? <;> simp [State.refFor, h, hf]
  · intro hf
    cases h : (s.player side).spellTraps[i]? <;> simp [State.refFor, h, hf]

/-- 也不能被效果从卡组、手卡特殊召唤（杀人番茄、三叉戟战士、黑龙之雏……） -/
theorem State.pickMonster_noSpecial (s : State) (who : Side) (fromDeck : Bool) (f : CardFilter)
    (pos : Option Position) (i : Nat) (d : Bool) {c : Card}
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand)[i]? = some c)
    (hs : c.canSpecial = false) : s.pickMonster who fromDeck f pos i d = none := by
  unfold State.pickMonster
  simp only at hc ⊢
  rw [hc]
  simp [Card.canCall, hs]

/-! ## 检索和特殊召唤的魔法卡 -/

/-- **怪兽的条件只选得到怪兽**：卡的种类是怪兽卡的话（增援、化石调查、古之规则……），满足条件的一定是怪兽卡，
而且卡上原本的数值满足怪兽的条件 -/
theorem CardFilter.matches_monster {f : CardFilter} {c : Card} (hf : f.sort = .monster) (h : f.matches c = true) :
    ∃ spec, c.kind = .monster spec ∧ f.monsterOk spec = true := by
  unfold CardFilter.matches at h
  rw [hf] at h
  cases hk : c.kind with
  | monster spec =>
    rw [hk] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨spec, rfl, h.2⟩
  | spell _ _ _ _ => simp [hk] at h
  | trap _ _ _ _ _ => simp [hk] at h

/-- **只限通常怪兽**（召唤师的技艺、古之规则）：满足条件的一定是通常怪兽（没有效果的怪兽） -/
theorem CardFilter.matches_normal {f : CardFilter} {c : Card} (hf : f.sort = .monster) (hn : f.normal = true)
    (h : f.matches c = true) : ∃ spec, c.kind = .monster spec ∧ spec.normal = true := by
  obtain ⟨spec, hk, ho⟩ := CardFilter.matches_monster hf h
  refine ⟨spec, hk, ?_⟩
  unfold CardFilter.monsterOk at ho
  simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ho
  exact ho.1.2

/-- **检索魔法卡**（星球改造、名工 虎铁）：卡的种类是“某种魔法卡”的话，满足条件的一定是这种魔法卡 -/
theorem CardFilter.matches_spell {f : CardFilter} {c : Card} {t : SpellType} (hf : f.sort = .spell (some t))
    (h : f.matches c = true) : ∃ e cost auras, c.kind = .spell t e cost auras := by
  unfold CardFilter.matches at h
  rw [hf] at h
  cases hk : c.kind with
  | monster spec => simp [hk] at h
  | spell t' e cost auras =>
    rw [hk] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e, cost, auras, by rw [h.2]⟩
  | trap _ _ _ _ _ => simp [hk] at h

/-- 卡的种类是陷阱卡的话，满足条件的一定是陷阱卡 -/
theorem CardFilter.matches_trap {f : CardFilter} {c : Card} {o : Option TrapType} (hf : f.sort = .trap o)
    (h : f.matches c = true) : ∃ t tr e cost auras, c.kind = .trap t tr e cost auras := by
  unfold CardFilter.matches at h
  rw [hf] at h
  cases hk : c.kind with
  | trap t tr e cost auras => exact ⟨t, tr, e, cost, auras, rfl⟩
  | monster spec => cases o <;> simp [hk] at h
  | spell _ _ _ _ => cases o <;> simp [hk] at h

/-- **按陷阱卡的种类选卡**：卡的种类是“某种陷阱卡”（通常陷阱、永续陷阱、反击陷阱）的话，满足条件的一定是这种陷阱卡 -/
theorem CardFilter.matches_trap_type {f : CardFilter} {c : Card} {t : TrapType} (hf : f.sort = .trap (some t))
    (h : f.matches c = true) : ∃ tr e cost auras, c.kind = .trap t tr e cost auras := by
  unfold CardFilter.matches at h
  rw [hf] at h
  cases hk : c.kind with
  | monster spec => simp [hk] at h
  | spell _ _ _ _ => simp [hk] at h
  | trap t' tr e cost auras =>
    rw [hk] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨tr, e, cost, auras, by rw [h.2]⟩

/-- **「除了……以外」**（子狸 当当、武器召唤师、兄弟雷兽）：写在「除了……以外」里的卡名的卡，不管别的条件怎样都不满足 -/
theorem CardFilter.matches_except {f : CardFilter} {c : Card} (he : c.name ∈ f.except) : f.matches c = false := by
  unfold CardFilter.matches
  simp [he]

/-- **魔法陷阱卡的条件选不到怪兽**（虹之桥梁：「宝玉」魔法陷阱卡）：卡的种类是魔法卡、陷阱卡、魔法陷阱卡的话，
满足条件的一定不是怪兽卡 -/
theorem CardFilter.matches_not_monster {f : CardFilter} {c : Card} (hf : f.sort ≠ .monster) (ha : f.sort ≠ .any)
    (h : f.matches c = true) : ∀ spec, c.kind ≠ .monster spec := by
  intro spec hk
  unfold CardFilter.matches at h
  rw [hk] at h
  cases hs : f.sort with
  | monster => exact hf hs
  | any => exact ha hs
  | _ => simp [hs] at h

/-- **按系列选卡**（E-紧急呼唤、宝石犰狳、卡通目录、虹之桥梁）：条件里有系列的话，不管选的是哪种卡，
满足条件的一定属于这个系列 -/
theorem CardFilter.matches_series {f : CardFilter} {c : Card} {x : String} (hx : f.series = some x)
    (ho : f.orSeries = none) (h : f.matches c = true) : x ∈ c.series := by
  unfold CardFilter.matches at h
  rw [hx] at h
  simp only [Bool.and_eq_true] at h
  simpa [ho] using h.1.2

/-- **两个系列都可以**（多样进化：「进化虫」或「进化龙」）：满足条件的卡一定属于其中一个 -/
theorem CardFilter.matches_orSeries {f : CardFilter} {c : Card} {x y : String} (hx : f.series = some x)
    (hy : f.orSeries = some y) (h : f.matches c = true) : x ∈ c.series ∨ y ∈ c.series := by
  unfold CardFilter.matches at h
  rw [hx] at h
  simp only [Bool.and_eq_true] at h
  simpa [hy] using h.1.2

/-- 不属于这个系列的卡不满足条件（「元素英雄」怪兽的条件选不了卡名里没有「元素英雄」的怪兽，
「卡通」卡的条件选不了不是「卡通」的魔法卡） -/
theorem CardFilter.matches_not_series {f : CardFilter} {c : Card} {x : String}
    (hx : f.series = some x) (ho : f.orSeries = none) (hs : x ∉ c.series) : f.matches c = false := by
  cases h : f.matches c with
  | false => rfl
  | true => exact absurd (CardFilter.matches_series hx ho h) hs

/-- **按系列选卡，包括魔法陷阱卡**（卡通目录：「卡通」卡）：卡的种类是“哪种卡都可以”、条件里没有卡名的话，
属于这个系列的魔法卡、陷阱卡（不在「除了……以外」里的）都满足条件 -/
theorem CardFilter.matches_any_spellTrap {f : CardFilter} {c : Card} {x : String} (hf : f.sort = .any)
    (hn : f.name = none) (he : c.name ∉ f.except) (hx : f.series = some x) (hk : ∀ spec, c.kind ≠ .monster spec)
    (hs : x ∈ c.series) : f.matches c = true := by
  unfold CardFilter.matches
  rw [hf, hn, hx]
  cases h : c.kind with
  | monster spec => exact absurd h (hk spec)
  | spell _ _ _ _ => simp [hs, he]
  | trap _ _ _ _ _ => simp [hs, he]

/-- 魔法卡（不是怪兽）当然不能被效果特殊召唤 -/
theorem State.pickMonster_spell (s : State) (who : Side) (fromDeck : Bool) (f : CardFilter)
    (pos : Option Position) (i : Nat) (d : Bool) {c : Card}
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand)[i]? = some c)
    (hk : ∀ spec, c.kind ≠ .monster spec) : s.pickMonster who fromDeck f pos i d = none := by
  apply State.pickMonster_noSpecial s who fromDeck f pos i d hc
  unfold Card.canSpecial
  cases h : c.kind with
  | monster spec => exact absurd h (hk spec)
  | _ => rfl

/-! ## 从手卡或卡组特殊召唤 -/

/-- **「从手卡」只选得到手卡，「从卡组」只选得到卡组**：从手卡特殊召唤的效果（古之规则、光子引导）
不能选卡组的卡，从卡组特殊召唤的效果（巨大老鼠、三叉戟战士）不能选手卡 -/
theorem State.choiceRef_wrong_zone (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d : Bool) :
    s.choiceRef who (.summonCard .hand f pos) (some (.deck i d)) = none ∧
      s.choiceRef who (.summonCard .deck f pos) (some (.hand i d)) = none := by
  simp [State.choiceRef, SummonFrom.hand, SummonFrom.deck]

/-- **「从手卡或卡组」**（网络小龙、三轮车人、紧急瞬间移动）：能选的正好是「从手卡」能选的和「从卡组」能选的合起来。
选手卡的一张和从手卡特殊召唤一样，选卡组的一张和从卡组特殊召唤一样 -/
theorem State.choiceRef_handOrDeck (s : State) (who : Side) (f : CardFilter) (pos : Option Position)
    (t : Option Target) :
    s.choiceRef who (.summonCard .handOrDeck f pos) t =
      (s.choiceRef who (.summonCard .hand f pos) t).or (s.choiceRef who (.summonCard .deck f pos) t) := by
  rcases t with _ | t <;> (try cases t) <;>
    simp [State.choiceRef, SummonFrom.hand, SummonFrom.deck, SummonFrom.handOrDeck]

/-- 所以手卡、卡组哪一边有可以选的卡，「从手卡或卡组」就有可以选的卡（结算时必须选：`State.choose_none`） -/
theorem State.canChoose_handOrDeck (s : State) (who : Side) (f : CardFilter) (pos : Option Position) :
    s.canChoose who (.summonCard .handOrDeck f pos) =
      (s.canChoose who (.summonCard .hand f pos) || s.canChoose who (.summonCard .deck f pos)) := by
  unfold State.canChoose
  simp only [State.choiceRef_handOrDeck, Option.isSome_or, State.choiceTargets, State.effectTargets,
    List.append_nil]
  induction s.baseTargets who with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.any_cons, ih]
    cases (s.choiceRef who (.summonCard .hand f pos) (some t)).isSome <;>
      cases (s.choiceRef who (.summonCard .deck f pos) (some t)).isSome <;> simp

/-- 结算：选了手卡的话那张卡离开手卡，卡组不变；选了卡组的话离开卡组，手卡不变。怪兽放在自己怪兽区的最后
（`SummonFrom.negate` 的话效果无效） -/
theorem State.resolve_summonCard (s : State) (who : Side) (src : SummonFrom) (f : CardFilter)
    (pos : Option Position) (fromDeck : Bool) (c : Card) (d : Bool) {spec : MonsterSpec}
    (hk : c.kind = .monster spec)
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand).contains c = true)
    (hroom : mainCount (s.player who).monsters < maxMonsters) :
    let p := (s.resolve who (.summonCard src f pos) (some (.card fromDeck c d))).player who
    p.deck = (if fromDeck then (s.player who).deck.erase c else (s.player who).deck) ∧
      p.hand = (if fromDeck then (s.player who).hand else (s.player who).hand.erase c) ∧
      p.monsters = (s.player who).monsters ++
        [Monster.negateIf src.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, pos := if d then .defense else .attack,
            summoned := true, limit := src.limit, improper := src.ritual && !c.proper,
            immunes := (src.immune.map (who, ·)).toList }] := by
  simp only [State.resolve, hk, hc, hroom, decide_true, Bool.and_self, ↓reduceIte]
  cases fromDeck <;> cases who <;> simp [State.modifyPlayer, State.player, State.addPending]

/-! ## 从卡组或墓地、从手卡或墓地特殊召唤 -/

/-- **选墓地的卡**：特殊召唤的效果写着「墓地」（迅捷河狸「从卡组或墓地」、黑魔术的帷幕「从手卡或墓地」）才能选
自己墓地的卡，选的是墓地里第 `i` 张满足条件的、能特殊召唤的怪兽 -/
theorem State.choiceRef_gy (s : State) (who : Side) (src : SummonFrom) (f : CardFilter) (pos : Option Position)
    (i : Nat) (d : Bool) :
    s.choiceRef who (.summonCard src f pos) (some (.gy i d)) =
      if src.fromGrave then s.pickGrave who f pos i d else none := rfl

/-- 没写「墓地」的（「从手卡」「从卡组」「从手卡或卡组」）选不到墓地的卡；「从卡组或墓地」选不到手卡，
「从手卡或墓地」选不到卡组 -/
theorem State.choiceRef_grave_zone (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d : Bool) :
    s.choiceRef who (.summonCard .hand f pos) (some (.gy i d)) = none ∧
      s.choiceRef who (.summonCard .deck f pos) (some (.gy i d)) = none ∧
      s.choiceRef who (.summonCard .handOrDeck f pos) (some (.gy i d)) = none ∧
      s.choiceRef who (.summonCard .deckOrGrave f pos) (some (.hand i d)) = none ∧
      s.choiceRef who (.summonCard .handOrGrave f pos) (some (.deck i d)) = none := by
  simp [State.choiceRef, SummonFrom.hand, SummonFrom.deck, SummonFrom.handOrDeck, SummonFrom.deckOrGrave,
    SummonFrom.handOrGrave]

/-- 选到的墓地的卡满足条件、能特殊召唤、不是连接怪兽（连接怪兽要选放在哪一格，这里不能选；死者苏生可以），
表示形式是效果允许的，自己的主要怪兽区还有空位 -/
theorem State.pickGrave_spec {s : State} {who : Side} {f : CardFilter} {pos : Option Position} {i : Nat}
    {d : Bool} {r : Ref} (h : s.pickGrave who f pos i d = some r) :
    ∃ c, (s.player who).grave[i]? = some c ∧ r = .gy i c d ∧ f.matches c.lying = true ∧ c.canSpecial = true ∧
      c.isLink = false ∧ Position.allows pos d = true ∧ mainCount (s.player who).monsters < maxMonsters := by
  unfold State.pickGrave at h
  cases hc : (s.player who).grave[i]? with
  | none => simp only [hc] at h; cases h
  | some c =>
    simp only [hc] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := hok
      exact ⟨c, rfl, (Option.some.inj h).symm, h1, h2, h3, h4, h5⟩
    · cases h

/-- 所以墓地里的连接怪兽选不到 -/
theorem State.pickGrave_link (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d : Bool) {c : Card} (hc : (s.player who).grave[i]? = some c) (hl : c.isLink = true) :
    s.pickGrave who f pos i d = none := by
  cases h : s.pickGrave who f pos i d with
  | none => rfl
  | some r =>
    obtain ⟨c', hc', -, -, -, hl', -⟩ := State.pickGrave_spec h
    rw [hc] at hc'
    cases hc'
    rw [hl] at hl'
    cases hl'

/-- **从墓地特殊召唤的结算**：选了墓地第 `i` 张的话，那张卡离开墓地，卡组、手卡不变，
怪兽放在自己怪兽区的最后（`SummonFrom.negate` 的话效果无效） -/
theorem State.resolve_summonGrave (s : State) (who : Side) (src : SummonFrom) (f : CardFilter)
    (pos : Option Position) (i : Nat) (c : Card) (d : Bool) {spec : MonsterSpec}
    (hk : c.kind = .monster spec) (hsrc : src.fromGrave = true) (hc : (s.player who).grave[i]? = some c)
    (hroom : mainCount (s.player who).monsters < maxMonsters) :
    let p := (s.resolve who (.summonCard src f pos) (some (.gy i c d))).player who
    p.grave = (s.player who).grave.eraseIdx i ∧ p.deck = (s.player who).deck ∧ p.hand = (s.player who).hand ∧
      p.monsters = (s.player who).monsters ++
        [Monster.negateIf src.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, pos := if d then .defense else .attack,
            summoned := true, limit := src.limit, improper := src.ritual && !c.proper,
            immunes := (src.immune.map (who, ·)).toList }] := by
  simp only [State.resolve, hk, hc, hsrc, hroom, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player, State.noteGrave, State.addPending]

/-- **起动效果用掉的次数**（`IgnAbility.units`）：效果会让局面变大的（从墓地特殊召唤、回到手卡……），或者次数没有
限制、只支付基本分的（`IgnAbility.bounded`），发动时用掉回合玩家的 `Player.effectsLeft`，不够用的不能发动 -/
theorem State.ignite_spends {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (h : s.ignite i ts t = some x) :
    ∃ m g, s.me.monsters[i]? = some m ∧ m.spec.ignition = some g ∧ x.me.effectsLeft + g.units = s.me.effectsLeft := by
  obtain ⟨m, g, hm, hg, -, hu, -, -, -, -, -, -, hx, -⟩ := State.ignite_cond h
  refine ⟨m, g, hm, hg, ?_⟩
  rw [hx, State.payIgn_effectsLeft]
  omega

/-- **诱发即时效果用掉的次数**（`QuickAbility.units`）：和起动效果一样，用的是发动的一方的 -/
theorem State.quickEffect_spends {s x : State} {i : Nat} {t : Option Target} {ds : List Nat}
    (h : s.quickEffect i t ds = some x) :
    ∃ m q, (s.player s.priority).monsters[i]? = some m ∧ m.spec.quick = some q ∧
      (x.player s.priority).effectsLeft + q.units = (s.player s.priority).effectsLeft := by
  obtain ⟨m, q, hm, hq, -, hu, -, -, -, -, -, h1, h2, -⟩ := State.quickEffect_cond h
  refine ⟨m, q, hm, hq, ?_⟩
  have key : ∀ (a b : State) (w : Side), a.me = b.me → a.opp = b.opp → a.player w = b.player w := fun a b w h1 h2 => by
    cases w <;> assumption
  rw [key _ _ _ h1 h2, State.payQuick_effectsLeft]
  omega

/-! ## 从卡组或墓地检索 -/

/-- **没写「墓地」的检索选不到墓地的卡** -/
theorem State.choiceRef_search_no_gy (s : State) (who : Side) (f : CardFilter) (lock : Bool) (i : Nat) (d : Bool) :
    s.choiceRef who (.search f lock false) (some (.gy i d)) = none := by
  cases d <;> rfl

/-- **「从卡组或墓地加入手卡」**（龙破坏之证）：卡组的卡和只能从卡组检索的效果一样选 -/
theorem State.choiceRef_search_deck (s : State) (who : Side) (f : CardFilter) (lock g : Bool) (i : Nat) (d : Bool) :
    s.choiceRef who (.search f lock g) (some (.deck i d)) =
      s.choiceRef who (.search f lock false) (some (.deck i d)) := by
  cases d <;> rfl

/-- **从墓地只能选满足条件的卡**：「从卡组或墓地加入手卡」的效果选到的墓地的卡是自己墓地第 `i` 张、满足条件的卡 -/
theorem State.choiceRef_search_gy {s : State} {who : Side} {f : CardFilter} {lock g : Bool} {i : Nat} {d : Bool}
    {r : Ref} (h : s.choiceRef who (.search f lock g) (some (.gy i d)) = some r) :
    g = true ∧ d = false ∧ ∃ c, (s.player who).grave[i]? = some c ∧ r = .gy i c false ∧
      f.matches c.lying = true := by
  cases d with
  | true => cases h
  | false =>
    cases g with
    | false => cases h
    | true =>
      simp only [State.choiceRef, ↓reduceIte] at h
      cases hc : (s.player who).grave[i]? with
      | none => simp only [hc] at h; cases h
      | some c =>
        simp only [hc] at h
        split at h
        · rename_i hok
          exact ⟨rfl, rfl, c, rfl, (Option.some.inj h).symm, hok⟩
        · cases h

/-- **满足条件的卡都能选**，魔法陷阱卡也一样（占术姬 弓箭风精：墓地的仪式魔法卡） -/
theorem State.choiceRef_search_gy_ok (s : State) (who : Side) (f : CardFilter) (lock : Bool) (i : Nat) {c : Card}
    (hc : (s.player who).grave[i]? = some c) (hf : f.matches c.lying = true) :
    s.choiceRef who (.search f lock true) (some (.gy i false)) = some (.gy i c false) := by
  simp [State.choiceRef, hc, hf]

/-- **从墓地加入手卡的结算**：选了墓地第 `i` 张的话，那张卡离开墓地加入手卡（放在最后；不再算正规召唤过，`Card.reset`），
卡组不变 -/
theorem State.resolve_searchGrave (s : State) (who : Side) (f : CardFilter) (lock : Bool) (i : Nat) (c : Card)
    (d : Bool) (hc : (s.player who).grave[i]? = some c) (hm : (c.isMonster || f.sort != .monster) = true) :
    let p := (s.resolve who (.search f lock true) (some (.gy i c d))).player who
    p.grave = (s.player who).grave.eraseIdx i ∧ p.hand = (s.player who).hand ++ [c.reset] ∧
      p.deck = (s.player who).deck := by
  simp only [State.resolve, hc, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player, State.noteGrave]

/-! ## 以墓地的卡为对象加入手卡（魔法石采掘、魔法再生） -/

/-- **只能以自己墓地满足条件的卡为对象**：`recover f` 的对象是自己墓地里满足 `f` 的一张卡 -/
theorem State.refFor_recover {s : State} {who side : Side} {f : CardFilter} {i : Nat} {z : Zone}
    {r : Option Ref} (h : s.refFor who (.recover f) (some (.grave side i z)) = some r) :
    side = who ∧ ∃ c, (s.player side).grave[i]? = some c ∧ f.matches c.lying = true ∧ r = some (.grave side i c z) := by
  simp only [State.refFor] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      exact ⟨hok.1.1, c, hc, hok.1.2, h.symm⟩
    · contradiction
  · contradiction

/-- **对方墓地的卡不能选** -/
theorem State.refFor_recover_opp (s : State) (who : Side) (f : CardFilter) (i : Nat) (z : Zone) :
    s.refFor who (.recover f) (some (.grave who.other i z)) = none := by
  cases h : s.refFor who (.recover f) (some (.grave who.other i z)) with
  | none => rfl
  | some r =>
    have := (State.refFor_recover h).1
    cases who <;> simp [Side.other] at this

/-- **结算**：对象还在墓地里的话，那张卡离开墓地加入手卡（放在最后；不再算正规召唤过，`Card.reset`），卡组不变。发动时它是第 `i` 张，
连锁上先结算的环让墓地的卡离开了的话，现在是第 `j` 张（`graveIdx`） -/
theorem State.resolve_recover (s : State) (who : Side) (f : CardFilter) (i j : Nat) (c : Card) (z : Zone)
    (hj : graveIdx who s.graveOut i = some j) (hc : (s.player who).grave[j]? = some c) (hm : f.matches c.lying = true) :
    let p := (s.resolve who (.recover f) (some (.grave who i c z))).player who
    p.grave = (s.player who).grave.eraseIdx j ∧ p.hand = (s.player who).hand ++ [c.reset] ∧
      p.deck = (s.player who).deck := by
  simp only [State.resolve, hj, hc, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player, State.noteGrave]

/-- **对象不在了**：结算时对象已经离开了墓地（`graveIdx` 是 `none`），或者换算之后的位置上已经不是那张卡，
什么都不做 -/
theorem State.resolve_recover_gone (s : State) (who side : Side) (f : CardFilter) (i : Nat) (c : Card) (z : Zone)
    (hc : ∀ j, graveIdx side s.graveOut i = some j → (s.player who).grave[j]? ≠ some c) :
    s.resolve who (.recover f) (some (.grave side i c z)) = s := by
  simp only [State.resolve]
  split
  · rename_i j hj
    split
    · rename_i c' hc'
      have hne : (c' == c) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hc j hj hc'
      simp [hne]
    · rfl
  · rfl

/-! ## 连锁上以墓地的卡为对象的环 -/

/-- 还没有卡离开墓地的话，对象的位置不变 -/
theorem graveIdx_nil (side : Side) (i : Nat) : graveIdx side [] i = some i := rfl

/-- **对象自己离开了墓地**（连锁上先结算的环以同一张卡为对象）：后结算的环失去对象 -/
theorem graveIdx_self (side : Side) (i : Nat) (log : List (Side × List Nat)) :
    graveIdx side ((side, [i]) :: log) i = none := by
  simp [graveIdx, shiftIdx]

/-- 前 `i` 个位置里有几个是 `j`：`j < i` 的话 1 个，否则 0 个 -/
theorem range_filter_single (i j : Nat) :
    (List.filter (fun x => [j].contains x) (List.range i)).length = if j < i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n = j
    · subst h; simp
    · have hf : List.filter (fun x => [j].contains x) [n] = [] := by simp [h]
      rw [hf, List.length_nil, Nat.add_zero]
      split <;> split <;> omega

/-- **前面的卡离开了墓地**：对象往前挪一格 -/
theorem graveIdx_before (side : Side) {i j : Nat} (h : j < i) (log : List (Side × List Nat)) :
    graveIdx side ((side, [j]) :: log) i = graveIdx side log (i - 1) := by
  have hne : j ≠ i := by omega
  simp [graveIdx, shiftIdx, hne.symm, range_filter_single, h]

/-- **后面的卡、另一方的墓地的卡离开墓地**：对象的位置不变 -/
theorem graveIdx_after (side : Side) {i j : Nat} (h : i < j) (log : List (Side × List Nat)) :
    graveIdx side ((side, [j]) :: log) i = graveIdx side log i := by
  have hne : j ≠ i := by omega
  have : ¬ j < i := by omega
  simp [graveIdx, shiftIdx, hne.symm, range_filter_single, this]

theorem graveIdx_other (side : Side) (gs : List Nat) (i : Nat) (log : List (Side × List Nat)) :
    graveIdx side ((side.other, gs) :: log) i = graveIdx side log i := by
  cases side <;> simp [graveIdx, Side.other]

/-- **先支付代价、再选对象**（魔法石采掘：「丢弃 2 张手卡，然后以自己墓地 1 张魔法卡为对象」）：
选对象时作为代价丢弃的卡已经在墓地里了（接在原来的墓地后面），所以可以选它们 -/
theorem State.targetState_recover {s : State} {fromHand : Bool} {i : Nat} {c : Card} {d : List Nat}
    {f g : CardFilter} {n : Nat} (he : c.kind.effect? = some (.recover f)) (hc : c.kind.cost = .discard n g) :
    ((s.targetState fromHand i c d).player s.priority).grave =
      (s.player s.priority).grave ++ pickIdxs d ((s.player s.priority).leave fromHand i c).hand := by
  have hm : c.isMonster = false := by
    unfold Card.isMonster
    cases hk : c.kind <;> simp_all [CardKind.cost]
  have hl : ∀ p : Player, (p.leave fromHand i c).grave = p.grave := by
    intro p
    unfold Player.leave
    cases fromHand <;> simp [hm]
  simp only [State.targetState, hc, Cost.tributes, Bool.false_eq_true, he, Option.map_some, Effect.costFirst,
    Option.getD_some, ↓reduceIte]
  cases s.priority <;> simp [State.modifyPlayer, State.player, Player.payFor, Player.lockName, Cost.pay, hc, hl]

/-- 不过**支付代价之前墓地里就要有可以选的卡**（官方的补充说明）：自己墓地里没有满足条件的卡的话不能发动，
即使作为代价丢弃的卡满足条件 -/
theorem State.recover_needs_target {s : State} {fromHand : Bool} {i : Nat} {t t' : Option Target} {d : List Nat}
    {c : Card} {srcId : Option Nat} {f : CardFilter} (he : c.pick t = some (.recover f, t'))
    (hg : (s.player s.priority).grave.any (f.matches ·.lying) = false) :
    s.activateCard fromHand i t d c srcId = none := by
  unfold State.activateCard
  simp only [he]
  split
  · split
    · rfl
    · simp [State.costFirstOk, hg]
  · rfl

/-- 六武众之理这样把场上的怪兽送去墓地作为代价、再以墓地的怪兽为对象的卡也一样：双方的墓地里都没有满足条件的怪兽的话
不能发动，即使送去墓地的那只满足条件 -/
theorem State.reborn_needs_target {s : State} {fromHand : Bool} {i : Nat} {t t' : Option Target} {d : List Nat}
    {c : Card} {srcId : Option Nat} {own dfn neg : Bool} {f : CardFilter} {lim : AtkLimit}
    (he : c.pick t = some (.reborn own f dfn neg .grave lim, t'))
    (hg : ∀ side, (s.player side).grave.any (f.matches ·.lying) = false) :
    s.activateCard fromHand i t d c srcId = none := by
  have h : ∀ side (g : Card → Bool), (s.player side).grave.any (fun c => f.matches c.lying && g c) = false := by
    intro side g
    have := hg side
    simp only [List.any_eq_false] at this ⊢
    intro x hx
    simp [this x hx]
  have hc : s.costFirstOk s.priority (.reborn own f dfn neg .grave lim) = false := by
    simp only [State.costFirstOk, Bool.and_assoc, h, Bool.and_false, Bool.or_false]
  unfold State.activateCard
  simp only [he]
  split
  · split
    · rfl
    · simp [hc]
  · rfl

/-- **从墓地把魔法陷阱卡加入手卡的卡要有丢弃手卡的代价**：能发动的魔法陷阱卡的效果结算时
预算增加得比 82 多（`Effect.growth`）的话，代价一定是丢弃手卡（否则两张这样的卡可以互相加入手卡） -/
theorem Card.effect?_recover_cost {c : Card} {e : Effect} (h : c.kind.effect? = some e) (hg : 82 < e.growth) :
    0 < c.kind.cost.cards := by
  have := Card.effect?_growth h
  have hm : c.isMonster = false := by
    cases hc : c.isMonster
    · rfl
    · have := Effect.growth_of_safe (Card.effect?_safe h hc)
      omega
  simp only [hm, Bool.not_false, Bool.toNat_true] at this
  omega

/-- 「从以下效果选择 1 个发动」的卡也一样：发动时选的效果（`Card.pick`）结算时预算增加得比 82 多的话，
代价一定是丢弃手卡 -/
theorem Card.pick_recover_cost {c : Card} {t t' : Option Target} {e : Effect} (h : c.pick t = some (e, t'))
    (hg : 82 < e.growth) : 0 < c.kind.cost.cards := by
  have := Card.pick_growth h
  rcases Card.pick_cases h with ⟨he, _⟩ | ⟨k, hk, _⟩
  · exact Card.effect?_recover_cost he hg
  · have hm : c.isMonster = false := by
      unfold Card.altEffect at hk
      unfold Card.isMonster
      split at hk <;> simp_all
    simp only [hm, Bool.not_false, Bool.toNat_true] at this
    omega

/-- 从墓地加入手卡的效果：条件可以选魔法陷阱卡的话，`Effect.growth` 是 86 -/
theorem Effect.growth_recover {f : CardFilter} (h : f.sort ≠ .monster) : (Effect.recover f).growth = 86 := by
  simp [Effect.growth, h]

/-! ## 除外（黑核、D.D.乌鸦、卡片除外士） -/

/-- **除外不诱发「送去墓地时」的效果**：以场上的怪兽为对象除外（黑核）的效果结算之后，诱发了的效果还是原来那些
（三眼怪、黑森林的魔女被除外的话不能检索，游击风筝被除外的话不给与伤害） -/
theorem State.resolve_destroyCard_banish_pending (s : State) (who : Side) (f : FieldFilter) (n id : Nat) (p : Pend)
    (hp : p.spellFx = false) :
    p ∈ (s.resolve who (.destroyCard f true n) (some (.monster id))).pending ↔ p ∈ s.pending := by
  simp only [State.resolve, State.burnIf_none]
  split <;>
  simp only [State.removeMonsters, State.release, State.dropMonsters, State.toGrave, State.addPending,
    State.detach, State.dropSpellTraps, State.modifyPlayer_pending, mem_segoc, List.mem_append, ↓reduceIte,
    List.not_mem_nil, or_false, Bool.false_eq_true, List.mem_flatMap, Card.not_mem_leaveFires hp, and_false,
    exists_false]

/-- **只能以对方墓地满足条件的卡为对象**：`banishGrave f` 的对象是对方墓地里满足 `f` 的一张卡 -/
theorem State.refFor_banishGrave {s : State} {who side : Side} {f : CardFilter} {i : Nat} {z : Zone}
    {r : Option Ref} (h : s.refFor who (.banishGrave f) (some (.grave side i z)) = some r) :
    side = who.other ∧ ∃ c, (s.player side).grave[i]? = some c ∧ f.matches c.lying = true ∧
      r = some (.grave side i c z) := by
  simp only [State.refFor] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      exact ⟨hok.1.1, c, hc, hok.1.2, h.symm⟩
    · contradiction
  · contradiction

/-- **自己墓地的卡不能选** -/
theorem State.refFor_banishGrave_own (s : State) (who : Side) (f : CardFilter) (i : Nat) (z : Zone) :
    s.refFor who (.banishGrave f) (some (.grave who i z)) = none := by
  cases h : s.refFor who (.banishGrave f) (some (.grave who i z)) with
  | none => rfl
  | some r =>
    have := (State.refFor_banishGrave h).1
    cases who <;> simp [Side.other] at this

/-- **没有对象就不能发动**：对方墓地里没有满足条件的卡的话，选什么都不行（D.D.乌鸦、卡片除外士） -/
theorem State.refFor_banishGrave_none (s : State) (who : Side) (f : CardFilter)
    (h : ∀ c ∈ (s.player who.other).grave, f.matches c.lying = false) (t : Option Target) :
    s.refFor who (.banishGrave f) t = none := by
  cases t with
  | none => simp [State.refFor]
  | some t =>
    cases t with
    | grave side idx z =>
      cases hr : s.refFor who (.banishGrave f) (some (.grave side idx z)) with
      | none => rfl
      | some r =>
        obtain ⟨hs, c, hc, hm, -⟩ := State.refFor_banishGrave hr
        subst hs
        have := h c (List.mem_of_getElem? hc)
        simp [hm] at this
    | _ => simp [State.refFor]

/-- **结算**：对象还在对方墓地里的话，那张卡离开墓地、除外（放在最后），发动的一方什么都不变。
发动时它是第 `i` 张，连锁上先结算的环让墓地的卡离开了的话，现在是第 `j` 张（`graveIdx`） -/
theorem State.resolve_banishGrave (s : State) (who : Side) (f : CardFilter) (i j : Nat) (c : Card) (z : Zone)
    (hj : graveIdx who.other s.graveOut i = some j) (hc : (s.player who.other).grave[j]? = some c) :
    let t := s.resolve who (.banishGrave f) (some (.grave who.other i c z))
    (t.player who.other).grave = (s.player who.other).grave.eraseIdx j ∧
      (t.player who.other).banished = (s.player who.other).banished ++ [c] ∧ t.player who = s.player who := by
  simp only [State.resolve, hj, hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player, State.noteGrave, Side.other]

/-- **对象不在了**：结算时对象已经离开了墓地，或者换算之后的位置上已经不是那张卡，什么都不做 -/
theorem State.resolve_banishGrave_gone (s : State) (who side : Side) (f : CardFilter) (i : Nat) (c : Card) (z : Zone)
    (hc : ∀ j, graveIdx side s.graveOut i = some j → (s.player side).grave[j]? ≠ some c) :
    s.resolve who (.banishGrave f) (some (.grave side i c z)) = s := by
  simp only [State.resolve]
  split
  · rename_i j hj
    split
    · rename_i c' hc'
      have hne : (c' == c) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hc j hj hc'
      simp [hne]
    · rfl
  · rfl

/-- **对着死者苏生连锁 D.D.乌鸦**：对方以自己墓地的怪兽为对象发动特殊召唤的效果（死者苏生、活死人的呼声），
连锁发动 D.D.乌鸦以同一张卡为对象。D.D.乌鸦先结算，那张卡除外；之后特殊召唤的效果结算时对象已经不在墓地里了，
什么都不做（连锁开始时还没有卡离开墓地：`graveOut = []`） -/
theorem State.reborn_after_banishGrave (s : State) (who : Side) (g : CardFilter) (own : Bool) (f : CardFilter)
    (i : Nat) (c : Card) (z z' : Zone) (h0 : s.graveOut = []) (hc : (s.player who.other).grave[i]? = some c) :
    let t := s.resolve who (.banishGrave g) (some (.grave who.other i c z))
    t.resolve who.other (.reborn own f) (some (.grave who.other i c z')) = t := by
  have hj : graveIdx who.other s.graveOut i = some i := by rw [h0]; rfl
  simp only [State.resolve, State.noteGrave, h0]
  have : graveIdx who.other [(who.other, [i])] i = none := graveIdx_self _ _ _
  cases who <;> simp_all [State.modifyPlayer, Side.other]

/-- **活死人的呼声特殊召唤失败也留在场上**：从墓地特殊召唤的永续陷阱（活死人的呼声）结算之后总是留在场上
（对象被 D.D.乌鸦除外了的话不连着怪兽） -/
theorem State.attachTo_reborn_trap {t s : State} {l : Link} {own : Bool} {f : CardFilter}
    (he : l.effect = .reborn own f) (ht : l.isTrap = true) : t.attachTo s l ≠ none := by
  unfold State.attachTo
  rw [he]
  split <;> simp_all <;> split <;> simp

/-- **除外活死人的呼声的怪兽，活死人的呼声留在场上**：怪兽被除外（黑核）的话，连着它的活死人的呼声、六芒星之咒缚
（`SetCard.staysOn`）还在魔法与陷阱区里（编号和卡不变，不再连着怪兽）。被破坏的话它和怪兽一起送去墓地 -/
theorem State.removeMonsters_banish_staysOn (s : State) (side side' : Side) (pred : Monster → Bool) (c : SetCard)
    (hc : c ∈ (s.player side').spellTraps) (hs : c.staysOn = true) :
    ∃ c' ∈ ((s.removeMonsters side pred true).player side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  generalize hids : ((s.player side).monsters.filter pred).map Monster.id = ids
  refine ⟨SetCard.release ids true (s.auraOff c) c, ?_, by unfold SetCard.release; split <;> rfl,
    by unfold SetCard.release; split <;> rfl⟩
  have hkeep : SetCard.attachedTo ids (SetCard.release ids true (s.auraOff c) c) = false := by
    unfold SetCard.release
    split
    · rfl
    · rename_i hn
      simp only [hs, Bool.true_or, Bool.and_true, Bool.not_eq_true] at hn
      exact hn
  have hmem : SetCard.release ids true (s.auraOff c) c ∈ ((s.release ids true).player side').spellTraps := by
    unfold State.release
    cases side' <;> exact List.mem_map_of_mem (f := fun c => c.release ids true (s.auraOff c)) hc
  unfold State.removeMonsters
  rw [hids]
  cases side <;> cases side' <;>
    simp_all [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- 怪兽不是被破坏而离场、送去墓地（解放、作为素材）：连着它们的活死人的呼声、六芒星之咒缚（`SetCard.staysOn`）
还在魔法与陷阱区里（编号和卡不变，不再连着怪兽） -/
theorem State.releaseToGrave_staysOn (s : State) (who side' : Side) (ids : List Nat) (ms : List Monster)
    (off : SetCard → Bool) (c : SetCard) (hc : c ∈ (s.player side').spellTraps) (hs : c.staysOn = true)
    (why : Gone := .released) :
    ∃ c' ∈ ((((s.releaseWith ids true off).toGrave who ms false false why).detach (SetCard.attachedTo ids)).player
      side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  refine ⟨SetCard.release ids true (off c) c, ?_, by unfold SetCard.release; split <;> rfl,
    by unfold SetCard.release; split <;> rfl⟩
  have hkeep : SetCard.attachedTo ids (SetCard.release ids true (off c) c) = false := by
    unfold SetCard.release
    split
    · rfl
    · rename_i hn
      simp only [hs, Bool.true_or, Bool.and_true, Bool.not_eq_true] at hn
      exact hn
  have hmem : SetCard.release ids true (off c) c ∈ ((s.releaseWith ids true off).player side').spellTraps := by
    unfold State.releaseWith
    cases side' <;> exact List.mem_map_of_mem (f := fun c => c.release ids true (off c)) hc
  cases who <;> cases side' <;>
    simp_all [State.detach, State.dropSpellTraps, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- **解放活死人的呼声的怪兽，活死人的呼声留在场上**：解放召唤时解放的怪兽连着的活死人的呼声、六芒星之咒缚
留在场上（编号和卡不变，不再连着怪兽）：它们只在怪兽被破坏时才破坏 -/
theorem State.normalSummon_staysOn {s t : State} {i : Nat} {ts : List Nat} {pos : Position} (side' : Side)
    (h : s.normalSummon i ts pos = some t) (c : SetCard) (hc : c ∈ (s.player side').spellTraps)
    (hs : c.staysOn = true) : ∃ c' ∈ (t.player side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  unfold State.normalSummon at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          obtain ⟨c', hc', h1, h2⟩ := State.releaseToGrave_staysOn
            (s.modifyPlayer .mine fun p =>
              { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters, normalSummoned := true })
            .mine side' ((pickIdxs ts s.me.monsters).map Monster.id) (pickIdxs ts s.me.monsters) s.auraOff c
            (by cases side' <;> exact hc) hs
          refine ⟨c', ?_, h1, h2⟩
          split <;> (try split) <;> cases side' <;> exact hc'
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 起动效果、诱发即时效果的代价解放的怪兽也一样：连着它的活死人的呼声、六芒星之咒缚留在场上 -/
theorem State.payCost_staysOn (s : State) (who side' : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {why : Gone} (c : SetCard) (hc : c ∈ (s.player side').spellTraps) (hs : c.staysOn = true) :
    ∃ c' ∈ ((s.payCost who i use ts why).player side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  unfold State.payCost
  exact State.releaseToGrave_staysOn _ who side' _ _ _ c (by cases who <;> cases side' <;> exact hc) hs why

/-! ## 回到手卡（强制脱出装置） -/

/-- **以场上的卡为对象回到手卡**（强制脱出装置）：和以场上的卡为对象破坏一样选对象，
只能以条件里那种卡为对象（「场上 1 只怪兽」不能以魔法与陷阱区的卡为对象） -/
theorem State.refFor_bounce_kind (s : State) (who side : Side) (f : FieldFilter) (i : Nat) :
    (f.monsters = false → s.refFor who (.bounce f) (some (.monster side i)) = none) ∧
    (f.spellTraps = false → s.refFor who (.bounce f) (some (.spellTrap side i)) = none) := by
  constructor
  · intro hf
    cases h : (s.player side).monsters[i]? <;> simp [State.refFor, h, hf]
  · intro hf
    cases h : (s.player side).spellTraps[i]? <;> simp [State.refFor, h, hf]

/-- 只能以条件里那一方的卡为对象（「对方场上的卡」不能以自己的卡为对象） -/
theorem State.refFor_bounce_side (s : State) (who : Side) (f : FieldFilter) (hf : f.side = some .opp) (i : Nat) :
    s.refFor who (.bounce f) (some (.monster who i)) = none ∧
      s.refFor who (.bounce f) (some (.spellTrap who i)) = none := by
  constructor
  · cases h : (s.player who).monsters[i]? <;> cases who <;> simp_all [State.refFor, FieldFilter.ok, Side.other]
  · cases h : (s.player who).spellTraps[i]? <;> cases who <;> simp_all [State.refFor, FieldFilter.ok, Side.other]

/-- 能选的怪兽：场上的、满足条件的怪兽都能选（强制脱出装置：双方场上的怪兽，表侧表示、里侧表示都行） -/
theorem State.refFor_bounce_monster (s : State) (who side : Side) (f : FieldFilter) (i : Nat) {m : Monster}
    (hm : (s.player side).monsters[i]? = some m) (hf : f.monsters = true) (hok : f.ok who side m.faceUp = true)
    (hc : f.fits m.seen = true) :
    s.refFor who (.bounce f) (some (.monster side i)) = some (some (.monster m.id)) := by
  simp [State.refFor, hm, hf, hok, hc]

/-- **亚马逊灵术师**（`FieldFilter.card`）：只能以满足条件的卡为对象（「亚马逊」怪兽，或者「亚马逊」魔法·陷阱卡） -/
theorem State.refFor_bounce_card (s : State) (who side : Side) (f : FieldFilter) (i : Nat) :
    (∀ m, (s.player side).monsters[i]? = some m → f.fits m.seen = false →
      s.refFor who (.bounce f) (some (.monster side i)) = none) ∧
    ∀ c, (s.player side).spellTraps[i]? = some c → f.fits c.card = false →
      s.refFor who (.bounce f) (some (.spellTrap side i)) = none := by
  constructor
  · intro m hm hf
    simp [State.refFor, hm, hf]
  · intro c hc hf
    simp [State.refFor, hc, hf]

/-- **结算**：对象的怪兽 `m` 还在场上（场上没有别的编号相同的怪兽）、还是条件里的表示形式的话，回到手卡 -/
theorem State.resolve_bounce_monster (s : State) (who side : Side) (f : FieldFilter) {m : Monster}
    (hm : m ∈ (s.player side).monsters)
    (hu : ∀ side', ∀ x ∈ (s.player side').monsters, x.id = m.id → side' = side ∧ x = m)
    (hf : f.monsters = true) (hface : (if m.faceUp then f.faceUp else f.faceDown) = true) :
    s.resolve who (.bounce f) (some (.monster m.id)) = s.bounceMonster side m := by
  simp only [State.resolve]
  split
  · next _ _ x hx =>
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hs, rfl⟩ := hu .mine x (List.mem_of_find?_eq_some hx) hp.1.1
    subst hs
    rfl
  · next _ _ x _ hx =>
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hs, rfl⟩ := hu .opp x (List.mem_of_find?_eq_some hx) hp.1.1
    subst hs
    rfl
  · next _ _ h1 h2 =>
    exfalso
    cases side
    · exact absurd (List.find?_eq_none.1 h1 m hm) (by simp [hf, hface])
    · exact absurd (List.find?_eq_none.1 h2 m hm) (by simp [hf, hface])

/-- 结算时对象已经不在场上，或者变成了条件以外的表示形式（盖放的怪兽被翻开）的话，什么都不做 -/
theorem State.resolve_bounce_gone (s : State) (who : Side) (f : FieldFilter) (id : Nat)
    (h : ∀ side, ∀ m ∈ (s.player side).monsters, m.id = id → (if m.faceUp then f.faceUp else f.faceDown) = false) :
    s.resolve who (.bounce f) (some (.monster id)) = s := by
  simp only [State.resolve]
  split
  · next _ _ x hx =>
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have := h .mine x (List.mem_of_find?_eq_some hx) hp.1.1
    simp [hp.2] at this
  · next _ _ x _ hx =>
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have := h .opp x (List.mem_of_find?_eq_some hx) hp.1.1
    simp [hp.2] at this
  · rfl

/-- 回到手卡的怪兽离开怪兽区（只拿走这一只） -/
theorem State.bounceMonster_monsters (s : State) (side : Side) (m : Monster) :
    ((s.bounceMonster side m).player side).monsters = (s.player side).monsters.erase m := by
  unfold State.bounceMonster State.release
  cases side <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer,
    State.player, Player.takeBack, Player.bury, Player.put, Side.other]

/-- **回到持有者的手卡**：自己的（不是得到控制权的）主卡组的怪兽回到自己的手卡（不再算正规召唤过，`Card.reset`） -/
theorem State.bounceMonster_hand (s : State) (side : Side) (m : Monster) (hf : m.foreign = false)
    (ht : m.token = false) (hx : m.toCard.isExtra = false) :
    ((s.bounceMonster side m).player side).hand = (s.player side).hand ++ [m.toCard.reset] := by
  unfold State.bounceMonster State.release
  cases side <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer,
    State.player, Player.takeBack, Player.bury, Player.put, Side.other, hf, ht, hx]

/-- 额外卡组的怪兽（融合、同调、超量、连接怪兽）不加入手卡，回到额外卡组 -/
theorem State.bounceMonster_extra (s : State) (side : Side) (m : Monster) (hf : m.foreign = false)
    (ht : m.token = false) (hx : m.toCard.isExtra = true) :
    ((s.bounceMonster side m).player side).hand = (s.player side).hand ∧
      ((s.bounceMonster side m).player side).extra = (s.player side).extra ++ [m.toCard] := by
  unfold State.bounceMonster State.release
  cases side <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer,
    State.player, Player.takeBack, Player.bury, Player.put, Side.other, hf, ht, hx]

/-- 回到手卡不是送去墓地：「送去墓地时」的效果不诱发（待处理的诱发效果不变） -/
theorem State.bounceMonster_pending (s : State) (side : Side) (m : Monster) (p : Pend) (hp : p.spellFx = false) :
    p ∈ (s.bounceMonster side m).pending ↔ p ∈ s.pending := by
  unfold State.bounceMonster State.release
  cases side <;> simp [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer,
    Side.other, mem_segoc, Card.not_mem_leaveFires hp]

/-- 连着回到手卡的怪兽的卡不再是原来的样子：装备卡、暗之咒缚、过早的埋葬送去墓地；活死人的呼声、六芒星之咒缚、
效果被无效的陷阱卡留在场上但不再连着怪兽（`State.bounceMonster_staysOn`） -/
theorem State.bounceMonster_detach (s : State) (side side' : Side) (m : Monster) (c : SetCard)
    (ha : c.attached = some m.id) :
    c ∉ ((s.bounceMonster side m).player side').spellTraps := by
  have hat : SetCard.attachedTo [m.id] c = true := by simp [SetCard.attachedTo, ha]
  unfold State.bounceMonster
  cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer, State.player,
      Player.takeBack, Player.bury, Player.put, Side.other, hat]

/-- 活死人的呼声特殊召唤的怪兽、六芒星之咒缚束缚的怪兽回到手卡的话，那张卡不连着怪兽留在场上
（它只在怪兽被破坏时才破坏） -/
theorem State.bounceMonster_staysOn (s : State) (side side' : Side) (m : Monster) (c : SetCard)
    (hc : c ∈ (s.player side').spellTraps) (hs : c.staysOn = true) :
    ∃ c' ∈ ((s.bounceMonster side m).player side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  refine ⟨SetCard.release [m.id] true (s.auraOff c) c, ?_, by unfold SetCard.release; split <;> rfl,
    by unfold SetCard.release; split <;> rfl⟩
  have hkeep : SetCard.attachedTo [m.id] (SetCard.release [m.id] true (s.auraOff c) c) = false := by
    unfold SetCard.release
    split
    · rfl
    · rename_i hn
      simp only [hs, Bool.true_or, Bool.and_true, Bool.not_eq_true] at hn
      exact hn
  have hmem : SetCard.release [m.id] true (s.auraOff c) c ∈ ((s.release [m.id] true).player side').spellTraps := by
    unfold State.release
    cases side' <;> exact List.mem_map_of_mem (f := fun c => c.release [m.id] true (s.auraOff c)) hc
  unfold State.bounceMonster
  cases side <;> cases side' <;>
    simp_all [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer, State.player,
      Player.takeBack, Player.put, Player.bury, Side.other]

theorem State.removeMonsters_hand (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').hand = (s.player side').hand := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- 和离场的卡连着的怪兽离场（`State.dropBound`）不动手卡 -/
theorem State.dropBound_hand (s : State) (gone : List SetCard) (side : Side) :
    ((s.dropBound gone).player side).hand = (s.player side).hand := by
  unfold State.dropBound
  simp only [State.removeMonsters_hand]

/-- **魔法与陷阱区的卡回到手卡**（巨大旋风这类；灵摆区的主卡组灵摆怪兽卡也加入手卡） -/
theorem State.bounceSpellTrap_hand (s : State) (side : Side) (c : SetCard) (hx : c.card.isExtra = false) :
    ((s.bounceSpellTrap side c).player side).hand = (s.player side).hand ++ [c.card.reset] := by
  unfold State.bounceSpellTrap
  rw [State.dropBound_hand]
  cases side <;> simp [State.modifyPlayer, State.player, Player.takeBack, hx]

theorem State.removeMonsters_monsters (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').monsters =
      if side' = side then (s.player side').monsters.filter (fun m => !pred m) else (s.player side').monsters := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- 和离场的卡连着的怪兽离场（`State.dropBound`）：怪兽只会变少 -/
theorem State.dropBound_monsters_sub (s : State) (gone : List SetCard) (side : Side) {m : Monster}
    (hm : m ∈ ((s.dropBound gone).player side).monsters) : m ∈ (s.player side).monsters := by
  unfold State.dropBound at hm
  simp only [State.removeMonsters_monsters] at hm
  cases side <;> simp at hm <;> exact hm.1

/-- **和离场的卡同生共死的怪兽**：离场的卡 `gone` 里的卡连着的怪兽都不在场上了（被破坏，`Bond.banish` 的卡连着的
被除外） -/
theorem State.dropBound_gone (s : State) (gone : List SetCard) (c : SetCard) (hc : c ∈ gone) (id : Nat)
    (ha : c.attached = some id) : ∀ side, ∀ m ∈ ((s.dropBound gone).player side).monsters, m.id ≠ id := by
  intro side m hm hid
  subst hid
  have hin : m.id ∈ (gone.filter fun x => x.card.bond.banish == c.card.bond.banish).filterMap SetCard.attached :=
    List.mem_filterMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simp⟩, ha⟩
  unfold State.dropBound at hm
  simp only [State.removeMonsters_monsters] at hm
  cases hb : c.card.bond.banish <;> rw [hb] at hin <;> cases side <;> simp at hm <;> simp_all

/-- 没有离场的卡的话，怪兽不变 -/
theorem State.dropBound_nil_monsters (s : State) (side : Side) :
    ((s.dropBound []).player side).monsters = (s.player side).monsters := by
  unfold State.dropBound
  simp only [State.removeMonsters_monsters]
  cases side <;> simp

/-- 活死人的呼声回到手卡（离场）的话，它特殊召唤的怪兽被破坏（被人造人-念力震慑者、王宫的通告无效的话不破坏：
`State.auraOff`；过早的埋葬这样只在被破坏时才这样的卡（`Bond.destroyed`）不破坏；不会被它破坏的怪兽留在场上，
`State.bounceSpellTrap_safe`） -/
theorem State.bounceSpellTrap_binds (s : State) (side : Side) (c : SetCard) (id : Nat) (hb : c.binds = true)
    (ha : c.attached = some id) (ho : s.auraOff c = false) (hd : c.card.bond.destroyed = false)
    (hs : s.boundSafe side c = false) :
    ∀ side', ∀ m ∈ ((s.bounceSpellTrap side c).player side').monsters, m.id ≠ id := by
  unfold State.bounceSpellTrap
  have ht : c.takes (s.auraOff c) false = true := by simp [SetCard.takes, hb, ho, hd]
  simp only [ht, hs, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact State.dropBound_gone _ _ c (List.mem_singleton_self c) id ha

/-- **苏生之魂被无效了也照样破坏怪兽**：`Bond.always` 的卡（苏生之魂、正统的血统、天使升降术：ygopro 的脚本没有
活死人的呼声那样「这张卡被无效时不处理」的检查）回到手卡的话，被王宫的通告无效了也破坏它特殊召唤的怪兽 -/
theorem State.bounceSpellTrap_always (s : State) (side : Side) (c : SetCard) (id : Nat) (hb : c.binds = true)
    (ha : c.attached = some id) (hl : c.card.bond.always = true) (hd : c.card.bond.destroyed = false)
    (hs : s.boundSafe side c = false) :
    ∀ side', ∀ m ∈ ((s.bounceSpellTrap side c).player side').monsters, m.id ≠ id := by
  unfold State.bounceSpellTrap
  have ht : c.takes (s.auraOff c) false = true := by simp [SetCard.takes, hb, hl, hd]
  simp only [ht, hs, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact State.dropBound_gone _ _ c (List.mem_singleton_self c) id ha

/-- **过早的埋葬回到手卡，怪兽留在场上**：只在被破坏时才让怪兽离场的卡（`Bond.destroyed`：过早的埋葬、再融合、
契约履行，脚本里看的是 `REASON_DESTROY`）回到手卡的话，怪兽不动 -/
theorem State.bounceSpellTrap_destroyed (s : State) (side w : Side) (c : SetCard)
    (hd : c.card.bond.destroyed = true) :
    ((s.bounceSpellTrap side c).player w).monsters = (s.player w).monsters := by
  unfold State.bounceSpellTrap
  have ht : c.takes (s.auraOff c) false = false := by simp [SetCard.takes, hd]
  simp only [ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [State.dropBound_nil_monsters]
  cases side <;> cases w <;> rfl

/-- **破坏活死人的呼声，怪兽也被破坏**：魔法与陷阱区里被破坏（`b` 为假）、被除外（`b` 为真）的卡连着怪兽、
`SetCard.takes` 的话（效果被无效的活死人的呼声不算，苏生之魂这样 `Bond.always` 的卡照样算；过早的埋葬这样
`Bond.destroyed` 的卡只在被破坏时算），那只怪兽离场（不会被它破坏的怪兽留在场上，`State.boundSafe`） -/
theorem State.removeSpellTraps_takes (s : State) (side : Side) (pred : SetCard → Bool) (b g : Bool) (c : SetCard)
    (hc : c ∈ (s.player side).spellTraps) (hp : pred c = true) (ht : c.takes (s.auraOff c) (!b && !g) = true) (id : Nat)
    (ha : c.attached = some id) (hs : s.boundSafe side c = false) :
    ∀ side', ∀ m ∈ ((s.removeSpellTraps side pred b g).player side').monsters, m.id ≠ id := by
  unfold State.removeSpellTraps
  exact State.dropBound_gone _ _ c (List.mem_filter.2 ⟨hc, by simp [hp, ht, hs]⟩) id ha

/-- **除外过早的埋葬，怪兽留在场上**：被除外（宇宙旋风）的卡都是只在被破坏时才让怪兽离场的卡（`Bond.destroyed`）
的话，双方的怪兽都不动 -/
theorem State.removeSpellTraps_banish_destroyed (s : State) (side w : Side) (pred : SetCard → Bool)
    (hd : ∀ c ∈ (s.player side).spellTraps, pred c = true → c.card.bond.destroyed = true) :
    ((s.removeSpellTraps side pred true).player w).monsters = (s.player w).monsters := by
  unfold State.removeSpellTraps
  have hg : ((s.player side).spellTraps.filter fun c =>
      pred c && c.takes (s.auraOff c) (!true && !false) && !s.boundSafe side c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    cases hp : pred c
    · simp
    · simp [SetCard.takes, hd c hc hp]
  rw [hg, State.dropBound_nil_monsters]
  cases side <;> cases w <;> rfl

/-- **正统的血统的怪兽回到手卡，正统的血统也送去墓地**：`Bond.strict` 的卡（正统的血统、天使升降术写着「那只怪兽
离场时」）不是 `SetCard.staysOn`，它连着的怪兽回到手卡的话它送去墓地（活死人的呼声留在场上：
`State.bounceMonster_staysOn`） -/
theorem State.bounceMonster_strict (s : State) (side side' : Side) (m : Monster) (c : SetCard)
    (hc : c ∈ (s.player side').spellTraps) (ha : c.attached = some m.id) (hs : c.card.bond.strict = true)
    (hl : c.card.staysOnLeave = false) (ho : s.auraOff c = false) (hp : c.card.isPendulum = false) :
    c.card ∈ ((s.bounceMonster side m).player side').grave := by
  have hr : SetCard.release [m.id] true (s.auraOff c) c = c := by
    have hst : c.staysOn = false := by simp [SetCard.staysOn, hs, hl]
    simp [SetCard.release, hst, ho]
  have hat : SetCard.attachedTo [m.id] c = true := by simp [SetCard.attachedTo, ha]
  have hmem : SetCard.release [m.id] true (s.auraOff c) c ∈ ((s.release [m.id] true).player side').spellTraps := by
    unfold State.release
    cases side' <;> exact List.mem_map_of_mem (f := fun c => c.release [m.id] true (s.auraOff c)) hc
  rw [hr] at hmem
  have hex : ∃ a, (a ∈ ((s.release [m.id] true).player side').spellTraps ∧ SetCard.attachedTo [m.id] a = true) ∧
      a.card = c.card := ⟨c, ⟨hmem, hat⟩, rfl⟩
  unfold State.bounceMonster
  cases side <;> cases side' <;>
    simp_all [State.detach, State.dropSpellTraps, State.addPending, State.toHand, State.modifyPlayer, State.player,
      Player.takeBack, Player.bury, Player.put, Side.other]

/-! ## 丢弃手卡的代价、叠返和魔法干扰阵 -/

/-- **代价是丢弃手卡**：代价是丢弃 `n` 张手卡的卡，发动时选的正好是 `n` 张（发动的卡离开之后还有的手卡，
编号从小到大）；代价既不是丢弃手卡、也不是解放怪兽（`State.activateFrom_tribute`）、把场上的卡送去墓地、除外墓地的卡
（`State.activateFrom_banishGY`）、把手卡放回卡组（`Cost.sinks`）的卡不能选（`Cost.cards` 是 0） -/
theorem State.activateFrom_discard {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (ht : c.kind.cost.tributes = false) (hg : c.kind.cost.exiles = false) (hb : c.kind.cost.sinks = false)
    (h : s.activateFrom fromHand i t d = some x) :
    d.length = c.kind.cost.cards ∧ strictlyIncreasing d = true ∧
      ∀ j ∈ d, j < ((s.player s.priority).leave fromHand i c).hand.length := by
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  revert hok ht hg hb
  cases c.kind.cost with
  | none => intro _ _ _; simp [Cost.ok, Cost.cards]; rintro rfl; simp [strictlyIncreasing]
  | payLP n => intro _ _ _; simp [Cost.ok, Cost.cards]; rintro rfl; simp [strictlyIncreasing]
  | halfLP => intro _ _ _; simp [Cost.ok, Cost.cards]; rintro rfl; simp [strictlyIncreasing]
  | banishTop n need => intro _ _ _; simp [Cost.ok, Cost.cards]; rintro rfl; simp [strictlyIncreasing]
  | mill n => intro _ _ _; simp [Cost.ok, Cost.cards]; rintro rfl; simp [strictlyIncreasing]
  | tribute n f a b => simp [Cost.tributes]
  | sendST n f u m => simp [Cost.tributes]
  | banishGY n f need => simp [Cost.exiles]
  | bottom n f top => simp [Cost.sinks]
  | discard n f | banish n f =>
    intro _ _ _
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq, Cost.cards, List.all_eq_true, decide_eq_true_eq]
    rintro ⟨⟨⟨hinc, hlen⟩, hall⟩, -⟩
    exact ⟨hlen, hinc, hall⟩

theorem State.player_modifyPlayer (s : State) (side side' : Side) (f : Player → Player) :
    (s.modifyPlayer side f).player side' = if side' = side then f (s.player side') else s.player side' := by
  cases side <;> cases side' <;> rfl

theorem Player.leave_monsters_eq (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).monsters = p.monsters := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

/-- **代价是解放怪兽、把怪兽送去墓地**（高等抽卡、超进化药；马骨的对价）：代价是解放（送去墓地）`n` 只满足 `f` 的
怪兽的卡，发动时选的正好是自己场上的 `n` 只（编号从小到大），都满足 `f`，都能解放（送去墓地：`Monster.payable`） -/
theorem State.activateFrom_tribute {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n : Nat} {f : MonsterFilter} {a b : Bool}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .tribute n f a b)
    (h : s.activateFrom fromHand i t d = some x) :
    d.length = n ∧ strictlyIncreasing d = true ∧ (∀ j ∈ d, j < (s.player s.priority).monsters.length) ∧
      ∀ m ∈ pickIdxs d (s.player s.priority).monsters, f.matches .mine .mine m = true ∧ m.payable b = true := by
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  rw [hc] at hok
  simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Player.leave_monsters_eq] at hok
  exact ⟨hok.1.1.2, hok.1.1.1, hok.1.2, fun m hm => (hok.2 m hm).1⟩

/-- **解放的怪兽在发动时离场**：代价是解放怪兽的卡发动之后，选的那几只已经不在自己的怪兽区了 -/
theorem State.activateFrom_tribute_monsters {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n : Nat} {f : MonsterFilter} {a b : Bool}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .tribute n f a b)
    (h : s.activateFrom fromHand i t d = some x) :
    (x.player s.priority).monsters = dropIdxs d (s.player s.priority).monsters := by
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          rw [State.pushLink_player, State.paid, hc, State.payTributes, State.payCost_monsters, updateAt_id]
          simp [State.player_modifyPlayer, Player.payFor, hc, Cost.pay, Player.lockName, Player.swear,
            Player.swearOath, Player.leave_monsters_eq]
    · contradiction

/-- **解放之后再看效果能不能用**（超进化药、突然进化）：代价是解放怪兽的卡，对象和效果的条件（比如有没有空的格子
特殊召唤怪兽）按解放之后的局面判断 -/
theorem State.targetState_tribute {s : State} {fromHand : Bool} {i : Nat} {c : Card} {d : List Nat}
    (h : c.kind.cost.tributes = true) : s.targetState fromHand i c d = s.paid fromHand i c d := by
  simp [State.targetState, h]

/-- **火灵术-「红」**：给与的伤害是解放的怪兽原本的攻击力（发动时定下来，`State.pushLink`） -/
theorem Cost.effectOf_atkDamage (n : Nat) (f : MonsterFilter) (ms : List Monster) (a toMe : Nat) :
    (Cost.tribute n f true).effectOf n ms (.damage a toMe) = .damage (ms.map (·.spec.atk)).sum toMe := rfl

/-- **丢弃的手卡要满足条件**（魔法再生：「把 2 张魔法卡从手卡送去墓地」）：丢弃的都是满足 `f` 的卡 -/
theorem State.activateFrom_discard_filter {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n : Nat} {f : CardFilter}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .discard n f)
    (h : s.activateFrom fromHand i t d = some x) :
    ∀ y ∈ pickIdxs d ((s.player s.priority).leave fromHand i c).hand, f.matches y = true := by
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  rw [hc] at hok
  simp only [Cost.ok, Bool.and_eq_true, List.all_eq_true] at hok
  exact hok.2

/-- 手卡不够丢弃的话（发动的卡离开之后），代价是丢弃手卡的卡不能发动 -/
theorem State.no_discard_no_activate {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (hh : ((s.player s.priority).leave fromHand i c).hand.length < c.kind.cost.cards) :
    s.activateFrom fromHand i t d = none := by
  cases h : s.activateFrom fromHand i t d with
  | none => rfl
  | some x =>
    have ht : c.kind.cost.tributes = false := by
      revert hh
      cases c.kind.cost <;> simp [Cost.tributes, Cost.cards]
    have hg : c.kind.cost.exiles = false := by
      revert hh
      cases c.kind.cost <;> simp [Cost.exiles, Cost.cards]
    have hb : c.kind.cost.sinks = false := by
      revert hh
      cases c.kind.cost <;> simp [Cost.sinks, Cost.cards]
    obtain ⟨h1, h2, h3⟩ := State.activateFrom_discard hs ht hg hb h
    have := (mem_combos_range h2 (List.all_eq_true.2 fun j hj => decide_eq_true (h3 j hj))).2
    omega

/-- **丢弃的手卡送去墓地**：发动盖放的卡、丢弃 `js` 这几张手卡之后，那几张卡从手卡送去墓地 -/
theorem State.activateSet_discard {s x : State} {i : Nat} {js : List Nat} {t : Option Target} {c : Card}
    {src : Option Nat} {n : Nat} {f : CardFilter} (hs : s.source false i = some (c, src))
    (hc : c.kind.cost = .discard n f) (h : s.activateFrom false i t js = some x) :
    (x.player s.priority).hand = dropIdxs js (s.player s.priority).hand ∧
      (x.player s.priority).grave = (s.player s.priority).grave ++ pickIdxs js (s.player s.priority).hand := by
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          simp only [State.pushLink_player, State.paid, hc, State.payTributes]
          cases hp : s.priority <;>
            simp [State.modifyPlayer, State.player, hp, Player.payFor, Cost.pay, hc,
              Player.leave, Player.lockName]
    · contradiction

/-! ## 除外卡组最上面的卡、除外墓地的卡的代价 -/

/-- 发动的卡离开原来的位置不改变卡组 -/
theorem Player.leave_deck (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).deck = p.deck := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

/-- 发动的卡离开原来的位置不改变除外的卡 -/
theorem Player.leave_banished (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).banished = p.banished := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp only [↓reduceIte]
    split <;> rfl

/-- 发动的魔法陷阱卡离开原来的位置不改变墓地（手坑作为代价丢弃才送去墓地） -/
theorem Player.leave_grave_spell (p : Player) (fromHand : Bool) (i : Nat) {c : Card} (hc : c.isMonster = false) :
    (p.leave fromHand i c).grave = p.grave := by
  unfold Player.leave
  cases fromHand
  · rfl
  · simp [hc]

/-- 代价不是解放怪兽的卡发动之后，发动的一方就是卡离开原来的位置、支付了代价之后的（`Player.payFor`） -/
theorem State.activateFrom_payFor {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} (hs : s.source fromHand i = some (c, src))
    (ht : c.kind.cost.tributes = false) (h : s.activateFrom fromHand i t d = some x) :
    x.player s.priority = (s.player s.priority).payFor fromHand i c d := by
  have hp : ∀ s' : State, s'.payTributes s.priority c.kind.cost d = s' := by
    intro s'
    revert ht
    cases c.kind.cost <;> simp [State.payTributes, Cost.tributes]
  simp only [State.activateFrom, hs, State.activateCard] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [Option.some.injEq] at h
          subst h
          rw [State.pushLink_player, State.paid, hp, State.player_modifyPlayer]
          simp
    · contradiction

/-- **除外卡组最上面的卡的代价**（强欲而贪欲之壶）：发动时自己卡组至少有 `need` 张卡（不用选卡）；
发动之后，卡组最上面的 `n` 张卡已经除外了 -/
theorem State.activateFrom_banishTop {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n need : Nat}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .banishTop n need)
    (h : s.activateFrom fromHand i t d = some x) :
    d = [] ∧ need ≤ (s.player s.priority).deck.length ∧
      (x.player s.priority).deck = (s.player s.priority).deck.drop n ∧
      (x.player s.priority).banished = (s.player s.priority).banished ++ (s.player s.priority).deck.take n := by
  have hx := State.activateFrom_payFor hs (by simp [hc, Cost.tributes]) h
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  rw [hc] at hok
  simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Player.leave_deck] at hok
  rw [hx]
  simp [Player.payFor, hc, Cost.pay, Player.leave_deck, Player.leave_banished, hok.1, hok.2, Player.lockName,
    Player.swear, Player.swearOath]

/-- 自己卡组不到 `need` 张的话不能发动（强欲而贪欲之壶：卡组不到 12 张） -/
theorem State.no_banishTop_no_activate {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n need : Nat}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .banishTop n need)
    (hd : (s.player s.priority).deck.length < need) : s.activateFrom fromHand i t d = none := by
  cases h : s.activateFrom fromHand i t d with
  | none => rfl
  | some x =>
    have := (State.activateFrom_banishTop hs hc h).2.1
    omega

/-- **除外墓地的卡的代价**（我我我抽卡、终结之始）：发动时选的正好是自己墓地的 `n` 张卡（发动的卡离开原来的位置之后，
编号从小到大），都满足 `f`，墓地里满足 `f` 的卡至少有 `need` 张；发动之后，那几张卡从墓地除外了 -/
theorem State.activateFrom_banishGY {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n need : Nat} {f : CardFilter}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .banishGY n f need)
    (h : s.activateFrom fromHand i t d = some x) :
    d.length = n ∧ strictlyIncreasing d = true ∧
      (∀ j ∈ d, j < ((s.player s.priority).leave fromHand i c).grave.length) ∧
      (∀ y ∈ pickIdxs d ((s.player s.priority).leave fromHand i c).grave, f.matches y.lying = true) ∧
      need ≤ ((s.player s.priority).leave fromHand i c).grave.countP (f.matches ·.lying) ∧
      (x.player s.priority).grave = dropIdxs d ((s.player s.priority).leave fromHand i c).grave ∧
      (x.player s.priority).banished =
        (s.player s.priority).banished ++ pickIdxs d ((s.player s.priority).leave fromHand i c).grave := by
  have hx := State.activateFrom_payFor hs (by simp [hc, Cost.tributes]) h
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  rw [hc] at hok
  simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hinc, hlen⟩, hall⟩, hf⟩, hneed⟩ := hok
  refine ⟨hlen, hinc, hall, hf, hneed, ?_, ?_⟩ <;> rw [hx] <;>
    simp [Player.payFor, hc, Cost.pay, Player.leave_banished, Player.lockName, Player.swear, Player.swearOath]

/-- 自己墓地里满足 `f` 的卡不到 `need` 张的话不能发动（终结之始：暗属性怪兽不到 7 只；我我我抽卡：「我我我」怪兽不到 3 只） -/
theorem State.no_banishGY_no_activate {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n need : Nat} {f : CardFilter}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .banishGY n f need)
    (hg : ((s.player s.priority).leave fromHand i c).grave.countP (f.matches ·.lying) < need) :
    s.activateFrom fromHand i t d = none := by
  cases h : s.activateFrom fromHand i t d with
  | none => rfl
  | some x =>
    have := (State.activateFrom_banishGY hs hc h).2.2.2.2.1
    omega

/-- **「魔法卡发动时」**（魔法干扰阵）：连锁上最后一环是魔法卡的发动，哪一方发动的都可以 -/
theorem State.triggerOk_spellActivated (s : State) (who : Side) :
    s.triggerOk who .spellActivated = true ↔
      ∃ l ls c, s.chain = l :: ls ∧ l.card = some c ∧ l.isTrap = false := by
  unfold State.triggerOk
  cases h : s.chain with
  | nil => simp
  | cons l ls => simp [Option.isSome_iff_exists]

/-- **「通常召唤时发动的怪兽效果发动时」**（叠返）：连锁上最后一环是通常召唤成功时诱发的怪兽效果 -/
theorem State.triggerOk_summonEffect (s : State) (who : Side) :
    s.triggerOk who .summonEffect = true ↔
      ∃ l ls, s.chain = l :: ls ∧ l.card = none ∧ l.onSummon = true := by
  unfold State.triggerOk
  cases h : s.chain with
  | nil => simp
  | cons l ls => simp [Option.isNone_iff_eq_none]

/-- 「……发动时」（`Trigger.chaining`）：没有连锁（没有发动）的话不满足 -/
theorem State.triggerOk_chaining_nil {s : State} {who : Side} {k : Chaining} (h : s.chain = []) :
    s.triggerOk who (.chaining k) = false := by
  simp [State.triggerOk, h]

/-- **「……发动时」**（`Trigger.chaining`）：连锁上最后一环是卡 `c` 的发动（魔法·陷阱卡、发动到灵摆区的灵摆怪兽卡）时，
`c` 要满足 `k.card`；只限对方的话这一环是对方发动的，只在战斗阶段的话现在是战斗阶段，伤害计算时不能发动的话现在不是 -/
theorem State.triggerOk_chaining_card {s : State} {who : Side} {k : Chaining} {l : Link} {ls : List Link}
    {c : Card} (h : s.chain = l :: ls) (hc : l.card = some c) :
    s.triggerOk who (.chaining k) = true ↔
      (k.battle = true → s.phase = .battle) ∧ (k.notCalc = true → s.window ≠ some .damageCalc) ∧
        (k.opp = true → l.who ≠ who) ∧ ∃ f, k.card = some f ∧ f.matches c = true := by
  rcases k with ⟨opp, card, monster, other, battle, notCalc⟩
  cases opp <;> cases battle <;> cases notCalc <;> cases card <;> simp [State.triggerOk, h, hc, and_assoc]

/-- **「……发动时」**：连锁上最后一环是怪兽的效果的发动时，`k.monster` 要为真（其他条件和卡的发动一样） -/
theorem State.triggerOk_chaining_monster {s : State} {who : Side} {k : Chaining} {l : Link} {ls : List Link}
    (h : s.chain = l :: ls) (hc : l.card = none) (hf : l.spellFx = false) :
    s.triggerOk who (.chaining k) = true ↔
      (k.battle = true → s.phase = .battle) ∧ (k.notCalc = true → s.window ≠ some .damageCalc) ∧
        (k.opp = true → l.who ≠ who) ∧ k.monster = true := by
  rcases k with ⟨opp, card, monster, other, battle, notCalc⟩
  cases opp <;> cases battle <;> cases notCalc <;> simp [State.triggerOk, h, hc, hf, and_assoc]

/-- 只在战斗阶段的（威风堂堂、猛力反击、陷阱干扰阵）在主要阶段不能发动 -/
theorem State.triggerOk_chaining_battle {s : State} {who : Side} {k : Chaining} (hk : k.battle = true)
    (hp : s.phase ≠ .battle) : s.triggerOk who (.chaining k) = false := by
  simp [State.triggerOk, hk, hp]

/-- 陷阱干扰阵（`Chaining.notCalc`）伤害计算时不能发动（反击陷阱本来在伤害计算时也能发动） -/
theorem State.triggerOk_chaining_calc {s : State} {who : Side} {k : Chaining} (hk : k.notCalc = true)
    (hw : s.window = some .damageCalc) : s.triggerOk who (.chaining k) = false := by
  simp [State.triggerOk, hk, hw]

/-- 只响应某种魔法卡的发动的（铠甲破坏：装备魔法；魔力终了宣告：永续魔法）不响应别的种类的魔法卡的发动 -/
theorem State.triggerOk_chaining_spell {s : State} {who : Side} {k : Chaining} {t t' : SpellType} {l : Link}
    {ls : List Link} {c : Card} {e : Effect} {cost : Cost} {a : List Aura}
    (hk : k.card = some { sort := .spell (some t) }) (h : s.chain = l :: ls) (hl : l.card = some c)
    (hc : c.kind = .spell t' e cost a) (ht : t' ≠ t) : s.triggerOk who (.chaining k) = false := by
  have := State.triggerOk_chaining_card (who := who) (k := k) h hl
  simp only [hk, Option.some.injEq, exists_eq_left', CardFilter.matches, hc] at this
  simpa [Ne.symm ht] using this

/-- 只有通常召唤成功时诱发的效果记为 `onSummon`（反转召唤、反转、离场时诱发的都不是） -/
theorem Monster.fires_onSummon {m : Monster} {side : Side} {ev : TrigEvent} {p : Pend}
    (hp : p ∈ m.fires side ev) : p.onSummon = true ↔ ev.isNormal = true := by
  unfold Monster.fires at hp
  split at hp
  · split at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp
    · simp at hp
  · simp at hp

/-! ## 战斗伤害 -/

/-- 「战斗破坏对方怪兽时」的效果诱发：双方的卡和基本分都不变 -/
@[simp] theorem State.destroying_me (s : State) (kill : Bool) (side : Side) (m foe : Monster) :
    (s.destroying kill side m foe).me = s.me := by
  unfold State.destroying
  split <;> rfl

@[simp] theorem State.destroying_opp (s : State) (kill : Bool) (side : Side) (m foe : Monster) :
    (s.destroying kill side m foe).opp = s.opp := by
  unfold State.destroying
  split <;> rfl

theorem State.battleDestroy_opp (s : State) (side : Side) (id foe : Nat) :
    (s.battleDestroy side id foe).opp.lp = s.opp.lp ∧
      (s.battleDestroy side id foe).opp.battleSafe = s.opp.battleSafe ∧
      (s.battleDestroy side id foe).opp.battleProtected = s.opp.battleProtected := by
  unfold State.battleDestroy
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · cases side <;> simp [State.updateMonster, State.modifyPlayer, Player.battleSafe]
    · cases side <;> simp [State.removeMonsters, State.release, State.dropMonsters, State.detach, State.dropSpellTraps,
    State.toGrave, State.addPending, State.updateMonster, State.modifyPlayer, Player.put, Player.bury, Side.other,
    Player.battleSafe]

theorem State.battleDestroy_me (s : State) (side : Side) (id foe : Nat) :
    (s.battleDestroy side id foe).me.lp = s.me.lp ∧
      (s.battleDestroy side id foe).me.battleSafe = s.me.battleSafe := by
  unfold State.battleDestroy
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · cases side <;> simp [State.updateMonster, State.modifyPlayer, Player.battleSafe]
    · cases side <;> simp [State.removeMonsters, State.release, State.dropMonsters, State.detach, State.dropSpellTraps,
    State.toGrave, State.addPending, State.updateMonster, State.modifyPlayer, Player.put, Player.bury, Side.other,
    Player.battleSafe]

/-- 场上没有「不受……的效果影响」：双方的魔法与陷阱区没有这样的卡（`Aura.exempt`），双方场上的怪兽没有这样的持续效果
（`MonsterSpec.exempts`），也没有这回合得到的（`Monster.immunes`） -/
def State.noImmune (s : State) : Prop :=
  ∀ w, (∀ c ∈ (s.player w).spellTraps, ∀ a ∈ c.card.kind.auras, ∀ e, a ≠ .exempt e) ∧
    ∀ c ∈ (s.player w).monsters, c.spec.exempts = [] ∧ c.immunes = []

/-- 没有「不受……的效果影响」的话，没有这回合得到的的怪兽 `m` 什么效果都受影响 -/
theorem State.immunities_nil (s : State) (side : Side) (m : Monster) (hq : s.noImmune) (hz : m.immunes = []) :
    s.immunities side m = [] := by
  have h1 : ∀ who, ((s.player who).monsters.flatMap fun c =>
      if c.faceUp then (c.spec.exempts.filter fun e => e.covers s who (some c) side m).map fun e => (who, e.immune)
      else []) = [] := by
    intro who
    rw [List.flatMap_eq_nil_iff]
    intro c hc
    rw [((hq who).2 c hc).1]
    split <;> rfl
  have h2 : ∀ who, ((s.player who).spellTraps.flatMap fun c =>
      if c.faceUp && c.attached.all (· == m.id) && !s.auraOff c then
        c.card.kind.auras.filterMap fun
          | .exempt e => if e.covers s who none side m then some (who, e.immune) else none
          | _ => none
      else []) = [] := by
    intro who
    rw [List.flatMap_eq_nil_iff]
    intro c hc
    split
    · rw [List.filterMap_eq_nil_iff]
      intro a ha
      cases a <;> first | rfl | exact absurd rfl ((hq who).1 c hc _ ha _)
    · rfl
  unfold State.immunities
  split
  · rw [hz, List.nil_append, List.flatMap_eq_nil_iff]
    intro who _
    rw [h1 who, List.nil_append]
    exact h2 who
  · rfl

theorem State.immuneTo_nil (s : State) (x : Source) (side : Side) (m : Monster) (hq : s.noImmune)
    (hz : m.immunes = []) : s.immuneTo x side m = false := by
  simp [State.immuneTo, State.immunities_nil s side m hq hz]

theorem State.immune_nil (s : State) (x : Option Source) (side : Side) (m : Monster) (hq : s.noImmune)
    (hz : m.immunes = []) : s.immune x side m = false := by
  cases x with
  | none => rfl
  | some x => exact State.immuneTo_nil s x side m hq hz

theorem State.deaf_nil (s : State) (side : Side) (m : Monster) (hq : s.noImmune) (hz : m.immunes = []) :
    s.deaf side m = [] := by
  simp [State.deaf, State.immunities_nil s side m hq hz]

theorem State.noImmune_congr {s t : State} (h1 : ∀ w, (t.player w).spellTraps = (s.player w).spellTraps)
    (h2 : ∀ w, ∀ c ∈ (t.player w).monsters, c.spec.exempts = [] ∧ c.immunes = []) (h : s.noImmune) : t.noImmune :=
  fun w => ⟨fun c hc => (h w).1 c (h1 w ▸ hc), h2 w⟩

/-- 改变一只怪兽：改变之后的样子没有「不受……的效果影响」的话，场上还是没有 -/
theorem State.noImmune_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster) (hq : s.noImmune)
    (hx : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.exempts = [] ∧ (f c).immunes = []) :
    (s.updateMonster side id f).noImmune := by
  refine State.noImmune_congr (fun w => by cases side <;> cases w <;> rfl) (fun w c hc => ?_) hq
  have key : ∀ (l : List Monster), (∀ x ∈ l, x.spec.exempts = [] ∧ x.immunes = []) →
      (∀ x ∈ l, x.id = id → (f x).spec.exempts = [] ∧ (f x).immunes = []) →
      c ∈ l.map (fun x => if x.id == id then f x else x) → c.spec.exempts = [] ∧ c.immunes = [] := by
    intro l h1 h2 h3
    obtain ⟨x, hx1, rfl⟩ := List.mem_map.1 h3
    split
    · next h => exact h2 x hx1 (by simpa using h)
    · exact h1 x hx1
  cases side <;> cases w <;>
    first
    | exact key _ (hq _).2 hx hc
    | exact (hq .mine).2 c hc
    | exact (hq .opp).2 c hc

/-- **和睦的使者**保护着 `side` 一方的怪兽，场上没有「不受……的效果影响」的话每只都保护着 -/
theorem State.protects_of (s : State) (side : Side) (id : Nat) (h : (s.player side).battleProtected = true)
    (hq : s.noImmune) : s.protects side id = true := by
  unfold State.protects
  rw [h, Bool.true_and]
  cases hp : (s.player side).protectors with
  | nil => rfl
  | cons x xs =>
    cases hm : (s.player side).monster? id with
    | none => rfl
    | some m =>
      have hz := ((hq side).2 m (List.mem_of_find?_eq_some hm)).2
      simp [State.immuneTo_nil s x side m hq hz]

/-- 和睦的使者：战斗破坏不了受保护的怪兽（`State.protects`） -/
theorem State.battleDestroy_protected (s : State) (side : Side) (id foe : Nat) (h : s.protects side id = true) :
    s.battleDestroy side id foe = s := by
  simp [State.battleDestroy, h]

theorem State.battleDestroy_mine_oppMonsters (s : State) (id foe : Nat) :
    (s.battleDestroy .mine id foe).opp.monsters = s.opp.monsters := by
  unfold State.battleDestroy
  split
  · rfl
  · split
    · rfl
    · simp [State.updateMonster, State.modifyPlayer]
    · simp [State.removeMonsters, State.release, State.dropMonsters, State.detach, State.dropSpellTraps,
    State.toGrave, State.addPending, State.updateMonster, State.modifyPlayer, Player.put, Player.bury, Side.other]

theorem State.battleDestroy_opp_meMonsters (s : State) (id foe : Nat) :
    (s.battleDestroy .opp id foe).me.monsters = s.me.monsters := by
  unfold State.battleDestroy
  split
  · rfl
  · split
    · rfl
    · simp [State.updateMonster, State.modifyPlayer]
    · simp [State.removeMonsters, State.release, State.dropMonsters, State.detach, State.dropSpellTraps,
    State.toGrave, State.addPending, State.updateMonster, State.modifyPlayer, Player.put, Player.bury, Side.other]

theorem State.updateMonster_opp (s : State) (side : Side) (id : Nat) (f : Monster → Monster) :
    (s.updateMonster side id f).opp.lp = s.opp.lp ∧
      (s.updateMonster side id f).opp.battleSafe = s.opp.battleSafe ∧
      (s.updateMonster side id f).opp.battleProtected = s.opp.battleProtected ∧
      (s.updateMonster side id f).opp.monsters.length = s.opp.monsters.length ∧
      (s.updateMonster side id f).me.lp = s.me.lp ∧
      (s.updateMonster side id f).me.battleSafe = s.me.battleSafe := by
  cases side <;> simp [State.updateMonster, State.modifyPlayer, Player.battleSafe]

private theorem any_map_update {l : List Monster} {id : Nat} {f : Monster → Monster} {P : Monster → Bool}
    (h : ∀ c ∈ l, c.id = id → P c = false ∧ P (f c) = false) :
    (l.map fun m => if m.id == id then f m else m).any P = l.any P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons]
    rw [ih (fun c hc => h c (by simp [hc]))]
    by_cases ha : a.id = id
    · have := h a (by simp) ha
      simp [ha, this.1, this.2]
    · simp [ha]

/-- 改变的怪兽改变前后都不是人造人-念力震慑者的话，场上有没有人造人-念力震慑者不变 -/
theorem State.jinzoOn_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false ∧ (f c).spec.noTraps = false) :
    (s.updateMonster side id f).jinzoOn = s.jinzoOn := by
  have hw : (s.updateMonster side id f).summoningIds = s.summoningIds := by cases side <;> rfl
  have hm := any_map_update (l := (s.player side).monsters) (id := id) (f := f)
    (P := fun m => m.faceUp && m.spec.noTraps && !s.summoningIds.contains m.id)
    fun c hc hid => by simp [(hn c hc hid).1, (hn c hc hid).2]
  unfold State.jinzoOn
  rw [hw]
  cases side <;>
    simp only [State.updateMonster, State.modifyPlayer, State.player, List.any_cons, List.any_nil,
      Bool.or_false] at hm ⊢ <;> rw [hm]

/-- 双方魔法与陷阱区一样、场上有没有人造人-念力震慑者一样的话，哪些卡的效果被无效也一样 -/
theorem State.auraOff_congr {s t : State} (h1 : ∀ w, (t.player w).spellTraps = (s.player w).spellTraps)
    (h2 : t.jinzoOn = s.jinzoOn) : t.auraOff = s.auraOff := by
  funext c
  simp only [State.auraOff, State.trapsOff, h1, h2]

theorem State.mods_congr {s t : State} (h1 : ∀ w, (t.player w).spellTraps = (s.player w).spellTraps)
    (h2 : t.jinzoOn = s.jinzoOn) (side : Side) (m : Monster) {z : List Nat} : t.mods side m z = s.mods side m z := by
  simp only [State.mods, State.auraOff_congr h1 h2, h1]

theorem State.mods_addPending (s : State) (ps : List Pend) (who : Side) (m : Monster) {z : List Nat} :
    (s.addPending ps).mods who m z = s.mods who m z :=
  State.mods_congr (fun w => by cases w <;> rfl) rfl who m

/-- 魔法陷阱卡的持续效果的修正只看魔法与陷阱区（和场上有没有表侧表示的人造人-念力震慑者：它让陷阱卡的效果无效），
改动的怪兽改动前后都不是人造人-念力震慑者的话不影响 -/
theorem State.mods_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false ∧ (f c).spec.noTraps = false)
    (who : Side) (m : Monster) {z : List Nat} : (s.updateMonster side id f).mods who m z = s.mods who m z :=
  State.mods_congr (fun w => by cases side <;> cases w <;> rfl) (State.jinzoOn_updateMonster s side id f hn) who m

/-- 加上空的修正不变 -/
theorem Mods.add_empty (a : Mods) : a.add {} = a := by
  cases a
  simp [Mods.add]

/-- 每一步都不改变的折叠，结果就是初值 -/
theorem List.foldl_stable {α β : Type} (g : β → α → β) (b : β) (l : List α) (h : ∀ a ∈ l, g b a = b) :
    l.foldl g b = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- 双方的魔法与陷阱区都没有「每有 1 张……，装备的怪兽的攻击力上升」的装备卡（`Aura.per`：团结之力、魔导师之力），
也没有「只在伤害计算时」的攻击力·守备力变化（`Aura.clash`：摩天楼、紫炎的霞城），也没有按条件、按张数的持续变化
（`Flux`：联合军、强者的苦痛、黑魔术少女） -/
def State.noPer (s : State) : Prop :=
  ∀ w, (∀ c ∈ (s.player w).spellTraps, ∀ a ∈ c.card.kind.auras,
      (∀ p, a ≠ .per p) ∧ (∀ k, a ≠ .clash k) ∧ ∀ x, a ≠ .flux x) ∧
    ∀ c ∈ (s.player w).monsters, c.spec.fluxes = []

theorem State.noPer_congr {s t : State} (h1 : ∀ w, (t.player w).spellTraps = (s.player w).spellTraps)
    (h2 : ∀ w, ∀ c ∈ (t.player w).monsters, c.spec.fluxes = []) (h : s.noPer) : t.noPer :=
  fun w => ⟨fun c hc => (h w).1 c (h1 w ▸ hc), h2 w⟩

/-- 改变一只怪兽：改变之后的样子没有 `Flux` 的话，场上还是没有 -/
theorem State.noPer_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster) (hq : s.noPer)
    (hx : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.fluxes = []) : (s.updateMonster side id f).noPer := by
  refine State.noPer_congr (fun w => by cases side <;> cases w <;> rfl) (fun w c hc => ?_) hq
  have key : ∀ (l : List Monster), (∀ x ∈ l, x.spec.fluxes = []) → (∀ x ∈ l, x.id = id → (f x).spec.fluxes = []) →
      c ∈ l.map (fun x => if x.id == id then f x else x) → c.spec.fluxes = [] := by
    intro l h1 h2 h3
    obtain ⟨x, hx1, rfl⟩ := List.mem_map.1 h3
    split
    · next h => exact h2 x hx1 (by simpa using h)
    · exact h1 x hx1
  cases side <;> cases w <;>
    first
    | exact key _ (hq _).2 hx hc
    | exact (hq .mine).2 c hc
    | exact (hq .opp).2 c hc

/-- 没有 `Aura.per` 的话，装备卡按张数的修正（`State.auraPer`）是 0 -/
theorem State.auraPer_nil (s : State) (m : Monster) (hq : s.noPer) {z : List Nat} : s.auraPer m z = {} := by
  have hw : ∀ w, (s.player w).spellTraps.foldl (fun (acc : Mods) c =>
      if c.faceUp && m.faceUp && c.attached == some m.id && !s.auraOff c && !z.contains c.id then
        c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.perMods s w m)) acc
      else acc) {} = {} := by
    intro w
    apply List.foldl_stable
    intro c hc
    split
    · apply List.foldl_stable
      intro a ha
      have : a.perMods s w m = {} := by
        cases a <;> first | rfl | exact absurd rfl (((hq w).1 c hc _ ha).1 _)
      rw [this, Mods.add_empty]
    · rfl
  simp only [State.auraPer, hw]
  rfl

/-- 没有 `Flux` 的话，按条件、按张数的持续变化的修正（`State.flux`）是 0 -/
theorem State.flux_nil (s : State) (side : Side) (m : Monster) (hq : s.noPer) {z : List Nat} :
    s.flux side m z = {} := by
  have h1 : ∀ w, (s.player w).spellTraps.foldl (fun (acc : Mods) c =>
      if c.faceUp && !s.auraOff c && !z.contains c.id then
        c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.fluxMods s w c side m)) acc
      else acc) {} = {} := by
    intro w
    apply List.foldl_stable
    intro c hc
    split
    · apply List.foldl_stable
      intro a ha
      have : a.fluxMods s w c side m = {} := by
        cases a <;> first | rfl | exact absurd rfl (((hq w).1 c hc _ ha).2.2 _)
      rw [this, Mods.add_empty]
    · rfl
  have h2 : ∀ w, (s.player w).monsters.foldl (fun (acc : Mods) c =>
      if c.faceUp && !z.contains c.id then
        c.spec.fluxes.foldl (fun (acc : Mods) x => acc.add (x.mods s w (some c) side m)) acc
      else acc) {} = {} := by
    intro w
    apply List.foldl_stable
    intro c hc
    rw [(hq w).2 c hc]
    split <;> rfl
  simp only [State.flux, h1, h2]
  split <;> rfl

theorem State.clashFold_nil (s : State) (hq : s.noPer) (w side : Side) (m o : Monster) (atk weaker : Bool) :
    (s.player w).spellTraps.foldl (fun (acc : Mods) c =>
      if c.faceUp && !s.auraOff c && !(s.deaf side m).contains c.id then
        c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.clashMods w side m o atk weaker)) acc
      else acc) {} = {} := by
  apply List.foldl_stable
  intro c hc
  split
  · apply List.foldl_stable
    intro a ha
    have : a.clashMods w side m o atk weaker = {} := by
      cases a <;> first | rfl | exact absurd rfl (((hq w).1 c hc _ ha).2.1 _)
    rw [this, Mods.add_empty]
  · rfl

/-- 没有 `Aura.clash` 的话，「只在伤害计算时」的修正（`State.clashMods`）是 0 -/
theorem State.clashMods_nil (s : State) (side : Side) (m : Monster) (hq : s.noPer) : s.clashMods side m = {} := by
  unfold State.clashMods
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · simp only [State.clashFold_nil s hq]
        rfl

/-- 里侧表示的怪兽的持续效果（加特姆士、超级流星）不适用 -/
theorem Monster.boostMods_faceDown (c : Monster) (who side : Side) (m : Monster) (h : c.faceUp = false) :
    c.boostMods who side m = {} := by
  simp [Monster.boostMods, h]

/-- 没有这种持续效果的怪兽不改变别的怪兽的攻击力 -/
theorem Monster.boostMods_nil (c : Monster) (who side : Side) (m : Monster) (h : c.spec.boosts = []) :
    c.boostMods who side m = {} := by
  simp [Monster.boostMods, h]

private theorem foldl_map_congr {α β : Type} (l : List α) (g : α → α) (F : β → α → β) (init : β)
    (h : ∀ a ∈ l, ∀ b, F b (g a) = F b a) : (l.map g).foldl F init = l.foldl F init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih _ fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

/-- 改变一只怪兽：它的持续效果（`MonsterSpec.boosts`）对 `m` 的修正不变的话，所有怪兽给 `m` 的修正不变 -/
theorem State.boost_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster)
    (hf : ∀ c ∈ (s.player side).monsters, c.id = id →
      (f c).id = c.id ∧ (f c).boostMods side who m = c.boostMods side who m) {z : List Nat} :
    (s.updateMonster side id f).boost who m z = s.boost who m z := by
  have key : ∀ (l : List Monster), (∀ c ∈ l, c.id = id →
        (f c).id = c.id ∧ (f c).boostMods side who m = c.boostMods side who m) →
      (l.map fun c => if c.id == id then f c else c).foldl
        (fun (acc : Mods) c => if z.contains c.id then acc else acc.add (c.boostMods side who m)) {} =
      l.foldl (fun (acc : Mods) c => if z.contains c.id then acc else acc.add (c.boostMods side who m)) {} := by
    intro l hl
    apply foldl_map_congr
    intro c hc b
    by_cases hid : c.id = id
    · simp only [hid, BEq.rfl, ↓reduceIte, (hl c hc hid).1, (hl c hc hid).2]
    · simp [hid]
  cases side
  · simp only [State.boost, State.updateMonster, State.modifyPlayer, State.player]
    exact congrArg (fun x => Mods.add x _) (key _ hf)
  · simp only [State.boost, State.updateMonster, State.modifyPlayer, State.player]
    exact congrArg (Mods.add _) (key _ hf)

/-- 改变一只不是加特姆士、超级流星这样有持续效果的怪兽，改变之后也不是的话，所有怪兽给别的怪兽的修正不变 -/
theorem State.boost_updateMonster_nil (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster)
    (hb : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.boosts = [] ∧ (f c).spec.boosts = []) {z : List Nat} :
    (s.updateMonster side id f).boost who m z = s.boost who m z := by
  have key : ∀ (l : List Monster), (∀ c ∈ l, c.id = id → c.spec.boosts = [] ∧ (f c).spec.boosts = []) →
      (l.map fun c => if c.id == id then f c else c).foldl
        (fun (acc : Mods) c => if z.contains c.id then acc else acc.add (c.boostMods side who m)) {} =
      l.foldl (fun (acc : Mods) c => if z.contains c.id then acc else acc.add (c.boostMods side who m)) {} := by
    intro l hl
    apply foldl_map_congr
    intro c hc b
    by_cases hid : c.id = id
    · simp [hid, Monster.boostMods_nil _ _ _ _ (hl c hc hid).2, Monster.boostMods_nil _ _ _ _ (hl c hc hid).1,
        Mods.add_empty]
    · simp [hid]
  cases side
  · simp only [State.boost, State.updateMonster, State.modifyPlayer, State.player]
    exact congrArg (fun x => Mods.add x _) (key _ hb)
  · simp only [State.boost, State.updateMonster, State.modifyPlayer, State.player]
    exact congrArg (Mods.add _) (key _ hb)

/-- 破坏之剑士这样「每有 1 张……，攻击力上升」的怪兽以外，这个数值是 0 -/
theorem State.atkPerBonus_none (s : State) (side : Side) (m : Monster) (hm : m.spec.atkPer = none) {z : List Nat} :
    s.atkPerBonus side m z = 0 := by
  simp [State.atkPerBonus, hm]

theorem State.defPerBonus_none (s : State) (side : Side) (m : Monster) (hm : m.spec.atkPer = none) {z : List Nat} :
    s.defPerBonus side m z = 0 := by
  simp [State.defPerBonus, hm]

theorem State.atkPerLoss_none (s : State) (side : Side) (m : Monster) (hm : m.spec.atkPer = none) {z : List Nat} :
    s.atkPerLoss side m z = 0 := by
  simp [State.atkPerLoss, hm]

theorem State.defPerLoss_none (s : State) (side : Side) (m : Monster) (hm : m.spec.atkPer = none) {z : List Nat} :
    s.defPerLoss side m z = 0 := by
  simp [State.defPerLoss, hm]

/-- **破坏之剑士、机械王**：表侧表示的这只怪兽的攻击力是原本的攻击力加上「数的地方里满足条件的卡的数量 × `n`」
（`State.perCount`），再加上别的修正（没有「攻击力变成……」的时候，`Monster.fatk`） -/
theorem State.atkOf_atkPer (s : State) (side : Side) (m : Monster) {p : StatPer}
    (h : m.spec.atkPer = some p) (hf : m.faceUp = true) (hd : p.down = false) (hx : m.fatk = none)
    (hn : p.noAtk = false) (hb : p.base = false) (hz : s.deaf side m = []) :
    s.atkOf side m = m.origAtk + m.atkBonus + p.n * s.perCount side m p + (s.mods side m).atkUp +
      (s.boost side m).atkUp + (s.battleMod side m).atkUp + (s.auraPer m).atkUp + (s.flux side m).atkUp +
        (s.clashMods side m).atkUp -
        ((s.mods side m).atkDown + (s.boost side m).atkDown + (s.battleMod side m).atkDown + m.atkLoss +
          (s.auraPer m).atkDown + (s.flux side m).atkDown + (s.clashMods side m).atkDown) := by
  simp [State.atkOf, State.atkWith, State.atkPerBonus, State.atkPerLoss, h, hf, hd, Monster.startAtk,
    Monster.seenAtk, hx, hn, hb, hz]

/-- **秒杀之暗杀者**：按张数下降的（`StatPer.down`）从攻击力里减去「张数 × `n`」，不加 -/
theorem State.atkOf_atkPer_down (s : State) (side : Side) (m : Monster) {p : StatPer}
    (h : m.spec.atkPer = some p) (hf : m.faceUp = true) (hd : p.down = true) (hx : m.fatk = none)
    (hz : s.deaf side m = []) :
    s.atkOf side m = m.origAtk + m.atkBonus + (s.mods side m).atkUp + (s.boost side m).atkUp +
      (s.battleMod side m).atkUp + (s.auraPer m).atkUp + (s.flux side m).atkUp + (s.clashMods side m).atkUp -
        ((s.mods side m).atkDown + (s.boost side m).atkDown + (s.battleMod side m).atkDown + m.atkLoss +
          p.n * s.perCount side m p + (s.auraPer m).atkDown + (s.flux side m).atkDown +
          (s.clashMods side m).atkDown) := by
  simp [State.atkOf, State.atkWith, State.atkPerBonus, State.atkPerLoss, h, hf, hd, Monster.startAtk,
    Monster.seenAtk, hx, hz]

/-- **破坏之剑士**：数对方场上表侧表示的和对方墓地里的满足条件的卡（墓地里的卡看 `Card.buried`） -/
theorem State.perCount_opp (s : State) (side : Side) (m : Monster) (f : CardFilter) (n : Nat) :
    s.perCount side m { f, n, oppField := true, oppGrave := true } =
      (s.player side.other).monsters.countP (fun x => x.faceUp && f.matches x.seen) +
        (s.player side.other).grave.countP (fun c => f.matches c.buried) := by
  simp [State.perCount, List.countP_map, Function.comp_def]

/-- **白骨夫人**：墓地里的怪兽当作 `graveName` 那个卡名 -/
theorem Card.buried_name (c : Card) (spec : MonsterSpec) (n : String) (h : c.kind = .monster spec)
    (hn : spec.graveName = some n) : c.buried.name = n := by
  simp [Card.buried, h, hn]

/-- 没有写 `graveName` 的怪兽（不是二重怪兽的话）数的时候就是它自己 -/
theorem Card.buried_self (c : Card) (spec : MonsterSpec) (h : c.kind = .monster spec) (hn : spec.graveName = none)
    (hg : spec.gemini = false) : c.buried = c := by
  cases c
  cases h
  simp [Card.buried, Card.lying, hn, hg]

/-- **红莲魔斗士**：二重怪兽在墓地里当作通常怪兽，所以数「自己墓地的通常怪兽」时也算 -/
theorem Card.buried_gemini (c : Card) (spec : MonsterSpec) (h : c.kind = .monster spec) (hg : spec.gemini = true) :
    c.buried.kind = .monster { spec with normal := true } := by
  simp [Card.buried, Card.lying, h, hg]

/-- **完美机械王、机械王-原型（「这张卡以外」）**：这只怪兽自己不算在里面。
它以外的怪兽都不变的话，它变成什么样都不影响张数 -/
theorem State.perCount_other (s : State) (side : Side) (m m' : Monster) (p : StatPer) (ho : p.other = true)
    (hm : p.me = false) (hs : p.sameName = false) (hid : m'.id = m.id) :
    s.perCount side m' p = s.perCount side m p := by
  simp [State.perCount, ho, hm, hs, hid]

/-- **深海之怒、机械王-原型**：守备力也按同样的张数上升 -/
theorem State.defPerBonus_eq (s : State) (side : Side) (m : Monster) {p : StatPer}
    (h : m.spec.atkPer = some p) (hf : m.faceUp = true) (hd : p.dfn = true) (hn : p.noAtk = false)
    (hb : p.base = false) : s.defPerBonus side m = s.atkPerBonus side m := by
  simp [State.defPerBonus, State.atkPerBonus, h, hf, hd, hn, hb]

/-- **秒杀之暗杀者**：守备力也按同样的张数下降 -/
theorem State.defPerLoss_eq (s : State) (side : Side) (m : Monster) {p : StatPer}
    (h : m.spec.atkPer = some p) (hd : p.dfn = true) :
    s.defPerLoss side m = s.atkPerLoss side m := by
  simp [State.defPerLoss, State.atkPerLoss, h, hd]

/-- 没有写条件的话等级没有上限（`levelMax`）：等级上升之后超过 12 的怪兽也满足 -/
@[simp] theorem levelMax_twelve (n : Nat) : levelMax 12 n = true := by simp [levelMax]

/-- 写着上限（不到 12）的话正好是「`k` 以下」 -/
theorem levelMax_eq {k : Nat} (h : k < 12) (n : Nat) : levelMax k n = decide (n ≤ k) := by
  simp [levelMax, Nat.not_le.mpr h]

/-- 什么条件都没有的 `{ sort := .any }`：所有的卡都满足 -/
theorem CardFilter.any_matches (c : Card) : ({ sort := .any } : CardFilter).matches c = true := by
  unfold CardFilter.matches
  cases hk : c.kind with
  | monster spec => simp [CardFilter.monsterOk]
  | spell _ _ _ _ => simp
  | trap _ _ _ _ _ => simp

/-- **姆卡姆卡、秒杀之暗杀者**：数自己的手卡（`f` 是 `{ sort := .any }`：每张都算） -/
theorem State.perCount_hand (s : State) (side : Side) (m : Monster) (n : Nat) (dfn down : Bool) :
    s.perCount side m { f := { sort := .any }, n, myHand := true, dfn, down } = (s.player side).hand.length := by
  simp only [State.perCount, ite_true, ite_false, Bool.false_eq_true, Nat.zero_add, Bool.not_false, Bool.true_or,
    Bool.and_true]
  exact List.countP_eq_length.mpr fun c _ => CardFilter.any_matches c

/-- **新空间侠·火焰甲虫**：数对方的魔法与陷阱区的卡，里侧表示的也数（`faceDown`）；
连锁上对方发动的卡也数（`State.chainCards`：ygopro 里它们在场上） -/
theorem State.perCount_oppSpellTraps (s : State) (side : Side) (m : Monster) (n : Nat) :
    s.perCount side m { f := { sort := .any }, n, oppSpellTraps := true, faceDown := true } =
      (s.player side.other).spellTraps.length + (s.chainCards side.other).length := by
  simp only [State.perCount, ite_true, ite_false, Bool.false_eq_true, Nat.zero_add, Bool.or_true, Bool.true_and,
    Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_and]
  rw [List.countP_eq_length.mpr fun c _ => CardFilter.any_matches c.card,
    List.countP_eq_length.mpr fun c _ => CardFilter.any_matches c]

/-- 连锁上的卡：发动的魔法陷阱卡在 `chain` 上，结算完送去墓地的还记在 `leaving` 里，
整个连锁结算完才清空（没有连锁时是空的） -/
theorem State.chainCards_nil (s : State) (side : Side) (h : s.chain = []) (hl : s.leaving = []) :
    s.chainCards side = [] := by
  simp [State.chainCards, h, hl]

/-- 一环结算完、发动的卡送去墓地之后，这张卡还算在连锁上的卡里（ygopro 里整个连锁结算完才离场） -/
theorem State.chainCards_finishLink (s : State) (l : Link) (c : Card) (h : l.card = some c) (side : Side) :
    (s.finishLink l).chainCards side = s.chainCards side ++ (if l.who == side then [c] else []) := by
  unfold State.finishLink State.chainCards
  rw [h]
  cases l.who <;> cases side <;> simp [State.modifyPlayer, State.addPending]

/-- **龙脉栖息者**：数自己的魔法与陷阱区的表侧表示的卡（`faceDown` 为假：盖放的不算）和连锁上自己发动的卡
（发动中的永续魔法已经表侧表示放在场上了） -/
theorem State.perCount_mySpellTraps (s : State) (side : Side) (m : Monster) (f : CardFilter) (n : Nat) :
    s.perCount side m { f, n, mySpellTraps := true } =
      (s.player side).spellTraps.countP (fun c => c.faceUp && f.matches c.card) +
        (s.chainCards side).countP f.matches := by
  simp [State.perCount]

/-- 没有「只在伤害步骤内」的攻击力变化的怪兽（`MonsterSpec.inBattle = []`），这个修正是 0 -/
theorem State.battleMod_nil (s : State) (side : Side) (m : Monster) (h : m.spec.inBattle = []) :
    s.battleMod side m = {} := by
  unfold State.battleMod
  split <;> simp [h]

/-- 改变一只怪兽：攻击力不变（破坏之剑士这样按场上的怪兽上升攻击力的怪兽，冲刺战士这样「只在伤害步骤内」变化的怪兽，
和改变的是加特姆士、超级流星这样给别的怪兽加减攻击力的怪兽的情况除外；场上有团结之力这样按张数上升的装备卡也除外） -/
theorem State.atkOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) (hm : m.spec.atkPer = none) (hi : m.spec.inBattle = [])
    (hb : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.boosts = [] ∧ (f c).spec.boosts = [])
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false ∧ (f c).spec.noTraps = false)
    (hq : s.noPer) (hx : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.fluxes = []) (he : s.noImmune)
    (hy : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.exempts = [] ∧ (f c).immunes = [])
    (hz : m.immunes = []) :
    (s.updateMonster side id f).atkOf who m = s.atkOf who m := by
  have he' := State.noImmune_updateMonster s side id f he hy
  have hq' : (s.updateMonster side id f).noPer := State.noPer_updateMonster s side id f hq hx
  simp only [State.atkOf, State.atkWith, State.deaf_nil _ _ _ he hz, State.deaf_nil _ _ _ he' hz,
    State.mods_updateMonster _ _ _ _ hn,
    State.boost_updateMonster_nil _ _ _ _ _ _ hb, State.atkPerBonus_none _ _ _ hm, State.atkPerLoss_none _ _ _ hm,
    State.battleMod_nil _ _ _ hi, State.auraPer_nil _ _ hq, State.auraPer_nil _ _ hq', State.clashMods_nil _ _ _ hq,
    State.clashMods_nil _ _ _ hq', State.flux_nil _ _ _ hq, State.flux_nil _ _ _ hq']

theorem State.defOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster) (hm : m.spec.atkPer = none) (hi : m.spec.inBattle = [])
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false ∧ (f c).spec.noTraps = false)
    (hq : s.noPer) (hx : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.fluxes = []) (he : s.noImmune)
    (hy : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.exempts = [] ∧ (f c).immunes = [])
    (hz : m.immunes = []) :
    (s.updateMonster side id f).defOf who m = s.defOf who m := by
  have he' := State.noImmune_updateMonster s side id f he hy
  have hq' : (s.updateMonster side id f).noPer := State.noPer_updateMonster s side id f hq hx
  simp only [State.defOf, State.deaf_nil _ _ _ he hz, State.deaf_nil _ _ _ he' hz,
    State.mods_updateMonster _ _ _ _ hn, State.defPerBonus_none _ _ _ hm,
    State.defPerLoss_none _ _ _ hm, State.battleMod_nil _ _ _ hi, State.auraPer_nil _ _ hq, State.auraPer_nil _ _ hq',
    State.clashMods_nil _ _ _ hq, State.clashMods_nil _ _ _ hq', State.flux_nil _ _ _ hq, State.flux_nil _ _ _ hq']

theorem State.piercingOf_updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (who : Side) (m : Monster)
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false ∧ (f c).spec.noTraps = false)
    (he : s.noImmune)
    (hy : ∀ c ∈ (s.player side).monsters, c.id = id → (f c).spec.exempts = [] ∧ (f c).immunes = [])
    (hz : m.immunes = []) :
    (s.updateMonster side id f).piercingOf who m = s.piercingOf who m := by
  simp only [State.piercingOf, State.mods_updateMonster _ _ _ _ hn, State.deaf_nil _ _ _ he hz,
    State.deaf_nil _ _ _ (State.noImmune_updateMonster s side id f he hy) hz]

/-- 翻开怪兽：要么什么都没变（没有这只怪兽），要么改变它的表示形式，可能再加上诱发的反转效果 -/
theorem State.flipTo_induct (P : State → Prop) (s : State) (side : Side) (id : Nat) (pos : Position) (h0 : P s)
    (h1 : P (s.updateMonster side id fun m => { m with pos }))
    (h2 : ∀ ps, P ((s.updateMonster side id fun m => { m with pos }).addPending ps)) :
    P (s.flipTo side id pos) := by
  unfold State.flipTo
  split
  · dsimp only
    split
    · exact h2 _
    · exact h1
  · exact h0

theorem State.flipTo_opp (s : State) (side : Side) (id : Nat) (pos : Position) :
    (s.flipTo side id pos).opp.lp = s.opp.lp ∧
      (s.flipTo side id pos).opp.battleSafe = s.opp.battleSafe ∧
      (s.flipTo side id pos).opp.battleProtected = s.opp.battleProtected ∧
      (s.flipTo side id pos).opp.monsters.length = s.opp.monsters.length ∧
      (s.flipTo side id pos).me.lp = s.me.lp ∧
      (s.flipTo side id pos).me.battleSafe = s.me.battleSafe := by
  have h := State.updateMonster_opp s side id (fun m => { m with pos })
  exact State.flipTo_induct (fun t => t.opp.lp = s.opp.lp ∧ t.opp.battleSafe = s.opp.battleSafe ∧
      t.opp.battleProtected = s.opp.battleProtected ∧ t.opp.monsters.length = s.opp.monsters.length ∧
      t.me.lp = s.me.lp ∧ t.me.battleSafe = s.me.battleSafe) s side id pos
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h (fun _ => h)

/-- 翻开怪兽不改变魔法与陷阱区：没有 `Aura.per` 的话翻开之后也没有 -/
theorem State.noPer_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (hq : s.noPer) :
    (s.flipTo side id pos).noPer := by
  have h : (s.updateMonster side id fun m => { m with pos }).noPer :=
    State.noPer_updateMonster s side id _ hq fun c hc _ => (hq side).2 c hc
  exact State.flipTo_induct State.noPer s side id pos hq h
    (fun _ => State.noPer_congr (fun w => by cases w <;> rfl) (fun w => by cases w with
      | mine => exact (h .mine).2
      | opp => exact (h .opp).2) h)

/-- 翻开怪兽之后还是没有「不受……的效果影响」 -/
theorem State.noImmune_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (hq : s.noImmune) :
    (s.flipTo side id pos).noImmune := by
  have h : (s.updateMonster side id fun m => { m with pos }).noImmune :=
    State.noImmune_updateMonster s side id _ hq fun c hc _ => (hq side).2 c hc
  exact State.flipTo_induct State.noImmune s side id pos hq h
    (fun _ => State.noImmune_congr (fun w => by cases w <;> rfl) (fun w => by cases w with
      | mine => exact (h .mine).2
      | opp => exact (h .opp).2) h)

/-- 翻开的不是人造人-念力震慑者的话，魔法陷阱卡的持续效果的修正不变 -/
theorem State.mods_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side) (m : Monster)
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false) {z : List Nat} :
    (s.flipTo side id pos).mods who m z = s.mods who m z := by
  have h := State.mods_updateMonster s side id (fun m => { m with pos })
    (fun c hc hid => ⟨hn c hc hid, hn c hc hid⟩) who m (z := z)
  exact State.flipTo_induct (fun t => t.mods who m z = s.mods who m z) s side id pos rfl h
    (fun ps => (State.mods_addPending _ ps who m).trans h)

/-- 翻开怪兽：翻开的不是加特姆士、超级流星这样有持续效果的怪兽的话，所有怪兽给别的怪兽的修正不变 -/
theorem State.boost_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side) (m : Monster)
    (hb : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.boosts = []) {z : List Nat} :
    (s.flipTo side id pos).boost who m z = s.boost who m z := by
  have h := State.boost_updateMonster_nil s side id (fun m => { m with pos }) who m
    (fun c hc hid => ⟨hb c hc hid, hb c hc hid⟩) (z := z)
  exact State.flipTo_induct (fun t => t.boost who m z = s.boost who m z) s side id pos rfl h
    (fun _ => h)

/-- 翻开怪兽：攻击力不变（破坏之剑士这样按场上的怪兽上升攻击力的怪兽除外：翻开的是龙族怪兽的话，它的攻击力上升；
翻开的是超级流星的话，光属性的怪兽的攻击力上升；翻开的是人造人-念力震慑者的话，陷阱卡给的修正没有了；
月之女战士这样和光属性的怪兽战斗时上升的怪兽也除外；场上有团结之力这样按张数上升的装备卡也除外） -/
theorem State.atkOf_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side) (m : Monster)
    (hm : m.spec.atkPer = none) (hi : m.spec.inBattle = [])
    (hb : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.boosts = [] ∧ c.spec.noTraps = false)
    (hq : s.noPer) (he : s.noImmune) (hz : m.immunes = []) :
    (s.flipTo side id pos).atkOf who m = s.atkOf who m := by
  simp only [State.atkOf, State.atkWith, State.deaf_nil _ _ _ he hz,
    State.deaf_nil _ _ _ (State.noImmune_flipTo s side id pos he) hz,
    State.mods_flipTo _ _ _ _ _ _ fun c hc hid => (hb c hc hid).2,
    State.boost_flipTo _ _ _ _ _ _ fun c hc hid => (hb c hc hid).1, State.atkPerBonus_none _ _ _ hm,
    State.atkPerLoss_none _ _ _ hm, State.battleMod_nil _ _ _ hi, State.auraPer_nil _ _ hq,
    State.auraPer_nil _ _ (State.noPer_flipTo s side id pos hq), State.clashMods_nil _ _ _ hq,
    State.clashMods_nil _ _ _ (State.noPer_flipTo s side id pos hq), State.flux_nil _ _ _ hq,
    State.flux_nil _ _ _ (State.noPer_flipTo s side id pos hq)]

theorem State.defOf_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side) (m : Monster)
    (hm : m.spec.atkPer = none) (hi : m.spec.inBattle = [])
    (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false)
    (hq : s.noPer) (he : s.noImmune) (hz : m.immunes = []) :
    (s.flipTo side id pos).defOf who m = s.defOf who m := by
  simp only [State.defOf, State.deaf_nil _ _ _ he hz,
    State.deaf_nil _ _ _ (State.noImmune_flipTo s side id pos he) hz, State.mods_flipTo _ _ _ _ _ _ hn,
    State.defPerBonus_none _ _ _ hm,
    State.defPerLoss_none _ _ _ hm, State.battleMod_nil _ _ _ hi, State.auraPer_nil _ _ hq,
    State.auraPer_nil _ _ (State.noPer_flipTo s side id pos hq), State.clashMods_nil _ _ _ hq,
    State.clashMods_nil _ _ _ (State.noPer_flipTo s side id pos hq), State.flux_nil _ _ _ hq,
    State.flux_nil _ _ _ (State.noPer_flipTo s side id pos hq)]

theorem State.battleAtk_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (b : Attack) (a : Monster)
    (ha : a.spec.atkPer = none) (hi : a.spec.inBattle = [])
    (hb : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.boosts = [] ∧ c.spec.noTraps = false)
    (hq : s.noPer) (he : s.noImmune) (hz : a.immunes = []) :
    (s.flipTo side id pos).battleAtk b a = s.battleAtk b a := by
  simp only [State.battleAtk, State.atkOf_flipTo _ _ _ _ _ _ ha hi hb hq he hz]

theorem State.piercingOf_flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side)
    (m : Monster) (hn : ∀ c ∈ (s.player side).monsters, c.id = id → c.spec.noTraps = false) (he : s.noImmune)
    (hz : m.immunes = []) : (s.flipTo side id pos).piercingOf who m = s.piercingOf who m := by
  simp only [State.piercingOf, State.mods_flipTo _ _ _ _ _ _ hn, State.deaf_nil _ _ _ he hz,
    State.deaf_nil _ _ _ (State.noImmune_flipTo s side id pos he) hz]

/-- **朱罗纪原角龙**：`faceDown` 为真时场上里侧表示的怪兽也数 -/
theorem State.perCount_faceDown (s : State) (side : Side) (m : Monster) (f : CardFilter) (n : Nat) :
    s.perCount side m { f, n, oppField := true, faceDown := true } =
      (s.player side.other).monsters.countP (fun x => f.matches x.seen) := by
  simp [State.perCount]

/-- **弱体化之假面「以攻击的怪兽为对象」**：没有进行中的战斗的话不能发动 -/
theorem State.refFor_pump_noBattle (s : State) (who : Side) (p : Pump) (t : Option Target)
    (ha : p.attacking = true) (hb : s.battle = none) : s.refFor who (.pump p) t = none := by
  rcases t with _ | ⟨side, i⟩ | _ | _ | _ | _ | _ | _ <;> simp only [State.refFor]
  split <;> simp [ha, hb]

private theorem map_update_faceDown (l : List Monster) (id : Nat) (g : Monster → Monster)
    (hl : ∀ m ∈ l, m.id = id → m.faceUp = false) (hg : ∀ m, m.faceUp = false → g m = m) :
    l.map (fun m => if m.id == id then g m else m) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons]
    rw [ih fun m hm => hl m (List.mem_cons_of_mem _ hm)]
    by_cases h : a.id = id
    · simp [h, hg a (hl a (List.mem_cons_self ..) h)]
    · simp [h]

/-- **结算时对象还要表侧表示**（突进、弱体化之假面……）：对象的怪兽已经变成里侧表示的话，攻击力·守备力不变化
（奇异三叶草的脚本只看 `IsRelateToEffect`，里侧表示的对象也可以攻击 2 次，见 `State.resolve_pump_twice`；
「其他怪兽不能攻击宣言」（`Pump.solo`）照样记下，见 `State.resolve_pump_solo`） -/
theorem State.resolve_pump_faceDown (s : State) (who : Side) (p : Pump) (id : Nat) (hs : p.solo = false)
    (ht : p.twice = false) (h : ∀ m ∈ s.me.monsters ++ s.opp.monsters, m.id = id → m.faceUp = false) :
    s.resolve who (.pump p) (some (.monster id)) = s := by
  have hg : ∀ m : Monster, m.faceUp = false →
      (if m.faceUp then
        Monster.exempted who p.immune <| Monster.negateIf p.negate <|
          if p.up then
            { m with atkBonus := m.atkBonus + s.pumpBy who p,
                     defBonus := m.defBonus + (if p.dfn then s.pumpBy who p else 0), twice := m.twice || p.twice }
          else
            { m with atkLoss := m.atkLoss + s.pumpBy who p,
                     defLoss := m.defLoss + (if p.dfn then s.pumpBy who p else 0), twice := m.twice || p.twice }
      else if p.twice && !p.anyTime then { m with twice := true } else m) = m := by
    intro m hm; simp [hm, ht]
  have h1 := map_update_faceDown s.me.monsters id _ (fun m hm => h m (List.mem_append_left _ hm)) hg
  have h2 := map_update_faceDown s.opp.monsters id _ (fun m hm => h m (List.mem_append_right _ hm)) hg
  cases who <;>
    simp only [State.resolve, State.updateMonster, State.modifyPlayer, hs, Bool.false_eq_true, ↓reduceIte] <;>
    rw [h1, h2]

theorem State.hurt_opp (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).opp.battleSafe = s.opp.battleSafe ∧
      (s.hurt side b n).opp.battleProtected = s.opp.battleProtected ∧
      (s.hurt side b n).opp.monsters = s.opp.monsters ∧
      (s.hurt side b n).me.battleSafe = s.me.battleSafe := by
  unfold State.hurt
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · cases side <;> simp [State.modifyPlayer, Player.damage, Player.battleSafe]

theorem State.hurt_mine_opp (s : State) (b : Attack) (n : Nat) : (s.hurt .mine b n).opp = s.opp := by
  unfold State.hurt
  split <;> rfl

theorem State.hurt_opp_me (s : State) (b : Attack) (n : Nat) : (s.hurt .opp b n).me = s.me := by
  unfold State.hurt
  split <;> rfl

/-- 给与战斗伤害的怪兽的效果诱发（`State.dealing`）只改变待处理的效果 -/
theorem State.dealing_player (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat) :
    (s.dealing side id d n).me.lp = s.me.lp ∧ (s.dealing side id d n).opp.lp = s.opp.lp ∧
      (s.dealing side id d n).player side.other = s.player side.other ∧
      ((s.dealing side id d n).player side).monsters.length = (s.player side).monsters.length := by
  unfold State.dealing
  split
  · dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases side <;> simp [State.addPending, State.player, Side.other]
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem State.hurtBy_opp_lp' (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy side b n id d).opp.lp = (s.hurt side b n).opp.lp := by
  unfold State.hurtBy
  dsimp only
  split
  · exact (State.dealing_player _ _ _ _ _).2.1
  · rfl

theorem State.hurtBy_me_lp' (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy side b n id d).me.lp = (s.hurt side b n).me.lp := by
  unfold State.hurtBy
  dsimp only
  split
  · exact (State.dealing_player _ _ _ _ _).1
  · rfl

/-- 自己受到战斗伤害时，诱发的是对方的怪兽的效果：自己这一方不变 -/
theorem State.hurtBy_mine_me (s : State) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy .mine b n id d).me = (s.hurt .mine b n).me := by
  unfold State.hurtBy
  dsimp only
  split
  · exact (State.dealing_player _ .opp _ _ _).2.2.1
  · rfl

/-- 对方受到战斗伤害时，诱发的是自己的怪兽的效果：对方这一方不变 -/
theorem State.hurtBy_opp_opp (s : State) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy .opp b n id d).opp = (s.hurt .opp b n).opp := by
  unfold State.hurtBy
  dsimp only
  split
  · exact (State.dealing_player _ .mine _ _ _).2.2.1
  · rfl

theorem State.hurtBy_oppMonsters_length (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy side b n id d).opp.monsters.length = (s.hurt side b n).opp.monsters.length := by
  unfold State.hurtBy
  dsimp only
  split
  · cases side
    · exact (State.dealing_player _ .opp _ _ _).2.2.2
    · exact congrArg (fun p => p.monsters.length) (State.dealing_player _ .mine _ _ _).2.2.1
  · rfl

/-- **栗子球「自己受到战斗伤害的伤害计算时」**：这次战斗自己不会受到战斗伤害的话（攻击的是守备表示的怪兽、
攻击力不比自己的怪兽高……），不能发动 -/
theorem State.refFor_noBattleDamage {s : State} {who : Side} (h : s.takesBattleDamage who = false)
    (t : Option Target) : s.refFor who .noBattleDamage t = none := by
  cases t <;> simp [State.refFor, h]

/-- 对方受到的战斗伤害：这次战斗不受伤害（栗子球）或者对方这回合不受战斗伤害（`Player.battleSafe`：和睦的使者、
羽翼栗子球、冥王结界波）的话是 0 -/
theorem State.hurt_opp_lp (s : State) (b : Attack) (n : Nat) :
    (s.hurt .opp b n).opp.lp = if b.noDamage || s.opp.battleSafe then s.opp.lp else s.opp.lp - n := by
  cases h1 : b.noDamage <;> cases h2 : s.opp.battleSafe <;>
    simp [State.hurt, State.player, State.modifyPlayer, Player.damage, h1, h2]

theorem State.hurt_mine_lp (s : State) (b : Attack) (n : Nat) :
    (s.hurt .mine b n).me.lp = if s.me.battleSafe then s.me.lp else s.me.lp - n := by
  cases h2 : s.me.battleSafe <;>
    simp [State.hurt, State.player, State.modifyPlayer, Player.damage, h2]

/-- 伤害计算时攻击的怪兽的攻击力：通常是 `State.atkOf`（原本的攻击力加上突进、装备卡、场地魔法这些修正） -/
theorem State.battleAtk_eq (s : State) (b : Attack) (a : Monster) (hz : b.zeroAtk = none) :
    s.battleAtk b a = s.atkOf .mine a := by
  simp [State.battleAtk, hz]

/-- 两只怪兽都没有改变战斗伤害的效果的话，受到的就是算出来的差值（`Monster.takes`） -/
theorem Monster.takes_full (d m : Monster) (n : Nat) (hd : d.spec.noBattleDamage = false)
    (hw : d.wards.any (·.calm) = false) (ht : d.spec.halfTakes = false) (hm : m.spec.halfDeals = false) :
    d.takes m n = n := by
  simp only [Monster.takes, Monster.battleDamage, Monster.deals, hd, hw, ht, hm, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]

/-- **雷帝神**：它给与对方怪兽的控制者的战斗伤害变成一半（小数舍去） -/
theorem Monster.takes_halfDeals (d m : Monster) (n : Nat) (hd : d.spec.noBattleDamage = false)
    (hw : d.wards.any (·.calm) = false) (hm : m.spec.halfDeals = true) : d.takes m n = n / 2 := by
  simp only [Monster.takes, Monster.battleDamage, Monster.deals, hd, hw, hm, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  split <;> rfl

/-- **光子法阵师**：它进行的战斗中自己受到的战斗伤害变成一半（小数舍去），对方的怪兽是雷帝神也只算一次一半 -/
theorem Monster.takes_halfTakes (d m : Monster) (n : Nat) (hd : d.spec.noBattleDamage = false)
    (hw : d.wards.any (·.calm) = false) (ht : d.spec.halfTakes = true) : d.takes m n = n / 2 := by
  simp only [Monster.takes, Monster.battleDamage, hd, hw, ht, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- 没有灵魂障壁这样的效果（`State.calmed`）的话，战斗给与的伤害不变 -/
theorem State.soaks_full (s : State) (side : Side) (n : Nat) (h : s.calmed side = false) : s.soaks side n = n := by
  simp [State.soaks, h]

/-- **灵魂障壁**：伤害计算的时候自己场上有怪兽的话，自己受到的战斗伤害是 0 -/
theorem State.soaks_calmed (s : State) (side : Side) (n : Nat) (h : s.calmed side = true) : s.soaks side n = 0 := by
  simp [State.soaks, h]

theorem State.soaks_zero (s : State) (side : Side) : s.soaks side 0 = 0 := by simp [State.soaks]

/-- 改变战斗伤害的效果不会让伤害变多 -/
theorem Monster.takes_le (d m : Monster) (n : Nat) : d.takes m n ≤ n := by
  simp only [Monster.takes, Monster.battleDamage, Monster.deals]
  repeat' split
  all_goals omega

/-- **攻击表示之间的战斗**：攻击力高的一方破坏对方的怪兽，差值是对方受到的战斗伤害（`Monster.takes`：没有改变战斗伤害的
效果的话就是差值，`Monster.takes_full`；灵魂障壁见 `State.soaks`）。
攻击的怪兽的攻击力是伤害计算时的数值 `State.battleAtk`（见 `State.battleAtk_eq`；雷魔神-桑迦的效果让它变成 0）。 -/
theorem State.fight_attack (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hlt : s.atkOf .opp d < s.battleAtk b a) (hb : b.noDamage = false)
    (hn : s.opp.battleSafe = false) :
    (s.fight b a d).opp.lp = s.opp.lp - s.soaks .opp (d.takes a (s.battleAtk b a - s.atkOf .opp d)) := by
  simp [State.fight, hpos, hlt, State.hurtBy_opp_lp', State.hurt_opp_lp, State.battleDestroy_opp, hb, hn]

/-- **攻击表示之间的战斗（被反杀）**：攻击的怪兽攻击力低的话，自己的怪兽被破坏，差值是自己受到的战斗伤害 -/
theorem State.fight_attack_lose (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hlt : s.battleAtk b a < s.atkOf .opp d) (hn : s.me.battleSafe = false) :
    (s.fight b a d).me.lp = s.me.lp - s.soaks .mine (a.takes d (s.atkOf .opp d - s.battleAtk b a)) := by
  have hnot : ¬ s.atkOf .opp d < s.battleAtk b a := by omega
  simp [State.fight, hpos, hlt, hnot, State.hurtBy_me_lp', State.hurt_mine_lp, State.battleDestroy_me, hn]

/-- **攻击守备表示的怪兽**：没有贯穿（自己的能力或者装备卡给的）的话，不管胜负都不给对方造成战斗伤害
（这里要求被攻击的怪兽不是人造人-念力震慑者：翻开它会改变陷阱卡给的修正） -/
theorem State.fight_defense_no_damage (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hp : s.piercingOf .mine a = false) (hj : ∀ c ∈ s.opp.monsters, c.id = d.id → c.spec.noTraps = false)
    (he : s.noImmune) (hz : a.immunes = []) :
    (s.fight b a d).opp.lp = s.opp.lp := by
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp only [State.fight, hd, State.piercingOf_flipTo s .opp d.id _ _ _ hj he hz, hp]
    split
    · simp [State.battleDestroy_opp, State.flipTo_opp]
    · split
      · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, (State.flipTo_opp ..).1]
      · exact (State.flipTo_opp ..).1

/-- **贯穿**：攻击力超过守备力的部分作为战斗伤害。守备力是里侧的怪兽翻开之后的数值。
（攻击的怪兽是破坏之剑士这样按场上的怪兽上升攻击力的怪兽的话，翻开的怪兽也算进去，所以这里不算它；
被攻击的怪兽是机械王-原型这样的怪兽，或者是超级流星这样翻开之后改变别的怪兽的攻击力的怪兽、
人造人-念力震慑者这样翻开之后让陷阱卡的效果无效的怪兽的话，也不算；
有「只在伤害步骤内」的变化的怪兽也不算；灵魂障壁看翻开之后的局面） -/
theorem State.fight_piercing (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hp : s.piercingOf .mine a = true) (hlt : s.defOf .opp { d with pos := .defense } < s.battleAtk b a)
    (hb : b.noDamage = false) (hn : s.opp.battleSafe = false) (ha : a.spec.atkPer = none)
    (hd' : d.spec.atkPer = none)
    (hc : ∀ c ∈ s.opp.monsters, c.id = d.id → c.spec.boosts = [] ∧ c.spec.noTraps = false)
    (hai : a.spec.inBattle = []) (hdi : d.spec.inBattle = []) (hq : s.noPer) (he : s.noImmune) (hz : a.immunes = [])
    (hz' : d.immunes = []) :
    (s.fight b a d).opp.lp =
      s.opp.lp - (s.flipTo .opp d.id .defense).soaks .opp
        (d.takes a (s.battleAtk b a - s.defOf .opp { d with pos := .defense })) := by
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp [State.fight, hd, hlt, hp, State.battleAtk_flipTo s .opp d.id .defense b a ha hai hc hq he hz,
      State.defOf_flipTo s .opp d.id .defense .opp { d with pos := .defense } hd' hdi (fun c h1 h2 => (hc c h1 h2).2)
        hq he hz',
      State.piercingOf_flipTo s .opp d.id _ _ _ (fun c h1 h2 => (hc c h1 h2).2) he hz, State.hurtBy_opp_lp',
      State.hurt_opp_lp, State.battleDestroy_opp, State.flipTo_opp, hb, hn]

/-- **反弹伤害**：攻击力低于对方守备力时，差值是自己受到的战斗伤害（破坏之剑士这样的怪兽同上） -/
theorem State.fight_rebound (s : State) (b : Attack) (a d : Monster) (hpos : d.pos ≠ .attack)
    (hlt : s.battleAtk b a < s.defOf .opp { d with pos := .defense }) (hn : s.me.battleSafe = false)
    (ha : a.spec.atkPer = none) (hd' : d.spec.atkPer = none)
    (hc : ∀ c ∈ s.opp.monsters, c.id = d.id → c.spec.boosts = [] ∧ c.spec.noTraps = false)
    (hai : a.spec.inBattle = []) (hdi : d.spec.inBattle = []) (hq : s.noPer) (he : s.noImmune) (hz : a.immunes = [])
    (hz' : d.immunes = []) :
    (s.fight b a d).me.lp = s.me.lp - (s.flipTo .opp d.id .defense).soaks .mine
      (a.takes d (s.defOf .opp { d with pos := .defense } - s.battleAtk b a)) := by
  have hnot : ¬ s.defOf .opp { d with pos := .defense } < s.battleAtk b a := by omega
  cases hd : d.pos with
  | attack => exact absurd hd hpos
  | _ =>
    simp [State.fight, hd, hlt, hnot, State.battleAtk_flipTo s .opp d.id .defense b a ha hai hc hq he hz,
      State.defOf_flipTo s .opp d.id .defense .opp { d with pos := .defense } hd' hdi (fun c h1 h2 => (hc c h1 h2).2)
        hq he hz',
      State.hurtBy_me_lp', State.hurt_mine_lp, State.flipTo_opp, hn]

/-- **栗子球、和睦的使者（不受伤害）**：这次战斗不受伤害，或者对方这回合不受战斗伤害的话，
伤害计算不改变对方的基本分 -/
theorem State.damageCalc_no_damage (s : State) (b : Attack)
    (h : b.noDamage = true ∨ s.opp.battleSafe = true) : (s.damageCalc b).opp.lp = s.opp.lp := by
  have hc : ∀ t : State, t.opp.battleSafe = s.opp.battleSafe →
      (b.noDamage || t.opp.battleSafe) = true := by
    intro t ht
    rcases h with h | h <;> simp [h, ht]
  unfold State.damageCalc
  split
  · split
    · rw [State.hurtBy_opp_lp', State.hurt_opp_lp, ite_eq_left (hc s rfl)]
    · split
      · unfold State.fight
        split <;> dsimp only
        · split
          · rw [State.hurtBy_opp_lp', State.hurt_opp_lp, State.destroying_opp, ite_eq_left (hc _ (State.battleDestroy_opp ..).2.1),
              (State.battleDestroy_opp ..).1]
          · split
            · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, State.destroying_opp, (State.battleDestroy_opp ..).1]
            · split
              · rfl
              · rw [State.destroying_opp, State.destroying_opp, (State.battleDestroy_opp ..).1,
                  (State.battleDestroy_opp ..).1]
        · split
          · split
            · rw [State.hurtBy_opp_lp', State.hurt_opp_lp, State.destroying_opp, ite_eq_left (hc _ (by
                rw [(State.battleDestroy_opp ..).2.1, (State.flipTo_opp ..).2.1])),
                (State.battleDestroy_opp ..).1, (State.flipTo_opp ..).1]
            · rw [State.destroying_opp, (State.battleDestroy_opp ..).1, (State.flipTo_opp ..).1]
          · split
            · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, (State.flipTo_opp ..).1]
            · exact (State.flipTo_opp ..).1
      · rfl
  · rfl

/-! ## 不会被战斗破坏、不受战斗伤害的怪兽 -/

/-- **不会被战斗破坏**：怪兽自己或者场上的怪兽的效果让它这次不会被战斗破坏的话（`State.battleGuard` 是 `some false`），
战斗破坏什么也不改变 -/
theorem State.battleDestroy_guarded (s : State) (side : Side) (id foe : Nat) (m : Monster)
    (hm : (s.player side).monster? id = some m) (hg : s.battleGuard side m foe = some false) :
    s.battleDestroy side id foe = s := by
  simp [State.battleDestroy, hm, hg]

/-- **每回合 n 次不会被战斗破坏**（旋翼机人、盾翼怪鸟）：用掉 1 次的话，这只怪兽留在场上，只是用过的次数加 1。
（和睦的使者保护着的话不用次数：`State.battleDestroy` 先看它） -/
theorem State.battleDestroy_count (s : State) (side : Side) (id foe : Nat) (m : Monster)
    (hm : (s.player side).monster? id = some m) (hg : s.battleGuard side m foe = some true)
    (hp : s.protects side id = false) :
    s.battleDestroy side id foe = s.updateMonster side id fun m => { m with proofUsed := m.proofUsed + 1 } := by
  simp [State.battleDestroy, hm, hg, hp]

/-- **亚马逊女王、武神器-足**：场上的怪兽的持续效果保护着的怪兽不会被战斗破坏，也不用掉自己的次数 -/
theorem State.battleGuard_shielded (s : State) (side : Side) (m : Monster) (foe : Nat)
    (h : s.shielded side m = true) : s.battleGuard side m foe = some false := by
  simp [State.battleGuard, h]

/-- **翻弄敌人的精灵剑士、小走鹃**：只在和攻击力 `minAtk` 以上的怪兽战斗时不会被战斗破坏；
对方怪兽的攻击力不到的话（又没有别的怪兽保护），照样被破坏 -/
theorem State.battleGuard_weak_foe (s : State) (side : Side) (m : Monster) (foe : Nat) (p : BattleProof)
    (hs : s.shielded side m = false) (hp : m.spec.battleProof = some p) (hlt : foe < p.minAtk.getD 0) :
    s.battleGuard side m foe = none := by
  have h : p.holds s side m foe = false := by
    have : ¬ p.minAtk.getD 0 ≤ foe := by omega
    simp [BattleProof.holds, this]
  simp [State.battleGuard, hs, hp, h]

/-- **旋翼机人、盾翼怪鸟**：这回合的次数用完了的话（又没有别的怪兽保护），照样被破坏 -/
theorem State.battleGuard_used_up (s : State) (side : Side) (m : Monster) (foe n : Nat) (p : BattleProof)
    (hs : s.shielded side m = false) (hp : m.spec.battleProof = some p) (ht : p.times = some n)
    (hn : n ≤ m.proofUsed) : s.battleGuard side m foe = none := by
  have : ¬ m.proofUsed < n := by omega
  simp [State.battleGuard, hs, hp, ht, this]

/-- **隆隆隆石人、再生僵尸**：效果只在这个表示形式时适用；表示形式不对的话（又没有别的怪兽保护），照样被破坏 -/
theorem State.battleGuard_wrong_pos (s : State) (side : Side) (m : Monster) (foe : Nat) (p : BattleProof)
    (q : Position) (hs : s.shielded side m = false) (hp : m.spec.battleProof = some p) (hq : p.pos = some q)
    (hne : m.pos ≠ q) : s.battleGuard side m foe = none := by
  have h : p.holds s side m foe = false := by simp [BattleProof.holds, hq, hne]
  simp [State.battleGuard, hs, hp, h]

/-- **重型战士、亚马逊格斗战士（被攻击时）**：被攻击的怪兽有「这张卡进行的战斗中自己不受战斗伤害」的效果的话，
不管胜负、有没有贯穿，伤害计算都不改变对方的基本分 -/
theorem State.fight_noBattleDamage_opp (s : State) (b : Attack) (a d : Monster) (hd : d.spec.noBattleDamage = true) :
    (s.fight b a d).opp.lp = s.opp.lp := by
  have h0 : ∀ n, d.takes a n = 0 := fun n => by simp [Monster.takes, Monster.battleDamage, hd]
  unfold State.fight
  split <;> dsimp only
  · split
    · rw [h0, State.soaks_zero, State.hurtBy_opp_lp', State.hurt_opp_lp, State.destroying_opp,
        (State.battleDestroy_opp ..).1]
      simp
    · split
      · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, State.destroying_opp, (State.battleDestroy_opp ..).1]
      · split
        · rfl
        · rw [State.destroying_opp, State.destroying_opp, (State.battleDestroy_opp ..).1,
            (State.battleDestroy_opp ..).1]
  · split
    · split
      · rw [h0, State.soaks_zero, State.hurtBy_opp_lp', State.hurt_opp_lp, State.destroying_opp,
          (State.battleDestroy_opp ..).1, (State.flipTo_opp ..).1]
        simp
      · rw [State.destroying_opp, (State.battleDestroy_opp ..).1, (State.flipTo_opp ..).1]
    · split
      · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, (State.flipTo_opp ..).1]
      · exact (State.flipTo_opp ..).1

/-- **重型战士、亚马逊格斗战士（攻击时）**：攻击的怪兽有这个效果的话，被反杀、攻击守备力高的怪兽也不受战斗伤害 -/
theorem State.fight_noBattleDamage_me (s : State) (b : Attack) (a d : Monster) (ha : a.spec.noBattleDamage = true) :
    (s.fight b a d).me.lp = s.me.lp := by
  have h0 : ∀ n, a.takes d n = 0 := fun n => by simp [Monster.takes, Monster.battleDamage, ha]
  unfold State.fight
  split <;> dsimp only
  · split
    · rw [State.hurtBy_me_lp', State.hurt_opp_me, State.destroying_me, (State.battleDestroy_me ..).1]
    · split
      · rw [h0, State.soaks_zero, State.hurtBy_me_lp', State.hurt_mine_lp, State.destroying_me,
          (State.battleDestroy_me ..).1]
        simp
      · split
        · rfl
        · rw [State.destroying_me, State.destroying_me, (State.battleDestroy_me ..).1,
            (State.battleDestroy_me ..).1]
  · split
    · split
      · rw [State.hurtBy_me_lp', State.hurt_opp_me, State.destroying_me, (State.battleDestroy_me ..).1, (State.flipTo_opp ..).2.2.2.2.1]
      · rw [State.destroying_me, (State.battleDestroy_me ..).1, (State.flipTo_opp ..).2.2.2.2.1]
    · split
      · rw [h0, State.soaks_zero, State.hurtBy_me_lp', State.hurt_mine_lp, (State.flipTo_opp ..).2.2.2.2.1]
        simp
      · exact (State.flipTo_opp ..).2.2.2.2.1

/-! ## 战斗破坏对方怪兽时 -/

theorem State.hurt_pending (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).pending = s.pending := by
  unfold State.hurt
  split
  · rfl
  · cases side <;> rfl

theorem State.hurt_other (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).player side.other = s.player side.other := by
  unfold State.hurt
  split
  · rfl
  · cases side <;> rfl

/-- 给与战斗伤害的怪兽没有「这张卡给与对方战斗伤害时」的效果的话，受到战斗伤害不诱发效果 -/
theorem State.hurtBy_pending_none (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) (m : Monster)
    (hm : (s.player side.other).monster? id = some m) (hw : m.fires side.other (.battleDamage d) = []) :
    (s.hurtBy side b n id d).pending = s.pending := by
  unfold State.hurtBy
  dsimp only
  split
  · unfold State.dealing
    rw [State.hurt_other, hm]
    simp [hw, State.hurt_pending]
  · exact State.hurt_pending _ _ _ _

/-- 真的被战斗破坏的话（`State.battleKills`），那只怪兽不在场上了 -/
theorem State.battleDestroy_kills (s : State) (side : Side) (id foe : Nat) (h : s.battleKills side id foe = true) :
    ((s.battleDestroy side id foe).player side).monster? id = none := by
  unfold State.battleKills at h
  cases hp : s.protects side id with
  | true => simp [hp] at h
  | false =>
    cases hm : (s.player side).monster? id with
    | none => simp [hp, hm] at h
    | some m =>
      simp only [hp, hm, Bool.not_false, Bool.true_and, Option.isNone_iff_eq_none] at h
      unfold State.battleDestroy
      simp only [hp, hm, Option.bind_some, h, Bool.false_eq_true, ↓reduceIte]
      unfold Player.monster?
      simp only [State.removeMonsters_monsters, ↓reduceIte]
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_filter] at hx
      simpa using hx.2

/-- 「战斗破坏对方怪兽时」：这张卡已经不在场上的话不诱发 -/
theorem State.destroying_gone (s : State) (kill : Bool) (side : Side) (m foe : Monster)
    (h : (s.player side).monster? m.id = none) : s.destroying kill side m foe = s := by
  simp [State.destroying, h]

/-- **战斗破坏对方怪兽时**（死魔袋獾、长毛兽化石）：攻击表示之间，攻击的怪兽攻击力高、对方的怪兽真的被破坏了的话，
还在场上的攻击的怪兽的「战斗破坏对方怪兽时」的效果诱发，和被破坏的怪兽诱发的效果按 SEGOC 的顺序排在一起。
「给与被破坏的怪兽的攻击力的伤害」这样的效果按被破坏的怪兽 `d` 算好（`Pend.withFoe`） -/
theorem State.fight_destroys (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hlt : s.atkOf .opp d < s.battleAtk b a) (hk : s.battleKills .opp d.id (s.battleAtk b a) = true)
    (ha : s.me.monster? a.id = some a) (hw : a.fires .mine (.battleDamage false) = []) :
    (s.fight b a d).pending =
      segoc ((s.battleDestroy .opp d.id (s.battleAtk b a)).pending ++
        (a.fires .mine (.destroysByBattle d.goesToGrave)).map (Pend.withFoe d)) := by
  have hme := State.battleDestroy_opp_meMonsters s d.id (s.battleAtk b a)
  have ha2 : ((s.battleDestroy .opp d.id (s.battleAtk b a)).player .mine).monster? a.id = some a := by
    simpa [State.player, Player.monster?, hme] using ha
  have ha' : (((s.battleDestroy .opp d.id (s.battleAtk b a)).player .mine).monster? a.id).isSome = true := by
    simp [ha2]
  simp only [State.fight, hpos, hlt, ↓reduceIte, State.destroying, hk, ha', Bool.true_and]
  rw [State.hurtBy_pending_none _ .opp _ _ _ _ a (by simpa [State.addPending, State.player, Side.other] using ha2) hw]
  rfl

/-- **两只怪兽互相破坏**：攻击力相同、两只都真的被破坏了的话，「战斗破坏对方怪兽时」的效果都不诱发
（ygopro 的 `aux.bdocon`、`aux.bdogcon` 要这张卡还和战斗有关系：`c:IsRelateToBattle()`） -/
theorem State.fight_mutual (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (heq : s.atkOf .opp d = s.battleAtk b a) (h0 : s.battleAtk b a ≠ 0)
    (h1 : s.battleKills .opp d.id (s.battleAtk b a) = true)
    (h2 : (s.battleDestroy .opp d.id (s.battleAtk b a)).battleKills .mine a.id (s.atkOf .opp d) = true) :
    s.fight b a d = (s.battleDestroy .opp d.id (s.battleAtk b a)).battleDestroy .mine a.id (s.atkOf .opp d) := by
  have ga := State.battleDestroy_kills _ _ _ _ h2
  have gd := State.battleDestroy_kills _ _ _ _ h1
  have gd' : ((((s.battleDestroy .opp d.id (s.battleAtk b a)).battleDestroy .mine a.id
      (s.atkOf .opp d)).player .opp).monster? d.id) = none := by
    simp only [State.player, Player.monster?, State.battleDestroy_mine_oppMonsters] at gd ⊢
    exact gd
  have hn1 : ¬ s.atkOf .opp d < s.battleAtk b a := by omega
  have hn2 : ¬ s.battleAtk b a < s.atkOf .opp d := by omega
  have hz : (s.battleAtk b a == 0) = false := by simpa using h0
  simp only [State.fight, hpos, hn1, hn2, hz, ↓reduceIte, Bool.false_eq_true]
  rw [State.destroying_gone _ _ _ _ _ ga]
  exact State.destroying_gone _ _ _ _ _ (by simpa [State.player] using gd')

/-- **「战斗破坏对方怪兽送去墓地时」**（长毛兽化石）：被破坏的怪兽没有送去墓地的话不诱发。
衍生物（`Monster.goesToGrave_token`）、灵摆怪兽（`Monster.goesToGrave_pendulum`）被战斗破坏时就是这样 -/
theorem Monster.fires_destroysByBattle_noGrave (m : Monster) (side : Side) (t : TrigAbility)
    (ht : m.spec.trigger = some t) (hw : t.when = .destroysByBattle true) :
    m.fires side (.destroysByBattle false) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn]

theorem Monster.goesToGrave_token (m : Monster) (h : m.token = true) : m.goesToGrave = false := by
  simp [Monster.goesToGrave, h]

theorem Monster.goesToGrave_pendulum (m : Monster) (h : m.spec.scale.isSome = true) : m.goesToGrave = false := by
  have hn : m.spec.scale.isNone = false := by cases hs : m.spec.scale <;> simp_all
  simp [Monster.goesToGrave, hn]

/-! ## 给与对方战斗伤害时 -/

/-- 给与战斗伤害的怪兽已经不在场上的话不诱发 -/
theorem State.dealing_gone (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat)
    (hm : (s.player side).monster? id = none) : s.dealing side id d n = s := by
  simp [State.dealing, hm]

/-- 诱发「给与对方战斗伤害时」的效果只改变待处理的效果，双方的场上不变 -/
theorem State.dealing_players (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat) (who : Side) :
    (s.dealing side id d n).player who = s.player who := by
  unfold State.dealing
  split
  · dsimp only
    split
    · rfl
    · cases who <;> rfl
  · rfl

/-- **给与对方战斗伤害时**（假面魔道士、天空骑士 珀耳修斯、电气眼镜王蛇）：还在场上的话，它的效果诱发，和同时诱发的
效果按 SEGOC 的顺序排在一起。「回复给与的战斗伤害的数值」这样的效果按给与的伤害 `n` 算好（`Pend.withHurt`） -/
theorem State.dealing_fires (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat) (m : Monster)
    (hm : (s.player side).monster? id = some m) (hp : m.fires side (.battleDamage d) ≠ []) :
    (s.dealing side id d n).pending = segoc (s.pending ++ (m.fires side (.battleDamage d)).map (Pend.withHurt n)) := by
  have hne : ((m.fires side (.battleDamage d)).map (Pend.withHurt n)).isEmpty = false := by
    cases h : m.fires side (.battleDamage d) with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp only [State.dealing, hm, hne, Bool.false_eq_true, ↓reduceIte]
  cases side <;> rfl

/-- **每次给与战斗伤害都诱发**：没有「1 回合 1 次」的话，可以攻击 2 次的怪兽第二次给与战斗伤害时又诱发 -/
theorem State.dealing_twice (s : State) (side : Side) (id : Nat) (d d' : Bool) (n n' : Nat) (m : Monster)
    (hm : (s.player side).monster? id = some m) (hp : m.fires side (.battleDamage d') ≠ []) :
    ((s.dealing side id d n).dealing side id d' n').pending =
      segoc ((s.dealing side id d n).pending ++ (m.fires side (.battleDamage d')).map (Pend.withHurt n')) :=
  State.dealing_fires _ side id d' n' m (by rw [State.dealing_players]; exact hm) hp

/-- **「直接攻击给与对方战斗伤害时」**（电气眼镜王蛇）：攻击怪兽给与的战斗伤害不诱发 -/
theorem Monster.fires_battleDamage_direct (m : Monster) (side : Side) (t : TrigAbility)
    (ht : m.spec.trigger = some t) (hw : t.when = .battleDamage true) :
    m.fires side (.battleDamage false) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn]

/-- **伤害变成 0 的话不诱发**（栗子球、和睦的使者）：基本分没有减少，「给与对方战斗伤害时」的效果不诱发 -/
theorem State.hurtBy_noDamage (s : State) (b : Attack) (n id : Nat) (d : Bool) (h : b.noDamage = true) :
    s.hurtBy .opp b n id d = s := by
  simp [State.hurtBy, State.hurt, h]

theorem State.hurtBy_zero (s : State) (side : Side) (b : Attack) (id : Nat) (d : Bool) :
    s.hurtBy side b 0 id d = s.hurt side b 0 := by
  unfold State.hurtBy
  dsimp only
  have : ((s.hurt side b 0).player side).lp = (s.player side).lp := by
    unfold State.hurt
    split
    · rfl
    · cases side <;> simp [State.modifyPlayer, State.player, Player.damage]
  rw [this]
  simp

/-- **给与对方战斗伤害时**：对方受到的战斗伤害真的让基本分减少了的话，给与伤害的自己的怪兽的效果诱发 -/
theorem State.hurtBy_opp_fires (s : State) (b : Attack) (n id : Nat) (d : Bool) (m : Monster)
    (hm : s.me.monster? id = some m) (hb : b.noDamage = false) (hn : s.opp.battleSafe = false)
    (hpos : 0 < n) (hlp : 0 < s.opp.lp) (hp : m.fires .mine (.battleDamage d) ≠ []) :
    (s.hurtBy .opp b n id d).pending =
      segoc (s.pending ++ (m.fires .mine (.battleDamage d)).map (Pend.withHurt n)) := by
  have h1 : s.hurt .opp b n = { s with opp := s.opp.damage n } := by
    simp [State.hurt, hb, hn, State.player, State.modifyPlayer]
  have hlt : ((({ s with opp := s.opp.damage n } : State)).player .opp).lp < (s.player .opp).lp := by
    simp only [State.player, Player.damage]
    omega
  unfold State.hurtBy
  rw [h1]
  simp only [hlt, ↓reduceIte, Side.other]
  exact State.dealing_fires _ .mine id d n m (by simpa [State.player] using hm) hp

/-- **直接攻击给与对方战斗伤害**（电气眼镜王蛇）：直接攻击的伤害真的让对方的基本分减少了的话，攻击的怪兽的
「（直接攻击）给与对方战斗伤害时」的效果诱发 -/
theorem State.damageCalc_direct_fires (s : State) (b : Attack) (a : Monster)
    (ha : s.me.monster? b.attacker = some a) (ht : b.target = none) (hb : b.noDamage = false)
    (hn : s.opp.battleSafe = false) (hpos : 0 < s.soaks .opp (a.deals (s.battleAtk b a))) (hlp : 0 < s.opp.lp)
    (hp : a.fires .mine (.battleDamage true) ≠ []) :
    (s.damageCalc b).pending =
      segoc (s.pending ++ (a.fires .mine (.battleDamage true)).map
        (Pend.withHurt (s.soaks .opp (a.deals (s.battleAtk b a))))) := by
  have hid : a.id = b.attacker := by simpa using List.find?_some ha
  have : s.damageCalc b = s.hurtBy .opp b (s.soaks .opp (a.deals (s.battleAtk b a))) a.id true := by
    simp [State.damageCalc, ha, ht]
  rw [this]
  exact State.hurtBy_opp_fires s b _ a.id true a (by rw [hid]; exact ha) hb hn hpos hlp hp

/-- **和睦的使者（不被战斗破坏）**：对方的怪兽这回合不会被战斗破坏的话，伤害计算之后对方的怪兽一只也不少
（场上没有「不受……的效果影响」的怪兽的话：那样的怪兽可能不受和睦的使者影响，`State.protects`） -/
theorem State.damageCalc_protected (s : State) (b : Attack) (h' : s.opp.battleProtected = true) (hq : s.noImmune) :
    (s.damageCalc b).opp.monsters.length = s.opp.monsters.length := by
  have h := fun id => State.protects_of s .opp id h' hq
  unfold State.damageCalc
  split
  · split
    · rw [State.hurtBy_oppMonsters_length, (State.hurt_opp ..).2.2.1]
    · split
      · unfold State.fight
        split
        · dsimp only
          split
          · rw [State.battleDestroy_protected _ _ _ _ (h _), State.hurtBy_oppMonsters_length,
              (State.hurt_opp ..).2.2.1, State.destroying_opp]
          · split
            · rw [State.hurtBy_oppMonsters_length, State.hurt_mine_opp, State.destroying_opp, State.battleDestroy_mine_oppMonsters]
            · split
              · rfl
              · rw [State.destroying_opp, State.destroying_opp, State.battleDestroy_mine_oppMonsters,
                  State.battleDestroy_protected _ _ _ _ (h _)]
        · rename_i d _ _ _
          have hu := State.flipTo_opp s .opp d.id .defense
          dsimp only
          split
          · rw [State.battleDestroy_protected _ _ _ _
              (State.protects_of _ .opp _ (hu.2.2.1.trans h') (State.noImmune_flipTo s .opp d.id .defense hq))]
            split
            · rw [State.hurtBy_oppMonsters_length, (State.hurt_opp ..).2.2.1, State.destroying_opp, hu.2.2.2.1]
            · rw [State.destroying_opp]; exact hu.2.2.2.1
          · split
            · rw [State.hurtBy_oppMonsters_length, State.hurt_mine_opp, hu.2.2.2.1]
            · exact hu.2.2.2.1
      · rfl
  · rfl

/-- **直接攻击**：对方场上有怪兽时，只有能直接攻击的怪兽（`State.canDirect`：可以直接攻击，或者「……的场合，
这张卡可以直接攻击」的条件满足）才能直接攻击 -/
theorem State.direct_attack_cond {s s' : State} {i : Nat} (h : s.step (.attack i none) = some s') :
    ∃ a, s.me.monsters[i]? = some a ∧ s.canDirect a = true := by
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hu rfl
  simp only [State.turnAction, State.attack] at hc
  split at hc
  · cases ha : s.me.monsters[i]? with
    | none => simp [ha] at hc
    | some a =>
      rw [ha] at hc
      simp only at hc
      split at hc
      · split at hc
        · rename_i hx
          refine ⟨a, rfl, ?_⟩
          split at hx
          · rename_i hy
            exact hy
          · contradiction
        · contradiction
      · contradiction
  · contradiction

/-! ## 融合、同调、超量、连接召唤 -/

/-- 同调、超量、连接召唤合法的话：额外卡组的那张卡是有召唤条件的怪兽，素材的编号从小到大，
素材满足召唤条件（`ExtraKind.matsOk`），连接怪兽不是守备表示 -/
theorem State.extraSummon_ok {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) :
    ∃ c spec k, s.me.extra[i]? = some c ∧ c.kind = .monster spec ∧ spec.extra = some k ∧
      strictlyIncreasing ts = true ∧ k.matsOk spec (pickIdxs ts s.me.monsters) = true ∧
      (d && spec.isLink) = false ∧
      placeOk .mine (dropIdxs ts s.me.monsters) s.opp.monsters spec.isLink true z = true := by
  unfold State.extraSummon at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · rename_i spec hk
        split at h
        · rename_i k hx
          dsimp only at h
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
            exact ⟨c, spec, k, hc, hk, hx, hok.1.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **同调、超量、连接召唤的时机**：只能在自己的主要阶段、开放状态（没有响应窗口、没有待处理的诱发效果、
自己有优先权）下进行；召唤之后打开响应窗口（`Event.special`；对方可以无效这次召唤的话先是召唤之际的窗口
`Event.summoning`），连锁不变 -/
theorem State.extraSummon_open {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.step (.extraSummon i ts d z) = some s') :
    s.isMain = true ∧ s.window = none ∧ s.pending = [] ∧ s.priority = .mine ∧
      (s'.window = some (.special s.nextId) ∨ ∃ k later fires, s'.window = some (.summoning [s.nextId] k later fires)) ∧
      s'.chain = s.chain := by
  obtain ⟨u, hu, rfl⟩ := State.step_core h
  obtain ⟨hp, hw, hpr, hc⟩ := State.stepCore_turn hu rfl
  obtain ⟨hm, t, m, _, b, ps, hf, -, rfl⟩ := State.extraSummon_post hc
  rw [State.adjust_chain]
  split
  · exact ⟨hm, hw, hp, hpr, Or.inr ⟨_, _, _, (State.adjust_window rfl _).1⟩, hf.chain⟩
  · exact ⟨hm, hw, hp, hpr, Or.inl (State.adjust_window rfl _).1, hf.chain⟩

/-- 召唤额外卡组的第 `i` 张卡（召唤条件 `k`）：素材满足召唤条件 -/
theorem State.extraSummon_kind {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {k : ExtraKind}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some k) :
    strictlyIncreasing ts = true ∧ k.matsOk spec (pickIdxs ts s.me.monsters) = true ∧ (d && spec.isLink) = false ∧
      placeOk .mine (dropIdxs ts s.me.monsters) s.opp.monsters spec.isLink true z = true := by
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, -, hc'⟩ := State.stepCore_turn hu rfl
  obtain ⟨c', spec', k', hc2, hk2, hx2, h1, h2, h3, h4⟩ := State.extraSummon_ok hc'
  rw [hc] at hc2
  cases hc2
  rw [hk] at hk2
  cases hk2
  rw [hx] at hx2
  cases hx2
  exact ⟨h1, h2, h3, h4⟩

/-- **同调召唤的素材**：都是自己场上表侧表示、有等级的怪兽；正好 1 只调整，调整以外的怪兽至少 `n` 只；
现在的等级（`Monster.level`）合计等于同调怪兽的等级 -/
theorem State.synchro_materials {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {tf nf : CardFilter} {more : Bool} {n : Nat}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some (.synchro tf nf more n)) :
    (∀ m ∈ pickIdxs ts s.me.monsters, m.faceUp = true ∧ m.spec.hasLevel = true) ∧
      ((pickIdxs ts s.me.monsters).filter (·.spec.tuner)).length = 1 ∧
      n ≤ ((pickIdxs ts s.me.monsters).filter fun m => !m.spec.tuner).length ∧
      ((pickIdxs ts s.me.monsters).map Monster.level).sum = spec.level := by
  obtain ⟨-, hok, -⟩ := State.extraSummon_kind h hc hk hx
  simp only [ExtraKind.matsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨hf, ⟨⟨⟨⟨⟨⟨hl, h1⟩, -⟩, -⟩, h2⟩, -⟩, h3⟩⟩ := hok
  exact ⟨fun m hm => ⟨hf m hm, hl m hm⟩, h1, h2, h3⟩

/-- **超量召唤的素材**：都是自己场上表侧表示的怪兽，现在的等级都等于召唤条件上写的等级（没有等级的超量、连接怪兽不行）；
数量至少是 `n`（「`n` 只」的话正好 `n` 只） -/
theorem State.xyz_materials {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {r l n : Nat} {more : Bool} {f : CardFilter}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some (.xyz r l n more f)) :
    (∀ m ∈ pickIdxs ts s.me.monsters, m.faceUp = true ∧ m.spec.hasLevel = true ∧ m.level = l) ∧
      n ≤ (pickIdxs ts s.me.monsters).length ∧ (more = false → (pickIdxs ts s.me.monsters).length = n) := by
  obtain ⟨-, hok, -⟩ := State.extraSummon_kind h hc hk hx
  simp only [ExtraKind.matsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hf, hl, hn⟩ := hok
  refine ⟨fun m hm => ⟨hf m hm, (hl m hm).1.1.2, (hl m hm).1.2⟩, ?_, ?_⟩
  · cases more <;> simp at hn <;> omega
  · intro hm
    subst hm
    simpa using hn

/-- **超量素材**：超量召唤的素材不送去墓地，放在超量怪兽下面（`Monster.xyzMats`，记着持有者） -/
theorem State.xyz_overlay {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {r l n : Nat} {more : Bool} {f : CardFilter}
    (h : s.stepCore (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some (.xyz r l n more f)) :
    ∃ m, s'.me.monsters.getLast? = some m ∧ m.id = s.nextId ∧ m.spec = spec ∧
      m.xyzMats = (pickIdxs ts s.me.monsters).map fun m => (m.toCard.settled, m.foreign) := by
  obtain ⟨-, -, -, hc'⟩ := State.stepCore_turn h rfl
  simp only [State.turnAction, State.extraSummon, hc, hk, hx] at hc'
  split at hc'
  · split at hc'
    · simp only [Option.some.injEq] at hc'
      subst hc'
      refine ⟨{ id := s.nextId, name := c.name, spec, series := c.series, pos := if d then .defense else .attack,
                summoned := true, zone := z,
                xyzMats := (pickIdxs ts s.me.monsters).map fun m => (m.toCard.settled, m.foreign) },
        ?_, rfl, rfl, rfl⟩
      rw [State.endSummon_monsters]
      simp [State.modifyPlayer]
    · contradiction
  · contradiction

/-! ## 额外怪兽区和连接标记 -/

/-- `placeOk` 说的是什么 -/
theorem placeOk_cases {side : Side} {ms os : List Monster} {link extra : Bool} {z : Zone}
    (h : placeOk side ms os link extra z = true) :
    (z = .main ∧ link = false ∧ mainCount ms < maxMonsters) ∨
    (∃ c, z = .col c ∧ link = true ∧ c < maxMonsters ∧ mainCount ms < maxMonsters ∧
      (∀ m ∈ ms, m.zone ≠ .col c) ∧ (extra = true → c ∈ linkedCols side ms os)) ∨
    (∃ r, z = .emz r ∧ extra = true ∧ emzCount ms = 0 ∧ ∀ m ∈ os, m.zone ≠ .emz r) := by
  cases z with
  | main =>
    simp only [placeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact Or.inl ⟨rfl, h.1, h.2⟩
  | col c =>
    simp only [placeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
      Bool.or_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨hl, hc⟩, hm⟩, hn⟩, he⟩ := h
    refine Or.inr (Or.inl ⟨c, rfl, hl, hc, hm, fun m hm' => by simpa using hn m hm', fun hx => ?_⟩)
    rw [hx] at he
    simpa using he
  | emz r =>
    simp only [placeOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at h
    obtain ⟨⟨he, hz⟩, ho⟩ := h
    exact Or.inr (Or.inr ⟨r, rfl, he, hz, fun m hm => by simpa using ho m hm⟩)

/-- **额外卡组的怪兽放在哪里**（素材离场之后看，`dropIdxs ts s.me.monsters` 是剩下的自己的怪兽）：
同调、超量怪兽放在主要怪兽区（还有空位）或者额外怪兽区；连接怪兽放在额外怪兽区，或者主要怪兽区里
有连接标记指着的一格（自己的连接怪兽的左右、下面的连接标记，对方额外怪兽区的连接怪兽上面的连接标记；
作为素材离场的连接怪兽的不算），那一格没有别的连接怪兽。
放在额外怪兽区的话：自己没有在用额外怪兽区（每人最多用 1 个），对方也没有在用那一个 -/
theorem State.extraSummon_zone {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {k : ExtraKind}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some k) :
    (z = .main ∧ spec.isLink = false ∧ mainCount (dropIdxs ts s.me.monsters) < maxMonsters) ∨
    (∃ col, z = .col col ∧ spec.isLink = true ∧ col < maxMonsters ∧
      mainCount (dropIdxs ts s.me.monsters) < maxMonsters ∧ (∀ m ∈ dropIdxs ts s.me.monsters, m.zone ≠ .col col) ∧
      col ∈ linkedCols .mine (dropIdxs ts s.me.monsters) s.opp.monsters) ∨
    (∃ r, z = .emz r ∧ emzCount (dropIdxs ts s.me.monsters) = 0 ∧ ∀ m ∈ s.opp.monsters, m.zone ≠ .emz r) := by
  obtain ⟨-, -, -, hz⟩ := State.extraSummon_kind h hc hk hx
  rcases placeOk_cases hz with ⟨h1, h2, h3⟩ | ⟨col, h1, h2, h3, h4, h5, h6⟩ | ⟨r, h1, -, h3, h4⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨col, h1, h2, h3, h4, h5, h6 rfl⟩)
  · exact Or.inr (Or.inr ⟨r, h1, h3, h4⟩)

/-- **从墓地特殊召唤放在主要怪兽区**：死者苏生这类效果发动时选好位置，不能是额外怪兽区；
连接怪兽选主要怪兽区里没有别的连接怪兽的一格（不用有连接标记指着），其他怪兽不选格子；主要怪兽区要有空位 -/
theorem State.reborn_zone {s : State} {who side : Side} {own : Bool} {f : CardFilter} {i : Nat} {z : Zone}
    {r : Option Ref} (h : s.refFor who (.reborn own f) (some (.grave side i z)) = some r) :
    ∃ c, (s.player side).grave[i]? = some c ∧ mainCount (s.player who).monsters < maxMonsters ∧
      ((z = .main ∧ c.isLink = false) ∨
        ∃ col, z = .col col ∧ c.isLink = true ∧ col < maxMonsters ∧ ∀ m ∈ (s.player who).monsters, m.zone ≠ .col col) := by
  simp only [State.refFor] at h
  cases hc : (s.player side).grave[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      rcases placeOk_cases hok.1.2 with ⟨h1, h2, h3⟩ | ⟨col, h1, h2, h3, h4, h5, -⟩ | ⟨r, -, h2, -⟩
      · exact ⟨c, rfl, h3, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨c, rfl, h4, Or.inr ⟨col, h1, h2, h3, h5⟩⟩
      · contradiction
    · contradiction

/-- 连接召唤：每只素材至少算 1 个，所以素材的数量不超过连接标记 -/
theorem linkSum_length : ∀ (rs : List Nat) (n : Nat), linkSum rs n = true → rs.length ≤ n
  | [], _, _ => Nat.zero_le _
  | r :: rs, n, h => by
    simp only [linkSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩⟩
    · have := linkSum_length rs (n - 1) h2
      simp only [List.length_cons]
      omega
    · have := linkSum_length rs (n - r) h3
      simp only [List.length_cons]
      omega

/-- **连接召唤的素材**：连接怪兽总是表侧攻击表示；素材都是自己场上表侧表示、满足条件的怪兽，
数量满足召唤条件；素材数合计（连接怪兽可以算作和连接标记一样多）正好是连接标记，素材的数量不超过连接标记 -/
theorem State.link_materials {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {as : List Arrow} {n : Nat} {more : Bool} {f : CardFilter}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some (.link as n more f)) :
    d = false ∧ (∀ m ∈ pickIdxs ts s.me.monsters, m.faceUp = true ∧ f.matches m.seen = true) ∧
      n ≤ (pickIdxs ts s.me.monsters).length ∧ (more = false → (pickIdxs ts s.me.monsters).length = n) ∧
      linkSum ((pickIdxs ts s.me.monsters).map (·.spec.linkRating)) as.length = true ∧
      (pickIdxs ts s.me.monsters).length ≤ as.length := by
  obtain ⟨-, hok, hd, -⟩ := State.extraSummon_kind h hc hk hx
  have hl : spec.isLink = true := by simp [MonsterSpec.isLink, hx]
  rw [hl, Bool.and_true] at hd
  simp only [ExtraKind.matsOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hf, ⟨hm, hn⟩, hs⟩ := hok
  refine ⟨hd, fun m h' => ⟨hf m h', hm m h'⟩, ?_, ?_, hs, ?_⟩
  · cases more <;> simp at hn <;> omega
  · intro h'
    subst h'
    simpa using hn
  · have := linkSum_length _ _ hs
    simpa using this

/-- **连接怪兽不能改变表示形式**（总是攻击表示） -/
theorem State.changePosition_not_link {s s' : State} {i : Nat}
    (h : s.step (.changePosition i) = some s') :
    ∃ m, s.me.monsters[i]? = some m ∧ m.spec.isLink = false := by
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
      exact ⟨m, rfl, hok.1.2⟩
    · contradiction

/-- **连接怪兽、衍生物不能变成里侧表示**：月之书这类效果不能以连接怪兽、衍生物为对象 -/
theorem State.toFaceDown_not_link {s : State} {who side : Side} {i : Nat} {r : Option Ref}
    (h : s.refFor who .toFaceDown (some (.monster side i)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ m.faceUp = true ∧ m.spec.isLink = false ∧ m.token = false := by
  simp only [State.refFor] at h
  cases hm : (s.player side).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact ⟨m, rfl, hok.1.1, hok.1.2, hok.2⟩
    · contradiction

/-- **超量素材的去向**：超量怪兽离场时（被除外也一样），下面的超量素材送去持有者的墓地 -/
theorem State.toGrave_xyzMats (s : State) (ms : List Monster) (b d : Bool) (why : Gone := .released)
    {x : Card × Bool}
    (hx : x ∈ ms.flatMap Monster.xyzMats) (hown : x.2 = false) : x.1 ∈ (s.toGrave .mine ms b d why).me.grave := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.1 hx
  obtain ⟨c, o⟩ := x
  simp only at hown
  subst hown
  simp only [State.toGrave, State.addPending, State.modifyPlayer, Side.other]
  cases b <;> simp [Player.put] <;>
    first | exact ⟨a, ha, hxa⟩ | exact Or.inr ⟨a, ha, hxa⟩ | exact Or.inr (Or.inr ⟨a, ha, hxa⟩)

theorem matchMats_length : ∀ (fs : List CardFilter) (cs : List Card), matchMats fs cs = true → cs.length = fs.length
  | [], cs, h => by simpa [matchMats] using h
  | f :: fs, cs, h => by
    simp only [matchMats, List.any_eq_true, List.mem_range] at h
    obtain ⟨j, hj, hm⟩ := h
    split at hm
    · simp only [Bool.and_eq_true] at hm
      have := matchMats_length fs (cs.eraseIdx j) hm.2
      rw [List.length_eraseIdx_of_lt hj] at this
      simp only [List.length_cons]
      omega
    · contradiction

/-- **融合召唤的素材**：融合召唤的怪兽满足融合魔法的条件；素材正好是融合怪兽卡上写的那些，一张对一个
（手卡的素材加上场上的素材正好那么多张）；瞬间融合这类只用场上怪兽的融合（`h` 为假）不用手卡；
场上的素材离场之后放得下：主要怪兽区（`.main`）或者额外怪兽区（`placeOk`） -/
theorem State.fusionOk_spec {s : State} {who : Side} {f : CardFilter} {h : Bool} {i : Nat} {hs fs : List Nat}
    {z : Zone} (hok : s.fusionOk who f h i hs fs z = true) :
    ∃ c spec slots, (s.player who).extra[i]? = some c ∧ c.kind = .monster spec ∧
      spec.extra = some (.fusion slots) ∧ f.matches c = true ∧ (h = false → hs = []) ∧
      hs.length + fs.length = slots.length ∧
      matchMats slots (pickIdxs hs (s.player who).hand ++ (pickIdxs fs (s.player who).monsters).map Monster.seen)
        = true ∧
      placeOk who (dropIdxs fs (s.player who).monsters) (s.player who.other).monsters false true z = true := by
  have hroom := State.fusionOk_room hok
  unfold State.fusionOk at hok
  dsimp only at hok
  split at hok
  · rename_i c hc
    split at hok
    · rename_i spec hk
      split at hok
      · rename_i slots hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, hb⟩, -⟩, -⟩, -⟩, -⟩, hlen⟩, hm⟩, -⟩, -⟩, -⟩ := hok
        refine ⟨c, spec, slots, hc, hk, hx, hf, fun h0 => ?_, hlen, hm, hroom⟩
        subst h0
        simpa using hb
      · contradiction
    · contradiction
  · contradiction


/-! ## 灵摆 -/

/-- 灵摆区要正好有两张卡，才有灵摆召唤的刻度 -/
theorem Player.pendRange_isSome {p : Player} : p.pendRange.isSome = true ↔ p.pzone.length = 2 := by
  unfold Player.pendRange
  rcases p.pzone with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp

/-- 卡 `c` 能用刻度 `lo`、`hi` 灵摆召唤：主卡组的怪兽，不是「不能特殊召唤」的，仪式怪兽和「这张卡不能通常召唤」的怪兽
要正规召唤过，等级在两个刻度之间（不含两端） -/
theorem Card.pendOk_iff {c : Card} {lo hi : Nat} :
    c.pendOk lo hi = true ↔ ∃ spec, c.kind = .monster spec ∧ spec.extra = none ∧ spec.noSpecial = false ∧
      (spec.ritual = true ∨ spec.nomi = true → c.proper = true) ∧ lo < spec.level ∧ spec.level < hi := by
  unfold Card.pendOk
  cases c.kind <;> simp [and_assoc]
  rename_i spec
  cases spec.ritual <;> cases spec.nomi <;> cases c.proper <;> simp

theorem Card.length_pendMonsters : ∀ (l : List (Card × Bool × Zone)) (id : Nat), (Card.pendMonsters l id).length = l.length
  | [], _ => rfl
  | _ :: rest, id => by simp [Card.pendMonsters, Card.length_pendMonsters rest]

/-- **灵摆召唤的条件**：只能在自己的主要阶段；这回合还没有灵摆召唤过（每回合一次），之后就灵摆召唤过了；
灵摆区正好有两张卡（刻度 `lo`、`hi`）；从手卡召唤的每一只都是主卡组的怪兽，等级在两个刻度之间（不含两端），
这回合可以用灵摆召唤特殊召唤（誓约不禁止）；至少召唤 1 只；之后打开响应窗口 -/
theorem State.pendulum_spec {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.pendulum hs up = some x) :
    s.isMain = true ∧ s.me.pendSummoned = false ∧ x.me.pendSummoned = true ∧
      (∃ lo hi, s.me.pendRange = some (lo, hi) ∧
        ∀ c ∈ pickIdxs (hs.map Prod.fst) s.me.hand, ∃ spec, c.kind = .monster spec ∧ spec.extra = none ∧
          lo < spec.level ∧ spec.level < hi ∧ s.maySpecial .mine c (.pendulum false) = true) ∧
      (hs ≠ [] ∨ up.isSome = true) ∧ (x.window = some (.special s.nextId) ∨ x.summoning = true) := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨hm, hps⟩, -⟩, -⟩, hall⟩, hne⟩, -⟩ := hok
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hm, hps, ?_, ⟨lo, hi, hr, fun c hc => ?_⟩, ?_, ?_⟩
        · split <;> rfl
        · have := List.all_eq_true.1 hall c hc
          simp only [Bool.and_eq_true] at this
          obtain ⟨spec, hk, hx, -, -, hl, hh⟩ := Card.pendOk_iff.1 this.1
          exact ⟨spec, hk, hx, hl, hh, this.2⟩
        · cases hs with
          | nil => cases up <;> simp_all
          | cons a as => exact Or.inl (List.cons_ne_nil _ _)
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
      · contradiction

/-- **从额外卡组灵摆召唤**：只能召唤额外卡组里表侧表示的灵摆怪兽，等级在两个刻度之间，这回合可以用灵摆召唤
从额外卡组特殊召唤（`.pendulum true`：「不能从额外卡组特殊召唤」的誓约禁止它），
放在额外怪兽区或者连接标记指着的一格（`placeOk`，和连接怪兽一样） -/
theorem State.pendulum_extra {s x : State} {hs : List (Nat × Bool)} {j : Nat} {d : Bool} {z : Zone}
    (h : s.pendulum hs (some (j, d, z)) = some x) :
    ∃ c lo hi, s.me.extraUp[j]? = some c ∧ c.isPendulum = true ∧ s.me.pendRange = some (lo, hi) ∧
      c.pendOk lo hi = true ∧ s.maySpecial .mine c (.pendulum true) = true ∧
      placeOk .mine s.me.monsters s.opp.monsters true true z = true := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · rename_i ex hex
      simp only [State.pendExtra] at hex
      cases hc : s.me.extraUp[j]? with
      | none => simp [hc] at hex
      | some c =>
        simp only [hc] at hex
        split at hex
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          exact ⟨c, lo, hi, rfl, hok.1.1.1, hr, hok.1.1.2, hok.1.2, hok.2⟩
        · contradiction

/-- **每回合一次**：这回合灵摆召唤过的话，不能再灵摆召唤 -/
theorem State.pendulum_once {s : State} (h : s.me.pendSummoned = true) (hs : List (Nat × Bool))
    (up : Option (Nat × Bool × Zone)) : s.pendulum hs up = none := by
  cases hx : s.pendulum hs up with
  | none => rfl
  | some x =>
    have := (State.pendulum_spec hx).2.1
    rw [h] at this
    contradiction

/-- **要两个刻度**：灵摆区没有正好两张卡的话，不能灵摆召唤 -/
theorem State.pendulum_noScales {s : State} (h : s.me.pzone.length ≠ 2) (hs : List (Nat × Bool))
    (up : Option (Nat × Bool × Zone)) : s.pendulum hs up = none := by
  have : s.me.pendRange = none := by
    cases hr : s.me.pendRange with
    | none => rfl
    | some r => exact absurd (Player.pendRange_isSome.1 (by simp [hr])) h
  simp [State.pendulum, this]

/-- **灵摆召唤记下召唤方法**：灵摆召唤之后，这回合的特殊召唤多了召唤的这几只（至少 1 只），方法都是灵摆召唤
（`.pendulum`），所以「灵摆召唤以外不能特殊召唤」的卡（金满之壶）照样能发动（`State.oathOk_hows`） -/
theorem State.pendulum_specials {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (h : s.pendulum hs up = some x) (hn : x.summoning = false) :
    ∃ new, x.me.specials = s.me.specials ++ new ∧ new ≠ [] ∧ ∀ y ∈ new, ∃ e, y.how = .pendulum e := by
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · rename_i ex hex
      dsimp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hinc⟩, hlt⟩, -⟩, hne⟩, -⟩ := hok
        simp only [Option.some.injEq] at h
        subst h
        rw [State.endSummon_of_not_summoning hn]
        refine ⟨_, List.append_assoc _ _ _, ?_, ?_⟩
        · have hlen := length_pickIdxs s.me.hand (hs.map Prod.fst) 0 hinc fun t ht =>
            ⟨Nat.zero_le _, by simpa using List.all_eq_true.1 hlt t ht⟩
          have hex' : up.isSome = true → ex ≠ [] := by
            intro hu
            cases up with
            | none => simp at hu
            | some u =>
              obtain ⟨j, d, z⟩ := u
              simp only [State.pendExtra] at hex
              split at hex
              · split at hex
                · simp only [Option.some.injEq] at hex
                  subst hex
                  simp
                · contradiction
              · contradiction
          intro he
          have hl := congrArg List.length he
          simp only [List.length_append, List.length_map, Card.length_pendMonsters, List.length_zip, hlen,
            Nat.min_self, List.length_nil] at hl
          cases up with
          | none =>
            cases hs with
            | nil => simp at hne
            | cons a as => simp at hl
          | some u =>
            have := hex' rfl
            cases ex with
            | nil => exact this rfl
            | cons _ _ => simp at hl
        · intro y hy
          simp only [List.mem_append, List.mem_map] at hy
          rcases hy with ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
      · contradiction

/-- **灵摆怪兽离场**：送去墓地的卡里的灵摆怪兽不进墓地，表侧表示加入额外卡组；别的照样进墓地 -/
theorem Player.put_pendulum (p : Player) (cs : List Card) :
    (p.put false cs).grave = p.grave ++ cs.filter (!·.isPendulum) ∧
      (p.put false cs).extraUp = p.extraUp ++ cs.filter (·.isPendulum) := ⟨rfl, rfl⟩

/-- 怪兽送去墓地：之后墓地里的灵摆怪兽，要么本来就在墓地里，要么是离场的超量怪兽下面的超量素材
（超量素材不是怪兽，照样送去墓地） -/
theorem State.toGrave_grave_pendulum (s : State) (side side' : Side) (ms : List Monster) {d : Bool} {why : Gone}
    {c : Card} (hc : c ∈ ((s.toGrave side ms false d why).player side').grave) (hp : c.isPendulum = true) :
    c ∈ (s.player side').grave ∨ c ∈ (ms.flatMap Monster.xyzMats).map Prod.fst := by
  unfold State.toGrave State.addPending at hc
  cases side <;> cases side' <;>
    simp only [State.modifyPlayer, State.player, Side.other, Player.put, Player.bury, Bool.false_eq_true,
      ↓reduceIte, List.mem_append, List.mem_filter, hp, Bool.not_true, List.mem_map] at hc ⊢ <;>
    rcases hc with (h | ⟨-, h⟩) | ⟨x, hx, rfl⟩ <;>
    first | exact Or.inl h | contradiction | exact Or.inr ⟨x, hx.1, rfl⟩

/-- 自己的怪兽送去墓地：其中的灵摆怪兽表侧表示加入自己的额外卡组（衍生物不是灵摆怪兽，消失） -/
theorem State.toGrave_extraUp (s : State) (side : Side) (ms : List Monster) {d : Bool} {why : Gone} :
    ((s.toGrave side ms false d why).player side).extraUp =
      (s.player side).extraUp ++
        (((ms.filter (!·.token)).filter fun m => !m.foreign).map Monster.toCard).filter (·.isPendulum) := by
  unfold State.toGrave State.addPending
  cases side <;> rfl

/-- **金满之壶的发动条件**：自己卡组有 2 张以上，这回合还没有结算过金满之壶，自己墓地和额外卡组里表侧表示的
灵摆怪兽合计 3 只以上 -/
theorem State.refFor_refill (s : State) (who : Side) :
    (s.refFor who .refill none).isSome = true ↔
      2 ≤ (s.player who).deck.length ∧ (s.player who).refilled = false ∧ 3 ≤ (s.player who).refillCount := by
  simp only [State.refFor]
  split <;> simp_all

/-- **金满之壶的结算**：选的 3 只灵摆怪兽（墓地的、额外卡组里表侧表示的）回到卡组，之后抽 2 张：
手卡多 2 张，卡组多 1 张，墓地和额外卡组合计少 3 张，场上不变；这回合记下结算过了 -/
theorem Player.refill_spec {p : Player} {gs us : List Nat} (hok : p.refillOk gs us = true) :
    (p.refill gs us).hand.length = p.hand.length + 2 ∧ (p.refill gs us).deck.length = p.deck.length + 1 ∧
      (p.refill gs us).grave.length + (p.refill gs us).extraUp.length + 3 = p.grave.length + p.extraUp.length ∧
      (p.refill gs us).refilled = true ∧ (p.refill gs us).monsters = p.monsters ∧
      (p.refill gs us).spellTraps = p.spellTraps := by
  simp only [Player.refillOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hgi, hga⟩, hui⟩, hua⟩, hlen⟩, -⟩, -⟩ := hok
  have hg := length_pickIdxs p.grave gs 0 hgi fun t ht => ⟨Nat.zero_le _, by
    simpa using List.all_eq_true.1 hga t ht⟩
  have hu := length_pickIdxs p.extraUp us 0 hui fun t ht => ⟨Nat.zero_le _, by
    simpa using List.all_eq_true.1 hua t ht⟩
  have hg' := length_dropIdxs_of hgi hga
  have hu' := length_dropIdxs_of hui hua
  have hg2 := length_pickIdxs_add_dropIdxs gs p.grave 0
  have hu2 := length_pickIdxs_add_dropIdxs us p.extraUp 0
  simp only [Player.refill, Player.draw, List.length_append, List.length_take, List.length_drop, List.length_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | trivial | rfl

/-- **金满之壶每回合只结算一次**：这回合结算过的话，之后的金满之壶什么也不做 -/
theorem State.resolve_refill_once {s : State} {who : Side} (h : (s.player who).refilled = true)
    (r : Option Ref) : s.resolve who .refill r = s := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨gs, us⟩ <;> simp [State.resolve, h]

/-- **灵摆召唤以外不能特殊召唤**（金满之壶）：这样的誓约不禁止灵摆召唤（手卡的、额外卡组的都不禁止），
禁止别的方法的特殊召唤（效果的特殊召唤，融合、同调、超量、连接召唤） -/
theorem Oath.forbids_exceptPendulum {o : Oath} (hn : o.noSpecial = true) (hx : o.spExtra = false)
    (he : o.spExcept = none) (hh : o.spHows = [.pendulum false, .pendulum true]) (c : Card) (how : SpHow) :
    o.forbids c how = false ↔ ∃ e, how = .pendulum e := by
  cases how with
  | pendulum e => cases e <;> simp [Oath.forbids, hn, hx, he, hh]
  | _ => simp [Oath.forbids, hn, hx, he, hh]

/-- 从额外卡组的灵摆召唤算作从额外卡组特殊召唤，从手卡的不算 -/
theorem SpHow.fromExtra_pendulum (e : Bool) : (SpHow.pendulum e).fromExtra = e := rfl

/-! ## 把灵摆怪兽卡发动到灵摆区 -/

/-- **灵摆区最多两张**：灵摆区已经有两张卡的话，不能再把灵摆怪兽卡发动到灵摆区 -/
theorem State.activateScale_full {s : State} (h : 2 ≤ s.me.pzone.length) (i : Nat) : s.activateScale i = none := by
  unfold State.activateScale
  split
  · rw [ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨-, hl⟩, -⟩
    omega
  · rfl

/-- **发动到灵摆区的条件**：那张手卡是灵摆怪兽卡，在主要阶段，灵摆区不到两张，这回合能发动这个卡名的卡，
没有「不能发动魔法卡」的限制（开放状态、回合玩家有优先权见 `State.step_scale`） -/
theorem State.activateScale_isSome {s : State} {i : Nat} :
    (s.activateScale i).isSome = true ↔ ∃ c, s.me.hand[i]? = some c ∧ c.isPendulum = true ∧ s.isMain = true ∧
      s.me.pzone.length < 2 ∧ s.me.locked.contains c.name = false ∧ s.gagged .mine (.spell false) = false := by
  constructor
  · intro h
    cases hx : s.activateScale i with
    | none => rw [hx] at h; contradiction
    | some x =>
      obtain ⟨c, h1, h2, h3, h4, h5, h6, -⟩ := State.activateScale_spec hx
      exact ⟨c, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨c, h1, h2, h3, h4, h5, h6⟩
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h5
    simp [State.activateScale, h1, h2, h3, h4, h6]
    exact fun h => h5 _ h rfl

/-- **发动到灵摆区是魔法卡的发动**：之后对手可以用「魔法卡发动时」「对方发动魔法卡时」「对方发动魔法陷阱卡时」的卡
连锁，「陷阱卡发动时」的卡不行 -/
theorem State.activateScale_spell {s x : State} {i : Nat} (h : s.activateScale i = some x) :
    x.triggerOk .opp .spellActivated = true ∧ x.triggerOk .opp .oppSpell = true ∧
      x.triggerOk .opp .oppSpellTrap = true ∧ x.triggerOk .opp .oppTrap = false ∧
      x.triggerOk .opp .trapActivated = false := by
  obtain ⟨c, -, -, -, -, -, -, rfl⟩ := State.activateScale_spec h
  simp [State.triggerOk]

/-- **只能在开放状态下发动到灵摆区**：没有响应窗口（所以也没有连锁），回合玩家有优先权，没有要处理的诱发效果；
对手不能这样发动，也不能作为连锁 2 以上发动 -/
theorem State.step_scale {s x : State} {i : Nat} (h : s.stepCore (.scale i) = some x) :
    s.window = none ∧ s.priority = .mine ∧ s.pending = [] ∧ s.activateScale i = some x := by
  obtain ⟨h1, h2, h3, h4⟩ := State.stepCore_turn h rfl
  exact ⟨h2, h3, h1, by simpa [State.turnAction] using h4⟩

/-- **发动到灵摆区的结算**：没有被无效的话，结算之后这张卡表侧表示在自己的灵摆区（加在最后），
不送去墓地，也不加入额外卡组 -/
theorem State.resolveBody_scale {s : State} {neg : List Nat} {pos : Nat} {l : Link} {c : Card}
    (hw : l.who = .mine) (hc : l.card = some c) (hp : c.isPendulum = true) (he : l.effect = .nothing)
    (hr : l.ref = none) (ht : l.trig = none) (hm : l.mon = none) (hg : s.gameOver = false) (hn : pos ∉ neg)
    (hi : l.isTrap = false) :
    (s.resolveBody neg pos l).1.me.pzone = s.me.pzone ++ [c] ∧
      (s.resolveBody neg pos l).1.me.grave = s.me.grave ∧
      (s.resolveBody neg pos l).1.me.extraUp = s.me.extraUp := by
  obtain ⟨who, card, effect, speed, isTrap, ref, src, trig, after, mon, onSummon, oath, negated⟩ := l
  simp only at hw hc he hr ht hm hi
  subst hw hc he hr ht hm hi
  have hk : c.kind.isField = false := by
    unfold Card.isPendulum at hp; unfold CardKind.isField; split at hp <;> simp_all
  simp only [State.resolveBody, hg, hn, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, State.monNegated,
    State.resolveOn, Effect.soleMon, Option.any_none, State.resolve, State.settle, State.attachTo, hp, Bool.or_true,
    Effect.grabs,
    State.place, hk, State.lift, State.unlift, Link.ownOath, State.trapNegated, Bool.false_and, State.spareFoe,
    Option.any_some]
  by_cases hsp : c.oath.spSelf = true ∧ c.oath ∈ s.me.oaths <;> cases hmc : c.mercy <;>
    simp [hsp, State.modifyPlayer, State.player, Side.other, Player.pzone, hp]

/-- **发动到灵摆区被无效**：这张卡还在连锁上，不算场上的卡，所以被破坏之后送去墓地，不加入额外卡组
（是灵摆怪兽卡也一样）；灵摆区（魔法与陷阱区）不变 -/
theorem State.resolveBody_scale_negated {s : State} {neg : List Nat} {pos : Nat} {l : Link} {c : Card}
    (hw : l.who = .mine) (hc : l.card = some c) (_hp : c.isPendulum = true) (hn : pos ∈ neg) :
    (s.resolveBody neg pos l).1.me.grave = s.me.grave ++ [c] ∧
      (s.resolveBody neg pos l).1.me.extraUp = s.me.extraUp ∧
      (s.resolveBody neg pos l).1.me.spellTraps = s.me.spellTraps := by
  obtain ⟨who, card, effect, speed, isTrap, ref, src, trig, after, mon, onSummon, oath, negated⟩ := l
  simp only at hw hc
  subst hw hc
  simp [State.resolveBody, hn, State.skipLink, State.modifyPlayer, State.addPending]

/-! ## 得到控制权 -/

/-- 心变、洗脑、恶魔驯服者、精神操作这些（不是灵使、外界异物、剑斗调教）：发动时写的位置要放得下 -/
theorem State.takeRoom_eq (s : State) (to : Side) (m : Monster) {h : Take} (h1 : h.how ≠ .hold)
    (h2 : h.how ≠ .direct) (h3 : h.full = false) (z : Zone) : s.takeRoom to m h z = s.roomFor to m z := by
  simp [State.takeRoom, h1, h2, h3]

/-- **得到控制权的对象**（心变、洗脑、恶魔驯服者、灵使、No.11 巨眼……）：只能以对方场上（紫炎的间者 `TakeHow.give`：自己
场上）满足条件（`MonsterFilter`、`Take.only`：可以通常召唤、盖放的，攻击力、守备力是 0 的，里侧守备表示的）、
控制权能变更（`Monster.steady`）的怪兽为对象，得到它的一方要放得下（`State.takeRoom`）；记住的是那只怪兽的编号 -/
theorem State.refFor_control {s : State} {who side : Side} {f : MonsterFilter} {h : Take} {i : Nat} {z : Zone}
    {r : Option Ref} (hr : s.refFor who (.control f h) (some (.take side i z)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ side = (if h.how == .give then who else who.other) ∧
      f.matches who side m = true ∧ s.takeIf side m h.only = true ∧ m.steady = false ∧
      s.takeRoom side.other m h z = true ∧ r = some (.take m.id z) := by
  simp only [State.refFor] at hr
  generalize (if (h.how == .give) = true then who else who.other) = old at hr ⊢
  split at hr
  · rename_i m hm
    split at hr
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
      exact ⟨m, hm, h1, h2, h3, h4, h5, (Option.some.inj hr).symm⟩
    · contradiction
  · contradiction

/-- 不能以自己场上的怪兽为对象 -/
theorem State.refFor_control_own (s : State) (who : Side) (f : MonsterFilter) (h : Take) (hh : h.how ≠ .give)
    (i : Nat) (z : Zone) : s.refFor who (.control f h) (some (.take who i z)) = none := by
  cases hr : s.refFor who (.control f h) (some (.take who i z)) with
  | none => rfl
  | some r =>
    obtain ⟨_, -, hs, -⟩ := State.refFor_control hr
    cases who <;> simp [Side.other, hh] at hs

/-- 紫炎的间者只能以自己场上的怪兽为对象 -/
theorem State.refFor_give (s : State) (who : Side) (f : MonsterFilter) (h : Take) (hh : h.how = .give) (i : Nat)
    (z : Zone) : s.refFor who (.control f h) (some (.take who.other i z)) = none := by
  cases hr : s.refFor who (.control f h) (some (.take who.other i z)) with
  | none => rfl
  | some r =>
    obtain ⟨_, -, hs, -⟩ := State.refFor_control hr
    cases who <;> simp [Side.other, hh] at hs

/-- **控制权不能变更的怪兽**（植物狮子、奇袭的又佐：表侧表示、效果没有被无效的时候）不能成为得到控制权的效果的对象 -/
theorem State.refFor_control_steady (s : State) (who side : Side) (f : MonsterFilter) (h : Take) {i : Nat} (z : Zone)
    {m : Monster} (hm : (s.player side).monsters[i]? = some m) (hs : m.steady = true) :
    s.refFor who (.control f h) (some (.take side i z)) = none := by
  cases hr : s.refFor who (.control f h) (some (.take side i z)) with
  | none => rfl
  | some r =>
    obtain ⟨m', hm', -, -, -, h4, -⟩ := State.refFor_control hr
    rw [hm] at hm'
    cases hm'
    rw [hs] at h4
    contradiction

/-- 里侧表示、效果被无效的话，控制权能变更 -/
theorem Monster.steady_iff (m : Monster) : m.steady = true ↔ m.spec.steady = true ∧ m.faceUp = true := by
  simp [Monster.steady]

theorem Monster.negate_steady (m : Monster) : m.negate.steady = false := rfl

/-- **结算时控制权不能变更的怪兽**（`State.handOver`）：什么也不发生 -/
theorem State.handOver_steady {s : State} {to : Side} {id : Nat} {m : Monster}
    (hm : (s.player to.other).monster? id = some m) (hs : m.steady = true) (z : Option Zone) (w : Bool) :
    s.handOver to id z w = s := by
  simp [State.handOver, hm, hs]

/-- 不在对方场上的话什么也不发生 -/
theorem State.handOver_gone {s : State} {to : Side} {id : Nat} (hm : (s.player to.other).monster? id = none)
    (z : Option Zone) (w : Bool) : s.handOver to id z w = s := by
  simp [State.handOver, hm]

/-- **控制权转移**：写着的位置放得下的话，那只怪兽从对方的怪兽区移到那里（`State.takeMonster`） -/
theorem State.handOver_room {s : State} {to : Side} {id : Nat} {m : Monster} {z : Zone}
    (hm : (s.player to.other).monster? id = some m) (hs : m.steady = false) (hz : s.roomFor to m z = true)
    (w : Bool) : s.handOver to id (some z) w = s.takeMonster to m z := by
  simp [State.handOver, hm, hs, hz]

/-- **放不下的话被规则破坏**（ygopro 的 `get_control`：`REASON_RULE`；`Monster.byRule`）：离开原来的控制者的场上，
也没有到另一方的场上 -/
theorem State.handOver_full {s : State} {to : Side} {id : Nat} {m : Monster} {z : Option Zone}
    (hm : (s.player to.other).monster? id = some m) (hs : m.steady = false)
    (hz : ∀ z' ∈ z.toList ++ m.takeZones, s.roomFor to m z' = false) :
    ((s.handOver to id z).player to).monsters = (s.player to).monsters ∧
      ∀ x ∈ ((s.handOver to id z).player to.other).monsters, x.id ≠ id := by
  have hf : (z.toList ++ m.takeZones).find? (s.roomFor to m) = none := by
    rw [List.find?_eq_none]
    exact fun z' hz' => by simp [hz z' hz']
  simp only [State.handOver, hm, hs, Bool.false_eq_true, ↓reduceIte, hf]
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
  constructor
  · cases to <;> simp [Side.other, State.updateMonster, State.modifyPlayer, State.player]
  · intro x hx
    simp only [↓reduceIte] at hx
    simpa using (List.mem_filter.1 hx).2

/-- **得到控制权的结算**（心变、No.11 巨眼……）：对象还在对方场上、控制权能变更、（要再看条件的话）还满足条件、
自己的怪兽区放得下的话，它从对方的怪兽区移到自己的怪兽区最后（编号不变，`Monster.taken`） -/
theorem State.resolve_control {s : State} {who : Side} {f : MonsterFilter} {h : Take} {id : Nat} {z : Zone}
    {m : Monster} (hh : h.how = .plain) (hm : (s.player who.other).monster? id = some m) (hs : m.steady = false)
    (hc : h.loose = true ∨ (f.matches who who.other m = true ∧ s.takeIf who.other m h.only = true))
    (hz : s.roomFor who m z = true) (hu : ∀ x ∈ (s.player who).monsters, x.id ≠ id) :
    ((s.resolve who (.control f h) (some (.take id z))).player who).monsters =
        (s.player who).monsters ++ [{ m.taken z with grips := [] }] ∧
      ((s.resolve who (.control f h) (some (.take id z))).player who.other).monsters =
        (s.player who.other).monsters.filter (·.id != id) := by
  have hid : m.id = id := by simpa using List.find?_some hm
  have hoo : who.other.other = who := by cases who <;> rfl
  have hc' : (!h.again || (f.matches who who.other m && s.takeIf who.other m h.only)) = true := by
    rcases hc with hl | ⟨h1, h2⟩
    · simp [Take.again, hl]
    · simp [h1, h2]
  have hmap : (s.player who).monsters.map (fun x => if x.id = id then ({ x with grips := [] } : Monster) else x) =
      (s.player who).monsters := by
    refine List.map_congr_left (g := fun x => x) (fun x hx => ?_) |>.trans (List.map_id' _)
    simp [hu x hx]
  have hg : (TakeHow.plain == TakeHow.give) = false := rfl
  have hh' : (TakeHow.plain != TakeHow.hold) = true := rfl
  simp only [State.resolve, hh, hg, Bool.false_eq_true, ↓reduceIte, hm, hc', hh', Bool.true_or, Bool.and_true, hoo,
    State.handOver_room hm hs hz, State.takeMonster]
  have hmk : h.mark who who.other (Option.bind none Source.id) = fun x => { x with grips := [] } := by
    funext x; simp [Take.mark, hh]
  rw [hmk]
  cases who <;>
    simp only [State.modifyPlayer, State.player, Side.other, State.updateMonster, List.map_append] at hmap ⊢ <;>
    simp [hmap, Monster.taken, hid]

/-- **对象不在了**：对象已经不在那一方场上（被破坏、回到手卡，或者已经被连锁上的另一张心变拿走了控制权）的话什么都不做 -/
theorem State.resolve_control_gone {s : State} {who : Side} {f : MonsterFilter} {h : Take} {id : Nat} {z : Zone}
    (x : Option Source) (hm : (s.player (if h.how == .give then who else who.other)).monster? id = none) :
    s.resolve who (.control f h) (some (.take id z)) x = s := by
  simp only [State.resolve, hm]

/-- **不再满足条件**：结算时要再看条件的效果（`Take.again`），对象不再满足条件（比如洗脑的对象被月之书变成了里侧表示、
爬虫妖蛇的对象的攻击力不再是 0）的话什么都不做 -/
theorem State.resolve_control_unmatched {s : State} {who : Side} {f : MonsterFilter} {h : Take} {id : Nat}
    {z : Zone} {m : Monster} (x : Option Source) (hh : h.again = true)
    (hm : (s.player who.other).monster? id = some m)
    (hc : (f.matches who who.other m && s.takeIf who.other m h.only) = false) :
    s.resolve who (.control f h) (some (.take id z)) x = s := by
  have hp : h.how = .plain := by
    simp only [Take.again, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1
  simp [State.resolve, hp, hm, hc, hh, show (TakeHow.plain == TakeHow.give) = false from rfl]

/-- **灵使离场了的话**（`TakeHow.hold`）：结算时这张卡已经不是表侧表示在场上的话，什么都不做 -/
theorem State.resolve_control_unheld {s : State} {who : Side} {f : MonsterFilter} {h : Take} {id n : Nat} {z : Zone}
    {x : Source} (hh : h.how = .hold) (hn : x.id = some n) (hu : s.isUp n = false) :
    s.resolve who (.control f h) (some (.take id z)) (some x) = s := by
  simp only [State.resolve, hh, Option.bind_some, hn, Option.any_some, hu]
  split <;> simp

/-- **灵使**：得到控制权的怪兽记着「只要灵使表侧表示在场上」和原来的控制者（`Monster.hook`） -/
theorem Take.mark_hold {h : Take} (hh : h.how = .hold) (to old : Side) (n : Nat) (m : Monster) (hg : m.grips = []) :
    (h.mark to old (some n) m).grips = [(to, some n), (old, none)] := by
  simp [Take.mark, hh, Monster.hook, hg]

/-- 灵使还表侧表示在场上：控制权还是得到它的一方的，什么也不变 -/
theorem State.loosen_held {s : State} {to old : Side} {n : Nat} {m : Monster}
    (hg : m.grips = [(to, some n), (old, none)]) (hu : s.isUp n = true) :
    s.loosen to m = m ∧ m.heldBy to = true := by
  have h1 : m.grips.filter (fun g => g.2.all s.isUp) = m.grips := by simp [hg, hu]
  have h2 : m.heldBy to = true := by simp [Monster.heldBy, hg]
  refine ⟨?_, h2⟩
  have h3 : ({ m with grips := m.grips.filter (fun g => g.2.all s.isUp) } : Monster) = m := by rw [h1]
  have h4 : m.tidy = m := by simp [Monster.tidy, hg]
  unfold State.loosen
  simp only [h3, h2, h4, ↓reduceIte]

/-- **灵使离场、变成里侧表示**：控制权该回到原来的控制者（`State.regrip` 把它交回去，`State.handOver`） -/
theorem State.loosen_lost {s : State} {to old : Side} {n : Nat} {m : Monster} (hne : old ≠ to)
    (hg : m.grips = [(to, some n), (old, none)]) (hu : s.isUp n = false) :
    (s.loosen to m).grips = [(old, none)] ∧ (s.loosen to m).heldBy old = true := by
  have h1 : m.grips.filter (fun g => g.2.all s.isUp) = [(old, none)] := by simp [hg, hu]
  unfold State.loosen
  simp [h1, Monster.heldBy, hne]

/-! `Monster.doze`（二重怪兽变回没有再度召唤的样子）只动卡的样子（`Monster.spec`、`Monster.base`、`Monster.asleep`、
`Monster.made`），别的不变 -/
@[simp] theorem Monster.doze_grips (m : Monster) : m.doze.grips = m.grips := rfl
@[simp] theorem Monster.doze_noRelease (m : Monster) : m.doze.noRelease = m.noRelease := rfl
@[simp] theorem Monster.doze_noTribute (m : Monster) : m.doze.noTribute = m.noTribute := rfl
@[simp] theorem Monster.doze_direct (m : Monster) : m.doze.direct = m.direct := rfl
@[simp] theorem Monster.doze_comboed (m : Monster) : m.doze.comboed = m.comboed := rfl
@[simp] theorem Monster.doze_twice (m : Monster) : m.doze.twice = m.twice := rfl
@[simp] theorem Monster.doze_limit (m : Monster) : m.doze.limit = m.limit := rfl
@[simp] theorem Monster.doze_wards (m : Monster) : m.doze.wards = m.wards := rfl
@[simp] theorem Monster.doze_immunes (m : Monster) : m.doze.immunes = m.immunes := rfl
@[simp] theorem Monster.doze_atkBonus (m : Monster) : m.doze.atkBonus = m.atkBonus := rfl
@[simp] theorem Monster.doze_atkLoss (m : Monster) : m.doze.atkLoss = m.atkLoss := rfl
@[simp] theorem Monster.doze_onceUsed (m : Monster) : m.doze.onceUsed = m.onceUsed := rfl
@[simp] theorem Monster.doze_posChanged (m : Monster) : m.doze.posChanged = m.posChanged := rfl
@[simp] theorem Monster.doze_attacks (m : Monster) : m.doze.attacks = m.attacks := rfl
@[simp] theorem Monster.doze_faceUp (m : Monster) : m.doze.faceUp = m.faceUp := rfl
@[simp] theorem Monster.doze_isLink (m : Monster) : m.doze.spec.isLink = m.spec.isLink := by
  unfold Monster.doze
  cases m.spec.gemini && m.base.isNone <;> rfl
theorem Monster.doze_made (m : Monster) (h : m.made = none) : m.doze.made = none := by simp [Monster.doze, h]

/-- 变成里侧表示的话，靠卡得到的控制权作废，不能解放、可以直接攻击这些也消失（`Monster.turnSet`；月之书也一样） -/
theorem Monster.turnSet_grips (m : Monster) (h : m.faceUp = true) (hs : m.spec.canTurnSet = true) :
    m.turnSet.grips = m.grips.filter (·.2.isNone) ∧ m.turnSet.noRelease = false ∧ m.turnSet.noTribute = false ∧
      m.turnSet.direct = false := by
  simp [Monster.turnSet, h, hs]

/-- **一直有效的效果优先**：被灵使控制着的怪兽又被心变拿走的话，灵使的不算了，灵使离场也不回去 -/
theorem Take.mark_plain {h : Take} (hh : h.how ≠ .hold) (to old : Side) (n : Option Nat) (m : Monster) :
    (h.mark to old n m).grips = [] := by
  unfold Take.mark
  split <;> simp_all

/-- **精神操作**：那只怪兽这回合不能攻击、不能解放（上级召唤、仪式召唤、代价都不行） -/
theorem Take.mark_bound {h : Take} (hh : h.how = .bound) (to old : Side) (n : Option Nat) (m : Monster) :
    (h.mark to old n m).limit = .noAttack ∧ (h.mark to old n m).noTribute = true ∧
      (h.mark to old n m).noRelease = true := by
  simp [Take.mark, hh]

/-- **外界异物**：那只怪兽这回合可以直接攻击 -/
theorem Take.mark_direct {h : Take} (hh : h.how = .direct) (to old : Side) (n : Option Nat) (m : Monster) :
    (h.mark to old n m).direct = true := by
  simp [Take.mark, hh]

/-- 别的卡让它这回合可以直接攻击的怪兽（`Monster.direct`），对方场上有怪兽也能直接攻击（没有「不能直接攻击」的话） -/
theorem State.canDirect_direct (s : State) (a : Monster) (hl : a.limit ≠ .noDirect) (hb : a.directBarred = false)
    (hd : a.direct = true) : s.canDirect a = true := by
  simp [State.canDirect, hl, hb, hd]

/-- **不能解放的怪兽**不能作为代价解放（献身的觉悟这样的卡、起动效果） -/
theorem State.noRelease_cost {s : State} {i n : Nat} {f : MonsterFilter} {ts : List Nat}
    (h : s.ignTributesOk i (.tribute n f) ts = true) : ∀ m ∈ pickIdxs ts s.me.monsters, m.noRelease = false := by
  simp only [State.ignTributesOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact fun m hm => by simpa [Monster.payable] using (h.1.2 m hm).2

/-- 「把这张卡解放」的起动效果也一样 -/
theorem State.noRelease_self {s : State} {i : Nat} {ts : List Nat} {m : Monster} (hm : s.me.monsters[i]? = some m)
    (hn : m.noRelease = true) : s.ignTributesOk i (.self) ts = false := by
  simp [State.ignTributesOk, Monster.payable, hm, hn]

/-- 不能解放的怪兽不能作为仪式召唤的解放 -/
theorem State.noRelease_ritual {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {hs fs : List Nat}
    (hok : s.ritualOk who f e i hs fs = true) :
    ∀ m ∈ pickIdxs fs (s.player who).monsters, m.noRelease = false := by
  unfold State.ritualOk at hok
  dsimp only at hok
  split at hok
  · split at hok
    · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
      exact hok.2
    · contradiction
  · contradiction

/-- **凭依的血魂的发动条件**：对方场上有满足条件、控制权能变更的怪兽，自己的主要怪兽区全部放得下 -/
theorem State.refFor_controlAll (s : State) (who : Side) (f : MonsterFilter) :
    (s.refFor who (.controlAll f) none).isSome = true ↔
      0 < ((s.player who.other).monsters.countP fun m => f.matches who who.other m && !m.steady) ∧
        mainCount (s.player who).monsters +
          ((s.player who.other).monsters.countP fun m => f.matches who who.other m && !m.steady) ≤ maxMonsters := by
  simp only [State.refFor]
  split
  · rename_i h
    simpa using h
  · rename_i h
    simpa using h

/-- 异次元的案内人：结算时还表侧表示在自己场上才把控制权交给对方 -/
theorem State.resolve_giveSelf_gone {s : State} {who : Side} {id : Nat} (x : Option Source)
    (h : ((s.player who).monster? id).any (·.faceUp) = false) :
    s.resolve who .giveSelf (some (.monster id)) x = s := by
  simp [State.resolve, h]

/-- 得到全部、把自己交给对方也是「安全」的效果 -/
theorem Effect.controlAll_safe (f : MonsterFilter) :
    (Effect.controlAll f).safe = true ∧ Effect.giveSelf.safe = true := ⟨rfl, rfl⟩

/-- **强夺的对象**：只能装备给对方场上控制权能变更、自己的怪兽区放得下的怪兽 -/
theorem State.refFor_grab {s : State} {who side : Side} {f : MonsterFilter} {i : Nat} {r : Option Ref}
    (h : s.refFor who (.attach f true) (some (.monster side i)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ side = who.other ∧ f.matches who side m = true ∧
      m.steady = false ∧ m.takeZones.any (s.roomFor who m) = true ∧ r = some (.monster m.id) := by
  simp only [State.refFor] at h
  split at h
  · rename_i m hm
    split at h
    · rename_i hok
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      exact ⟨m, hm, hok.2.1.1, hok.1, hok.2.1.2, hok.2.2, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

/-- **控制权转移不是召唤**：那只怪兽的编号、卡、表示形式、攻击次数、这回合召唤过没有、改变过表示形式没有、攻击力的上升、
「1 回合 1 次」用过没有、超量素材的张数都不变；持有者不变，所以「持有者是控制者的对手」反过来 -/
theorem Monster.taken_keeps (m : Monster) (z : Zone) :
    (m.taken z).id = m.id ∧ (m.taken z).spec = m.spec ∧ (m.taken z).pos = m.pos ∧
      (m.taken z).attacks = m.attacks ∧ (m.taken z).summoned = m.summoned ∧
      (m.taken z).posChanged = m.posChanged ∧ (m.taken z).atkBonus = m.atkBonus ∧
      (m.taken z).onceUsed = m.onceUsed ∧ (m.taken z).xyzMats.length = m.xyzMats.length ∧
      (m.taken z).foreign = !m.foreign ∧ (m.taken z).zone = z := by
  simp [Monster.taken]

/-- 再转移一次控制权，就回到原来的样子（除了位置） -/
theorem Monster.taken_taken (m : Monster) (z z' : Zone) : (m.taken z).taken z' = { m with zone := z' } := by
  have h : ∀ l : List (Card × Bool), (l.map fun x => (x.1, !x.2)).map (fun x => (x.1, !x.2)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Bool.not_not]; rw [ih]
  simp only [Monster.taken, Bool.not_not, h]

/-- **得到控制权是「安全」的效果**：潜力不分是哪一方的，结算不会让预算增加（`State.takeMonster_core`） -/
theorem Effect.control_safe (f : MonsterFilter) (h : Take) : (Effect.control f h).safe = true := rfl

/-- 得到控制权不动魔法与陷阱区：装备在那只怪兽身上的卡还在原来的控制者那边，还连着它（编号不变，见 `State.ZonesOk.takeMonster`） -/
theorem State.takeMonster_spellTraps (s : State) (who side : Side) (m : Monster) (z : Zone) :
    ((s.takeMonster who m z).player side).spellTraps = (s.player side).spellTraps := by
  cases who <;> cases side <;> rfl

/-! ## 交换控制权、停止攻击 -/

/-- 交换控制权的几种效果都是「安全」的：潜力不分是哪一方的（`State.swapMonsters_core`、`State.swapAll_core`、
`State.returnAll_core`） -/
theorem Effect.swap_safe (f g : MonsterFilter) (up stuck : Bool) :
    (Effect.swap f g up stuck).safe = true ∧ Effect.swapSelf.safe = true ∧ Effect.swapAll.safe = true ∧
      Effect.returnAll.safe = true ∧ Effect.direct.safe = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **交换控制权的对象**（强制切断、TG1-EM1、薰风的疾风 莉兹、念力跳跃者、超量逆转）：发动的一方场上满足 `f`、对方场上满足 `g`
的怪兽各 1 只，控制权都能变更，两只各自离开之后双方的怪兽区都放得下；记住的是编号和要放的位置 -/
theorem State.swapRef_spec {s : State} {who : Side} {f g : MonsterFilter} {i j : Nat} {z w : Zone} {r : Ref}
    (h : s.swapRef who f g i z j w = some r) :
    ∃ m n, s.me.monsters[i]? = some m ∧ s.opp.monsters[j]? = some n ∧ m.steady = false ∧ n.steady = false ∧
      s.swapRoom .opp m n z = true ∧ s.swapRoom .mine n m w = true ∧
      (if who = .mine then f else g).matches who .mine m = true ∧
      (if who = .mine then g else f).matches who .opp n = true ∧ r = .swap m.id z n.id w := by
  unfold State.swapRef at h
  split at h
  · rename_i m n hm hn
    rw [Option.ite_none_right_eq_some] at h
    · obtain ⟨hc, h⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
      exact ⟨m, n, hm, hn, h1, h2, h5, h6, h7, h8, (Option.some.inj h).symm⟩
  · contradiction

/-- **交换控制权的结算**：写着的位置都放得下的话，回合玩家的 `m` 到了对手的怪兽区最后，对手的 `n` 到了回合玩家的怪兽区最后
（`Monster.taken`、`Monster.swapped`），别的怪兽都不动 -/
theorem State.swapMonsters_room {s : State} {m n : Monster} {z w : Zone} {b : Bool} {x : Option Source}
    (hm : m.steady = false) (hn : n.steady = false) (hi : s.immune x .mine m = false)
    (hj : s.immune x .opp n = false) (hz : s.swapRoom .opp m n z = true) (hw : s.swapRoom .mine n m w = true)
    (hne : n.id ≠ m.id) (hu : ∀ y ∈ s.me.monsters, y.id ≠ n.id) (hv : ∀ y ∈ s.opp.monsters, y.id ≠ m.id) :
    (s.swapMonsters m z n w b x).me.monsters =
        s.me.monsters.filter (·.id != m.id) ++ [(n.taken w).swapped b] ∧
      (s.swapMonsters m z n w b x).opp.monsters =
        s.opp.monsters.filter (·.id != n.id) ++ [(m.taken z).swapped b] := by
  have key : ∀ (l : List Monster) (k : Nat) (g : Monster → Monster), (∀ y ∈ l, y.id ≠ k) →
      l.map (fun y => if y.id = k then g y else y) = l := by
    intro l k g h
    refine (List.map_congr_left (g := fun y => y) fun y hy => ?_).trans (List.map_id' _)
    simp [h y hy]
  have hu' := key (s.me.monsters.filter (·.id != m.id)) n.id (Monster.swapped b)
    fun y hy => hu y (List.mem_filter.1 hy).1
  have hv' := key (s.opp.monsters.filter (·.id != n.id)) m.id (Monster.swapped b)
    fun y hy => hv y (List.mem_filter.1 hy).1
  simp only [State.swapMonsters, hm, hn, hi, hj, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.find?_cons_of_pos hz, List.find?_cons_of_pos hw]
  have e1 : (n.taken w).id = n.id := rfl
  have e2 : (m.taken z).id = m.id := rfl
  constructor <;>
    simp only [State.takeMonster, State.updateMonster, State.modifyPlayer, Side.other, List.filter_append,
      List.map_append, beq_iff_eq, hu', hv'] <;>
    simp [e1, e2, hne]

/-- **有一边放不下的话整个不处理**（ygopro 的 `field::swap_control`）：不会只换一只，也不会破坏 -/
theorem State.swapMonsters_full {s : State} {m n : Monster} {z w : Zone} {b : Bool} {x : Option Source}
    (h : (∀ z' ∈ z :: m.takeZones, s.swapRoom .opp m n z' = false) ∨
      ∀ w' ∈ w :: n.takeZones, s.swapRoom .mine n m w' = false) : s.swapMonsters m z n w b x = s := by
  unfold State.swapMonsters
  split
  · rfl
  · rcases h with h | h
    · have : (z :: m.takeZones).find? (s.swapRoom .opp m n) = none := by
        rw [List.find?_eq_none]; intro y hy; simp [h y hy]
      simp [this]
    · have : (w :: n.takeZones).find? (s.swapRoom .mine n m) = none := by
        rw [List.find?_eq_none]; intro y hy; simp [h y hy]
      rw [this]
      split
      · contradiction
      · rfl

/-- 有一只的控制权不能变更（植物狮子、奇袭的又佐）、不受那个效果影响的话，也整个不处理 -/
theorem State.swapMonsters_unable {s : State} {m n : Monster} {z w : Zone} {b : Bool} {x : Option Source}
    (h : m.steady = true ∨ n.steady = true ∨ s.immune x .mine m = true ∨ s.immune x .opp n = true) :
    s.swapMonsters m z n w b x = s := by
  unfold State.swapMonsters
  rcases h with h | h | h | h <;> simp [h]

/-- **有一只已经不在场上，或者两只已经是同一方控制的话，什么都不做** -/
theorem State.swapPair_gone {s : State} {a b : Nat} {z w : Zone} {up stuck : Bool} {x : Option Source}
    (h1 : s.me.monster? a = none ∨ s.opp.monster? b = none)
    (h2 : s.me.monster? b = none ∨ s.opp.monster? a = none) : s.swapPair a z b w up stuck x = s := by
  unfold State.swapPair
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [h1, h2]
  all_goals
    repeat' split
    all_goals first | rfl | contradiction

/-- **要两只都表侧表示的**（念力跳跃者，`up`）：有一只变成了里侧表示的话什么都不做 -/
theorem State.swapPair_faceDown {s : State} {a b : Nat} {z w : Zone} {stuck : Bool} {x : Option Source} {m n : Monster}
    (hm : s.me.monster? a = some m) (hn : s.opp.monster? b = some n) (hf : (m.faceUp && n.faceUp) = false) :
    s.swapPair a z b w true stuck x = s := by
  simp only [State.swapPair, hm, hn, hf, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- **交换控制权不是召唤**：编号、卡、表示形式、攻击过的次数、攻击力的上升都不变；以前靠卡（灵使、强夺）的控制权不算了；
`stuck`（念力跳跃者）的话这回合不能再改变表示形式 -/
theorem Monster.swapped_keeps (b : Bool) (m : Monster) (z : Zone) :
    ((m.taken z).swapped b).id = m.id ∧ ((m.taken z).swapped b).spec = m.spec ∧
      ((m.taken z).swapped b).pos = m.pos ∧ ((m.taken z).swapped b).attacks = m.attacks ∧
      ((m.taken z).swapped b).atkBonus = m.atkBonus ∧ ((m.taken z).swapped b).grips = [] ∧
      ((m.taken z).swapped b).foreign = !m.foreign ∧ ((m.taken z).swapped b).posChanged = (m.posChanged || b) := by
  simp [Monster.taken, Monster.swapped]

/-- **对调英雄的发动条件**：双方场上的怪兽数量相同、至少 1 只，全部能变更控制权 -/
theorem State.refFor_swapAll {s : State} {who : Side} {r : Option Ref} (h : s.refFor who .swapAll none = some r) :
    s.me.monsters ≠ [] ∧ s.me.monsters.length = s.opp.monsters.length ∧
      (∀ m ∈ s.me.monsters ++ s.opp.monsters, m.steady = false) ∧ r = none := by
  simp only [State.refFor] at h
  split at h
  · rename_i hc
    simp only [State.swapAllOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
      List.all_eq_true] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.2, (Option.some.inj h).symm⟩
  · contradiction

/-- **全部交换的结算**：双方的怪兽整个互换，编号的顺序不变 -/
theorem State.swapAll_ids {s : State} {x : Option Source} (h : s.swapAllOk = true)
    (hi : ∀ m ∈ s.me.monsters, s.immune x .mine m = false) (hj : ∀ m ∈ s.opp.monsters, s.immune x .opp m = false) :
    (s.swapAll x).me.monsters.map (·.id) = s.opp.monsters.map (·.id) ∧
      (s.swapAll x).opp.monsters.map (·.id) = s.me.monsters.map (·.id) := by
  have h1 : s.me.monsters.any (s.immune x .mine) = false := by
    rw [List.any_eq_false]; intro m hm; simp [hi m hm]
  have h2 : s.opp.monsters.any (s.immune x .opp) = false := by
    rw [List.any_eq_false]; intro m hm; simp [hj m hm]
  have key : ∀ l : List Monster, (crossed l).map (·.id) = l.map (·.id) := by
    intro l
    unfold crossed
    rw [List.map_map]
    show l.zipIdx.map ((·.id) ∘ Prod.fst) = l.map (·.id)
    rw [← List.map_map, List.zipIdx_map_fst]
  simp only [State.swapAll, h, h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨key _, key _⟩

/-- 结算时条件不成立了（数量不同了、有控制权不能变更的），或者有不受影响的怪兽的话，一只都不换 -/
theorem State.swapAll_none {s : State} {x : Option Source}
    (h : s.swapAllOk = false ∨ s.me.monsters.any (s.immune x .mine) = true ∨
      s.opp.monsters.any (s.immune x .opp) = true) : s.swapAll x = s := by
  unfold State.swapAll
  rcases h with h | h | h <;> simp [h]

/-- **所有者的刻印的发动条件**：场上有控制者不是持有者的怪兽 -/
theorem State.refFor_returnAll (s : State) (who : Side) :
    (s.refFor who .returnAll none).isSome = true ↔ ∃ m ∈ s.me.monsters ++ s.opp.monsters, m.foreign = true := by
  rw [← List.any_eq_true]
  simp only [State.refFor]
  split <;> rename_i h <;> simp [h]

/-- **持有者**：控制者不是持有者的话是对方；所有者的刻印之后，不靠卡的控制权的记录都变成持有者的（`Monster.homeward`） -/
theorem Monster.homeward_grips {m : Monster} {side : Side} {g : Side × Option Nat} (hg : g ∈ (m.homeward side).grips) :
    g ∈ m.grips ∨ g = (m.owner side, none) := by
  simp only [Monster.homeward, List.mem_map] at hg
  obtain ⟨a, ha, he⟩ := hg
  split at he
  · exact Or.inr he.symm
  · exact Or.inl (he ▸ ha)

/-- **可以直接攻击**（机动城的齿轮巨人，`Effect.direct`）：发动的怪兽自己，对方场上有怪兽也能直接攻击
（`State.canDirect_direct`） -/
theorem State.resolve_direct {s : State} {who : Side} {id : Nat} {m : Monster} (hm : m ∈ s.me.monsters)
    (hid : m.id = id) (hf : m.faceUp = true) :
    { m with direct := true } ∈ (s.resolve who .direct (some (.monster id))).me.monsters := by
  simp only [State.resolve, State.updateMonster, State.modifyPlayer, List.mem_map]
  exact ⟨m, hm, by simp [hid, hf]⟩

/-- **支付基本分的起动效果**（力量注射师、机动城的齿轮巨人）：基本分不少于要支付的才能发动，不选别的卡 -/
theorem State.ignTributesOk_payLP {s : State} {i n : Nat} {ts : List Nat} :
    s.ignTributesOk i (.payLP n) ts = true ↔ ts = [] ∧ n ≤ s.me.lp := by
  simp [State.ignTributesOk, Cost.ok]

/-- **手卡回到卡组最下面的代价**（薰风的疾风 莉兹）：选 `n` 张满足 `f` 的手卡；它们不送去墓地，手卡和卡组的总数不变 -/
theorem Cost.pay_bottom (n : Nat) (f : CardFilter) (p : Player) (d : List Nat) :
    ((Cost.bottom n f).pay d p).grave = p.grave ∧ ((Cost.bottom n f).pay d p).hand = dropIdxs d p.hand ∧
      ((Cost.bottom n f).pay d p).deck = p.deck ++ pickIdxs d p.hand := ⟨rfl, rfl, rfl⟩

/-- **停止攻击只看伤害步骤之前**（`State.stopAttack`）：进入了伤害步骤的攻击不会因此停止 -/
theorem State.stopAttack_later {s : State} {b : Attack} (hb : s.battle = some b) (hs : b.step ≠ .declared) :
    s.stopAttack = s := by
  have : (b.step == AttackStep.declared) = false := by simpa using hs
  simp [State.stopAttack, hb, this]

/-- 攻击的怪兽还能进行攻击的话，攻击不停止 -/
theorem State.stopAttack_able {s : State} {b : Attack} {m : Monster} (hb : s.battle = some b)
    (hm : s.me.monster? b.attacker = some m) (ha : s.attackable .mine m = true) : s.stopAttack = s := by
  simp [State.stopAttack, hb, hm, ha]

/-- **攻击停止**：伤害步骤之前，攻击的怪兽不在自己场上了（离场、控制权变了），或者不能进行攻击了（不是攻击表示、被六芒星之咒缚
束缚了）的话，这次攻击记下「停止了」（`Attack.stopped`） -/
theorem State.stopAttack_marks {s : State} {b : Attack} (hb : s.battle = some b) (hs : b.step = .declared)
    (h : ∀ m, s.me.monster? b.attacker = some m → s.attackable .mine m = false) :
    s.stopAttack.battle = some { b with stopped := true } := by
  have : (s.me.monster? b.attacker).any (s.attackable .mine) = false := by
    cases hm : s.me.monster? b.attacker with
    | none => rfl
    | some m => simp [h m hm]
  simp [State.stopAttack, hb, hs, this]

/-- **停止了的攻击不再继续**，之后攻击的怪兽回到自己场上、变回攻击表示也一样：不进行伤害步骤（`State.afterChain`） -/
theorem State.attackValid_stopped (s : State) {b : Attack} (h : b.stopped = true) : s.attackValid b = false := by
  simp [State.attackValid, h]

/-- 不是攻击表示的怪兽不能进行攻击 -/
theorem State.attackable_position {s : State} {side : Side} {m : Monster} (h : m.pos ≠ .attack) :
    s.attackable side m = false := by
  have : (m.pos == Position.attack) = false := by simpa using h
  simp [State.attackable, this]

/-- **攻击已经停止、已经无效的话，次元幽闭、炸裂装甲什么都不做**（`aim`，取攻击的怪兽为对象的） -/
theorem State.resolve_removeAttacker_stopped {s : State} (who : Side) (banish : Bool) (burn id : Nat)
    (h : ∀ b, s.battle = some b → b.attacker = id → b.stopped = true) (x : Option Source) :
    s.resolve who (.removeAttacker banish burn true) (some (.monster id)) x = s := by
  have : (s.battle.any fun b => b.attacker == id && !b.stopped) = false := by
    cases hb : s.battle with
    | none => rfl
    | some b =>
      by_cases hi : b.attacker = id
      · simp [h b hb hi]
      · simp [hi]
  simp [State.resolve, this]

/-! ## 衍生物 -/

/-- **衍生物的发动条件**（替罪羊、迷途的羔羊、动态密码、竹头木屑）：特殊召唤到的那一方（`opp` 为真时是对方）的主要怪兽区
放得下 `n` 只，这回合能特殊召唤这种衍生物（`State.maySpecial`：比如替罪羊发动之后，别的卡的效果不能特殊召唤；
场上有虚无魔人的话也不能） -/
theorem State.refFor_tokens (s : State) (who : Side) (t : TokenSpec) (n : Nat) (opp : Bool) :
    (s.refFor who (.tokens t n opp) none).isSome = true ↔
      mainCount (s.player (if opp then who.other else who)).monsters + n ≤ maxMonsters ∧
        s.maySpecial who t.card .effect = true := by
  simp only [State.refFor]
  split <;> rename_i h <;> simp only [State.tokensOk, Bool.and_eq_true, decide_eq_true_eq] at h <;> simp [h]

/-- **衍生物的结算**：还放得下、还能特殊召唤的话，`n` 只衍生物放在那一方的怪兽区最后（编号接着 `nextId`），
特殊召唤记在发动的一方 -/
theorem State.resolve_tokens {s : State} {who : Side} {t : TokenSpec} {n : Nat} {opp : Bool} {r : Option Ref}
    (h : s.tokensOk who t n opp = true) :
    s.resolve who (.tokens t n opp) r = s.addTokens who (if opp then who.other else who) t n := by
  cases r with
  | none => simp [State.resolve, h]
  | some x => cases x <;> simp [State.resolve, h]

/-- 特殊召唤衍生物之后：那一方的怪兽区最后多了 `n` 只衍生物，特殊召唤的一方记下 `n` 次特殊召唤 -/
theorem State.addTokens_monsters (s : State) (who side : Side) (t : TokenSpec) (n : Nat) :
    ((s.addTokens who side t n).player side).monsters =
        (s.player side).monsters ++ (List.range n).map (fun k => t.monster (s.nextId + k) (side != who)) ∧
      ((s.addTokens who side t n).player who).specials =
        (s.player who).specials ++ List.replicate n ⟨t.card, .effect⟩ ∧
      ((s.addTokens who side t n).player side.other).monsters = (s.player side.other).monsters := by
  unfold State.addTokens
  cases side <;> cases who <;> simp [State.modifyPlayer, State.player, Side.other]

/-- **不满足的话一只都不特殊召唤**：结算时放不下（比如连锁上的效果先占了怪兽区）或者不能特殊召唤了的话什么都不做 -/
theorem State.resolve_tokens_none {s : State} {who : Side} {t : TokenSpec} {n : Nat} {opp : Bool} {r : Option Ref}
    (h : s.tokensOk who t n opp = false) : s.resolve who (.tokens t n opp) r = s := by
  cases r with
  | none => simp [State.resolve, h]
  | some x => cases x <;> simp [State.resolve, h]

/-- **衍生物的样子**：表侧守备表示的通常怪兽，这回合特殊召唤的，在主要怪兽区，数值是效果写的 -/
theorem TokenSpec.monster_facts (t : TokenSpec) (id : Nat) (f : Bool) :
    (t.monster id f).token = true ∧ (t.monster id f).pos = .defense ∧ (t.monster id f).summoned = true ∧
      (t.monster id f).zone = .main ∧ (t.monster id f).spec.normal = true ∧ (t.monster id f).spec.atk = t.atk ∧
      (t.monster id f).spec.dfn = t.dfn ∧ (t.monster id f).spec.level = t.level ∧
      (t.monster id f).noTribute = t.noTribute ∧ (t.monster id f).foreign = f := by
  simp [TokenSpec.monster, TokenSpec.spec]

/-- **衍生物离场时消失**：送去墓地（或者除外）的只有衍生物（没有超量素材）的话，双方的墓地、除外的卡、
额外卡组里表侧表示的卡都不变 -/
theorem State.toGrave_tokens (s : State) (side : Side) (ms : List Monster) (b d : Bool) (why : Gone := .released)
    (sd : Side) (ht : ∀ m ∈ ms, m.token = true) (hx : ∀ m ∈ ms, m.xyzMats = []) :
    ((s.toGrave side ms b d why).player sd).grave = (s.player sd).grave ∧
      ((s.toGrave side ms b d why).player sd).banished = (s.player sd).banished ∧
      ((s.toGrave side ms b d why).player sd).extraUp = (s.player sd).extraUp := by
  have h1 : ms.filter (!·.token) = [] := List.filter_eq_nil_iff.2 fun m hm => by simp [ht m hm]
  have h2 : ms.flatMap Monster.xyzMats = [] := List.flatMap_eq_nil_iff.2 fun m hm => hx m hm
  unfold State.toGrave
  simp only [h1, h2, List.filter_nil, List.map_nil]
  cases b <;> cases side <;> cases sd <;>
    simp [State.addPending, State.modifyPlayer, State.player, Side.other, Player.put, Player.bury]

/-- **回到手卡的衍生物也消失**：双方的手卡、额外卡组不变 -/
theorem State.toHand_tokens (s : State) (side : Side) (ms : List Monster) (sd : Side)
    (ht : ∀ m ∈ ms, m.token = true) :
    ((s.toHand side ms).player sd).hand = (s.player sd).hand ∧
      ((s.toHand side ms).player sd).extra = (s.player sd).extra := by
  have h1 : ms.filter (!·.token) = [] := List.filter_eq_nil_iff.2 fun m hm => by simp [ht m hm]
  unfold State.toHand
  simp only [h1, List.filter_nil, List.map_nil]
  cases side <;> cases sd <;>
    simp [State.modifyPlayer, State.player, Side.other, Player.takeBack, Player.bury]

/-- **衍生物不能作为超量素材** -/
theorem State.xyz_not_token {s s' : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone} {c : Card}
    {spec : MonsterSpec} {r l n : Nat} {more : Bool} {f : CardFilter}
    (h : s.step (.extraSummon i ts d z) = some s') (hc : s.me.extra[i]? = some c) (hk : c.kind = .monster spec)
    (hx : spec.extra = some (.xyz r l n more f)) : ∀ m ∈ pickIdxs ts s.me.monsters, m.token = false := by
  obtain ⟨-, hok, -⟩ := State.extraSummon_kind h hc hk hx
  simp only [ExtraKind.matsOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  exact fun m hm => (hok.2.1 m hm).1.1.1

/-- 只选一个编号 `b + j`（`l[j]? = some x`）的话选出 `[x]` -/
theorem pickIdxs_singleton {α : Type} : ∀ (l : List α) (b j : Nat) (x : α), l[j]? = some x →
    pickIdxs [b + j] l b = [x]
  | [], _, _, _, h => by simp at h
  | y :: ys, b, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have h1 := pickIdxs_cons_lt b [] ys (b + 1) (by omega)
    simp [pickIdxs, h1, pickIdxs_nil]
  | y :: ys, b, j + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := pickIdxs_singleton ys (b + 1) j x h
    rw [show b + (j + 1) = b + 1 + j by omega]
    have hne : b ∉ [b + 1 + j] := by
      simp only [List.mem_singleton]
      omega
    simp only [pickIdxs, hne, ↓reduceIte]
    exact ih

/-- **「不能为上级召唤而解放」**（替罪羊的羊衍生物）：通常召唤、盖放解放的怪兽里没有这样的怪兽 -/
theorem State.summon_noTribute {s s' : State} {i : Nat} {ts : List Nat}
    (h : s.step (.summon i ts) = some s' ∨ s.step (.set i ts) = some s') :
    ∀ m ∈ pickIdxs ts s.me.monsters, m.noTribute = false := by
  have key : ∀ pos x, s.normalSummon i ts pos = some x → ∀ m ∈ pickIdxs ts s.me.monsters, m.noTribute = false := by
    intro pos x h
    unfold State.normalSummon at h
    split at h
    · split at h
      · split at h
        · split at h
          · rename_i hok
            have hok := (Bool.and_eq_true_iff.1 hok).2
            simp only [State.summonOk, Bool.or_eq_true] at hok
            rcases hok with (hok | hok) | hok
            · simp only [State.tributeOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
              exact hok.2
            · simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
              rw [hok.1.2, pickIdxs_nil]
              exact fun m hm => absurd hm List.not_mem_nil
            · obtain ⟨t, m, rfl, hm, -, hn, -⟩ := State.oneTributeOk_iff.1 hok
              intro x hx
              have := pickIdxs_singleton s.me.monsters 0 t m hm
              rw [Nat.zero_add] at this
              rw [this] at hx
              rw [List.mem_singleton.1 hx]
              exact hn
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  rcases h with h | h <;>
  · obtain ⟨u, hu, -⟩ := State.step_core h
    obtain ⟨-, -, -, hc⟩ := State.stepCore_turn hu rfl
    exact key _ _ hc

/-- **「不能把怪兽召唤·反转召唤（可以盖放）」**（替罪羊、迷途的羔羊的誓约，`Player.noSummon`）：不能通常召唤（表侧表示），
盖放可以；不能反转召唤 -/
theorem State.noSummon_no_summon {s : State} (hn : s.me.noSummon = true) (i : Nat) (ts : List Nat) :
    s.normalSummon i ts .attack = none := by
  unfold State.normalSummon
  simp [hn]

theorem State.noSummon_no_flip {s x : State} {i : Nat} {m : Monster} (hn : s.me.noSummon = true)
    (hm : s.me.monsters[i]? = some m) (h : s.changePosition i = some x) : m.pos ≠ .faceDown := by
  unfold State.changePosition at h
  rw [hm] at h
  simp only at h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true, hn, Bool.not_true, Bool.or_false, bne_iff_ne, ne_eq] at hok
    exact hok.2
  · contradiction

/-- **通常召唤（表侧表示）之后记下来**：之后「不能把怪兽召唤·反转召唤」的卡（替罪羊）不能发动（`State.oathOk_iff`）；盖放不记。
对方可以无效这次召唤的话（召唤之际的窗口），召唤成功之后才记（`State.finishSummon`） -/
theorem State.normalSummon_summonedUp {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) (hn : x.summoning = false) :
    x.me.summonedUp = (s.me.summonedUp || pos != .faceDown) := by
  unfold State.normalSummon at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          revert hn
          split <;> (try split) <;> intro hn <;> first
            | (simp [State.beginSummon, State.summoning] at hn; done)
            | simp [State.summonSuccess, State.openWindow, State.openTriggers, State.addPending, State.missTiming,
                State.toGrave, State.detach, State.dropSpellTraps, State.releaseWith, State.modifyPlayer, Side.other,
                Player.put, Player.bury]
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **衍生物是会让局面「变大」的效果**：结算最多让预算增加 82（`State.tokens_core`：最多 5 只，每只 4） -/
theorem Effect.tokens_growth (t : TokenSpec) (n : Nat) (opp : Bool) : (Effect.tokens t n opp).growth = 82 := rfl

/-! ## 召唤规则的特殊召唤（电子龙、诡术师） -/

/-- **召唤规则的特殊召唤的条件**：第 `i` 张手卡是有召唤规则 `p` 的怪兽；只能在自己的主要阶段；条件成立（`State.procCond`）、
表示形式符合限制、代价合法（召唤的怪兽放得下），这回合可以这样特殊召唤它（誓约不禁止，方法是 `.proc`），
`Proc.once` 的话这回合还没有这样特殊召唤过这个卡名。不使用连锁（连锁不变），之后打开响应窗口 -/
theorem State.procSummon_cond {s x : State} {i : Nat} {d : Bool} {cs : List Nat} (h : s.procSummon i d cs = some x) :
    ∃ c spec p, s.me.hand[i]? = some c ∧ c.kind = .monster spec ∧ spec.proc = some p ∧ s.isMain = true ∧
      s.procCond p.cond = true ∧ p.posOk d = true ∧ s.procCostOk (s.me.hand.length - 1) p.cost cs = true ∧
      s.maySpecial .mine c .proc = true ∧ (p.once = true → (Side.mine, c.name, Ability.proc) ∉ s.used) ∧
      (x.window = some (.special s.nextId) ∨ ∃ k later fires, x.window = some (.summoning [s.nextId] k later fires)) ∧
      x.chain = s.chain := by
  have hpost := State.procSummon_post h
  unfold State.procSummon at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i spec hk
      split at h
      · rename_i p hp
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at hok
          obtain ⟨⟨⟨⟨⟨hm, hcond⟩, hpos⟩, hcost⟩, hmay⟩, hon⟩ := hok
          obtain ⟨-, t, m, how, b, hf, -, hx⟩ := hpost
          refine ⟨c, spec, p, rfl, hk, hp, hm, hcond, hpos, hcost, hmay, fun ho => by simpa using hon ho, ?_, ?_⟩
          · rw [hx]
            split
            · exact Or.inr ⟨_, _, _, rfl⟩
            · exact Or.inl rfl
          · rw [hx]
            split <;> exact hf.chain
        · contradiction
      · contradiction
    · contradiction

/-- **只能在开放状态下**：召唤规则的特殊召唤是回合玩家在开放状态下（没有响应窗口、没有待处理的诱发效果、
自己有优先权）的动作，不能在连锁中、对方的回合或者战斗阶段进行。之后打开响应窗口（对方可以无效这次召唤的话
先是召唤之际的窗口） -/
theorem State.procSummon_open {s s' : State} {i : Nat} {d : Bool} {cs : List Nat}
    (h : s.step (.proc i d cs) = some s') :
    s.isMain = true ∧ s.window = none ∧ s.pending = [] ∧ s.priority = .mine ∧
      (s'.window = some (.special s.nextId) ∨ ∃ k later fires, s'.window = some (.summoning [s.nextId] k later fires)) ∧
      s'.chain = s.chain := by
  obtain ⟨u, hu, rfl⟩ := State.step_core h
  obtain ⟨hp, hw, hpr, hc⟩ := State.stepCore_turn hu rfl
  obtain ⟨-, -, -, -, -, -, hm, -, -, -, -, -, hx, hch⟩ := State.procSummon_cond hc
  have hadj := (State.adjust_window (s := u) (by rcases hx with h | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl) s.battle.isSome).1
  exact ⟨hm, hw, hp, hpr, by rw [hadj]; exact hx, (State.adjust_chain _ _).trans hch⟩

theorem Card.pendMonster_facts (c : Card) (d : Bool) (z : Zone) (id : Nat) :
    (c.pendMonster d z id).name = c.name ∧ (c.pendMonster d z id).pos = (if d then .defense else .attack) ∧
      (c.pendMonster d z id).summoned = true ∧ (c.pendMonster d z id).id = id := by
  unfold Card.pendMonster Card.toMonster
  split <;> simp

/-- **召唤出来的怪兽**：召唤之后自己场上最后多了这张卡（表侧攻击表示，`d` 为真时表侧守备表示，这回合召唤的，
在主要怪兽区；恶龙的原本攻击力·守备力变成 `madeStat`），这回合的特殊召唤多了这一次（方法是 `.proc`；对方可以无效
这次召唤的话，召唤成功之后才算）；不算通常召唤 -/
theorem State.procSummon_monster {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (h : s.procSummon i d cs = some x) :
    (∃ ms, x.me.monsters = ms ++ [{ c.pendMonster d .main s.nextId with made := spec.madeStat }]) ∧
      (x.summoning = false → ∃ sp, x.me.specials = sp ++ [⟨(c.pendMonster d .main s.nextId).toCard, .proc⟩]) ∧
      x.me.normalSummoned = s.me.normalSummoned := by
  refine ⟨?_, ?_, (State.procSummon_keeps h).normalSummoned⟩ <;>
  · unfold State.procSummon at h
    rw [hc] at h
    simp only [hk] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        generalize State.payProc _ _ _ = t
        first
          | (rw [State.endSummon_monsters]
             exact ⟨t.me.monsters, rfl⟩)
          | (intro hn
             rw [State.endSummon_of_not_summoning hn]
             exact ⟨t.me.specials, rfl⟩)
      · contradiction
    · contradiction

/-- 怪兽、魔法陷阱卡离场不改变这回合用过的「1 回合 1 次」 -/
theorem State.removeMonsters_used (s : State) (side : Side) (pred : Monster → Bool) (b g : Bool) :
    (s.removeMonsters side pred b g).used = s.used := by
  cases side <;> rfl

theorem State.removeSpellTraps_used (s : State) (side : Side) (pred : SetCard → Bool) (b g : Bool) :
    (s.removeSpellTraps side pred b g).used = s.used := by
  have h : ∀ (t : State) (gone : List SetCard), (t.dropBound gone).used = t.used := fun t gone => by
    simp only [State.dropBound, State.removeMonsters_used]
  unfold State.removeSpellTraps
  dsimp only
  rw [h]
  cases side <;> rfl

/-- 支付召唤规则的特殊召唤的代价不改变这回合用过的「1 回合 1 次」 -/
theorem State.payProc_used (s : State) (c : ProcCost) (cs : List Nat) : (s.payProc c cs).used = s.used := by
  cases c with
  | send f =>
    show (s.removeSpellTraps .opp (fun x => (pickIdxs cs s.opp.spellTraps).any (·.id == x.id)) false true).used = _
    rw [State.removeSpellTraps_used]
  | _ => rfl

/-- **「这个方法的特殊召唤 1 回合只能有 1 次」**（`Proc.once`）：这样特殊召唤之后卡名记了下来；
记着的话，同名卡这回合不能再这样特殊召唤 -/
theorem State.procSummon_once {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    {p : Proc} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hp : spec.proc = some p)
    (ho : p.once = true) (h : s.procSummon i d cs = some x) : (Side.mine, c.name, Ability.proc) ∈ x.used := by
  unfold State.procSummon at h
  rw [hc] at h
  simp only [hk, hp] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rw [State.endSummon_used]
    show _ ∈ (State.payProc _ p.cost cs).used
    rw [State.payProc_used]
    simp
  · contradiction

theorem State.procSummon_once_used {s : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    {p : Proc} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hp : spec.proc = some p)
    (ho : p.once = true) (hu : (Side.mine, c.name, Ability.proc) ∈ s.used) : s.procSummon i d cs = none := by
  simp [State.procSummon, hc, hk, hp, ho, hu]

/-- 电子龙的条件（`.noMonsters true`）：自己场上没有怪兽、对方场上有怪兽（里侧表示的也算） -/
theorem State.procCond_noMonsters (s : State) :
    s.procCond (.noMonsters true) = true ↔ s.me.monsters = [] ∧ s.opp.monsters ≠ [] := by
  simp [State.procCond]

/-- 「自己场上有……怪兽」（`.control f n oppHas`）只数表侧表示、满足条件的 -/
theorem State.procCond_control (s : State) (f : CardFilter) (n : Nat) :
    s.procCond (.control f n false) = true ↔ n ≤ s.me.monsters.countP fun m => m.faceUp && f.matches m.seen := by
  simp [State.procCond]

/-! ## 从墓地除外的召唤规则、「这张卡不能通常召唤」的怪兽（因菲尔诺、恶魔铲土虫、混沌巫师、冰炎之双龙） -/

/-- 卡和条件一一对上的话，张数和条件的个数相同 -/
theorem CardFilter.cover_length : ∀ {fs : List CardFilter} {cs : List Card}, CardFilter.cover fs cs = true →
    cs.length = fs.length
  | [], cs, h => by simpa [CardFilter.cover] using h
  | f :: fs, cs, h => by
    simp only [CardFilter.cover, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    obtain ⟨k, hk, -, h2⟩ := h
    have := CardFilter.cover_length h2
    rw [List.length_eraseIdx_of_lt hk] at this
    simp only [List.length_cons]
    omega

/-- 卡和条件一一对上的话，每一张卡都满足某个条件 -/
theorem CardFilter.cover_all : ∀ {fs : List CardFilter} {cs : List Card}, CardFilter.cover fs cs = true →
    ∀ c ∈ cs, ∃ f ∈ fs, f.matches c = true
  | [], cs, h, c, hc => by
    simp only [CardFilter.cover, List.isEmpty_iff] at h
    simp [h] at hc
  | f :: fs, cs, h, c, hc => by
    simp only [CardFilter.cover, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    obtain ⟨k, hk, h1, h2⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    by_cases hjk : j = k
    · subst hjk
      refine ⟨f, List.mem_cons_self .., ?_⟩
      simpa [List.getElem?_eq_getElem hj] using h1
    · obtain ⟨g, hg, hm⟩ := CardFilter.cover_all h2 cs[j] (List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, hjk, rfl⟩)
      exact ⟨g, List.mem_cons_of_mem _ hg, hm⟩

/-- 1 个条件的话就是那 1 张卡满足它 -/
theorem CardFilter.cover_singleton (f : CardFilter) (c : Card) : CardFilter.cover [f] [c] = f.matches c := by
  simp [CardFilter.cover]

/-- **从墓地除外作为代价**（`ProcCost.banish fs`）：选的是自己墓地里不同的几张卡（编号严格递增），张数等于条件的个数，
和条件一一对上（`CardFilter.cover`：「光属性和暗属性怪兽各 1 只」不能用同一张卡），主要怪兽区有空位 -/
theorem State.procCostOk_banish (s : State) (n : Nat) (fs : List CardFilter) (cs : List Nat) :
    s.procCostOk n (.banish fs) cs = true ↔ strictlyIncreasing cs = true ∧ cs.length = fs.length ∧
      (∀ j ∈ cs, j < s.me.grave.length) ∧ CardFilter.cover fs ((pickIdxs cs s.me.grave).map Card.lying) = true ∧
      mainCount s.me.monsters < maxMonsters := by
  simp [State.procCostOk, and_assoc]

/-- **召唤之后作为代价的墓地的卡除外**：选的卡按原来的顺序放到除外的卡的最后，墓地里剩下其他的卡；
它们和条件一一对上 -/
theorem State.procSummon_banish {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    {p : Proc} {fs : List CardFilter} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec)
    (hp : spec.proc = some p) (hcost : p.cost = .banish fs) (h : s.procSummon i d cs = some x) :
    x.me.grave = dropIdxs cs s.me.grave ∧ x.me.banished = s.me.banished ++ pickIdxs cs s.me.grave ∧
      CardFilter.cover fs ((pickIdxs cs s.me.grave).map Card.lying) = true := by
  unfold State.procSummon at h
  rw [hc] at h
  simp only [hk, hp] at h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true, hcost] at hok
    have hb := (State.procCostOk_banish _ _ _ _).1 hok.1.1.2
    simp only [Option.some.injEq] at h
    subst h
    rw [State.endSummon_grave, State.endSummon_banished]
    simp only [hcost]
    exact ⟨rfl, rfl, hb.2.2.2.1⟩
  · contradiction

/-- **「这张卡不能通常召唤」的怪兽不能通常召唤、盖放**（`MonsterSpec.nomi`） -/
theorem State.normalSummon_nomi {s : State} {i : Nat} {c : Card} {spec : MonsterSpec} (ts : List Nat)
    (pos : Position) (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hn : spec.nomi = true) :
    s.normalSummon i ts pos = none := by
  simp [State.normalSummon, hc, hk, hn]

/-- **没有正规召唤过的话不能用效果特殊召唤**（ygopro 的 `EnableReviveLimit`）：在手卡、卡组里的，召唤被无效的；
正规召唤过、之后送去墓地或者除外的，没有「不能特殊召唤」的话可以（因菲尔诺可以，恶魔铲土虫不行） -/
theorem Card.canSpecial_nomi {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec) (hn : spec.nomi = true) :
    c.canSpecial = true ↔ spec.noSpecial = false ∧ c.proper = true ∧ c.outcast = false := by
  simp [Card.canSpecial, hk, hn, and_assoc]

/-- **不能作为洗脑的对象**：「这张卡不能通常召唤」的怪兽不是可以通常召唤的怪兽 -/
theorem MonsterSpec.summonable_nomi {m : MonsterSpec} (hn : m.nomi = true) : m.summonable = false := by
  simp [MonsterSpec.summonable, hn]

/-! ## 仪式召唤 -/

/-- **仪式怪兽不能通常召唤、盖放**（`MonsterSpec.ritual`） -/
theorem State.normalSummon_ritual {s : State} {i : Nat} {c : Card} {spec : MonsterSpec} (ts : List Nat)
    (pos : Position) (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hr : spec.ritual = true) :
    s.normalSummon i ts pos = none := by
  simp [State.normalSummon, hc, hk, hr]

/-- **没有正规召唤过的仪式怪兽不能用效果特殊召唤**（`Card.proper`：在手卡、卡组里的，没有在场上出现过就送去墓地、
除外的） -/
theorem Card.canSpecial_ritual {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (hr : spec.ritual = true) (hp : c.proper = false) : c.canSpecial = false := by
  simp [Card.canSpecial, hk, hr, hp]

/-- 加入手卡的卡不算正规召唤过 -/
theorem Card.reset_proper (c : Card) : c.reset.proper = false := rfl

/-- **正规召唤过的仪式怪兽可以用效果特殊召唤**：正规召唤过、在场上出现过的怪兽（`Monster.improper` 为假）离场之后
（送去墓地、除外，`Monster.toCard`），只要不是「不能特殊召唤」的、也不是离场的场合除外的（`Monster.outcast`）就行 -/
theorem Monster.toCard_canSpecial (m : Monster) (h : m.improper = false) :
    m.toCard.canSpecial = (!m.orig.noSpecial && !m.outcast) := by
  simp [Monster.toCard, Card.canSpecial, h]

/-- 从卡组、手卡特殊召唤的效果选不到没有正规召唤过的仪式怪兽 -/
theorem State.pickMonster_ritual (s : State) (who : Side) (fromDeck : Bool) (f : CardFilter) (pos : Option Position)
    (i : Nat) (d : Bool) {c : Card} {spec : MonsterSpec}
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand)[i]? = some c)
    (hk : c.kind = .monster spec) (hr : spec.ritual = true) (hp : c.proper = false) :
    s.pickMonster who fromDeck f pos i d = none := by
  unfold State.pickMonster
  simp only at hc ⊢
  rw [hc]
  simp [Card.canCall, Card.canSpecial_ritual hk hr hp]

/-- 从墓地特殊召唤的效果也选不到没有正规召唤过的仪式怪兽（比如从手卡丢弃的） -/
theorem State.pickGrave_ritual (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d : Bool) {c : Card} {spec : MonsterSpec} (hc : (s.player who).grave[i]? = some c)
    (hk : c.kind = .monster spec) (hr : spec.ritual = true) (hp : c.proper = false) :
    s.pickGrave who f pos i d = none := by
  unfold State.pickGrave
  simp only at hc ⊢
  rw [hc]
  simp [Card.canSpecial_ritual hk hr hp]

/-- 等级合计在仪式怪兽的等级以上、没有多余的怪兽（去掉任何一只合计都不到） -/
theorem ritualSum_greater (lv : Nat) (lvs : List Nat) :
    ritualSum false lv lvs = true ↔ lv ≤ lvs.sum ∧ ∀ l ∈ lvs, lvs.sum - l < lv := by
  simp [ritualSum]

/-- 「正好等于」的仪式魔法（与奈落的契约）：等级合计正好是仪式怪兽的等级 -/
theorem ritualSum_exact (lv : Nat) (lvs : List Nat) : ritualSum true lv lvs = true ↔ lvs.sum = lv := by
  simp [ritualSum]

/-- **仪式召唤的条件**（`State.ritualOk`）：选的是手卡里满足条件的仪式怪兽，解放的怪兽不包括它、至少 1 只、
都是有等级的怪兽，等级合计满足 `ritualSum`；这回合能仪式召唤这张卡 -/
theorem State.ritualOk_spec {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {hs fs : List Nat}
    (hok : s.ritualOk who f e i hs fs = true) :
    ∃ c spec, (s.player who).hand[i]? = some c ∧ c.kind = .monster spec ∧ spec.ritual = true ∧ f.matches c = true ∧
      i ∉ hs ∧ 0 < hs.length + fs.length ∧
      (pickIdxs hs (s.player who).hand ++ (pickIdxs fs (s.player who).monsters).map Monster.seen).all
        (·.ritualLevel.isSome) = true ∧
      ritualSum e spec.level ((pickIdxs hs (s.player who).hand ++
        (pickIdxs fs (s.player who).monsters).map Monster.seen).filterMap Card.ritualLevel) = true ∧
      s.maySpecial who c .ritual = true := by
  unfold State.ritualOk at hok
  dsimp only at hok
  split at hok
  · rename_i c hc
    split at hok
    · rename_i spec hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hf⟩, hni⟩, -⟩, -⟩, -⟩, -⟩, hpos⟩, hall⟩, hsum⟩, -⟩, hmay⟩, -⟩, -⟩ := hok
      refine ⟨c, spec, hc, hk, hr, hf, ?_, hpos, hall, hsum, hmay⟩
      intro hm
      simp [hm] at hni
    · contradiction
  · contradiction

/-- 结算时选仪式召唤：选法要合法（`State.ritualOk`），选好的就是那个选法 -/
theorem State.choiceRef_ritual {s : State} {who : Side} {f : CardFilter} {e : Bool} {t : Target} {r : Ref}
    (h : s.choiceRef who (.ritual f e) (some t) = some r) :
    ∃ i hs fs d, t = .ritual i hs fs d ∧ s.ritualOk who f e i hs fs = true ∧ r = .ritual i hs fs d := by
  cases t with
  | ritual i hs fs d =>
    simp only [State.choiceRef] at h
    split at h
    · rename_i hok
      simp only [Option.some.injEq] at h
      exact ⟨i, hs, fs, d, rfl, hok, h.symm⟩
    · contradiction
  | _ => simp [State.choiceRef] at h

/-- **仪式召唤的结算**：选法合法的话，仪式怪兽和解放的手卡离开手卡，解放的场上的怪兽离开怪兽区，
仪式怪兽表侧表示（自己选的攻击表示或守备表示）放在自己场上最后，记作仪式召唤（`SpHow.ritual`） -/
theorem State.resolve_ritual {s : State} {who : Side} {f : CardFilter} {e : Bool} {i : Nat} {hs fs : List Nat}
    {d : Bool} {c : Card} {spec : MonsterSpec} (hok : s.ritualOk who f e i hs fs = true)
    (hc : (s.player who).hand[i]? = some c) (hk : c.kind = .monster spec) :
    let p := (s.resolve who (.ritual f e) (some (.ritual i hs fs d))).player who
    p.hand = dropIdxs (i :: hs) (s.player who).hand ∧
      p.monsters = dropIdxs fs (s.player who).monsters ++
        [{ id := s.nextId, name := c.name, spec, series := c.series, pos := if d then .defense else .attack,
           summoned := true }] ∧
      p.specials = (s.player who).specials ++
        [⟨{ name := c.name, kind := .monster spec, series := c.series, proper := true }, .ritual⟩] := by
  simp only [State.resolve, hok, ↓reduceIte, hc, hk]
  cases who <;>
    simp [State.modifyPlayer, State.player, State.missTiming, State.detach, State.dropSpellTraps, State.toGrave,
      State.addPending, State.releaseWith, Player.put, Player.bury, Side.other, Monster.toCard, Monster.orig]

/-! ## 召唤无效（神之宣告、升天之角笛、反冲、混沌落穴） -/

/-- **召唤之际的窗口只有对方能发动**：优先权在对方，对方放弃的话窗口就关上（`passes = 1`）；
已经诱发的效果记在窗口里，等召唤成功（或者被无效）之后再处理 -/
theorem State.beginSummon_window (s0 s : State) (ids : List Nat) (kind : SumKind) (fires : List Pend) :
    (s0.beginSummon s ids kind fires).priority = .opp ∧ (s0.beginSummon s ids kind fires).passes = 1 ∧
      (s0.beginSummon s ids kind fires).summoning = true ∧ (s0.beginSummon s ids kind fires).pending = [] ∧
      (s0.beginSummon s ids kind fires).window = some (.summoning ids kind s.pending fires) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **召唤之际还没有召唤成功**：「这回合召唤过」「这回合的特殊召唤」还是召唤之前的，怪兽已经在怪兽区里了 -/
theorem State.beginSummon_me (s0 s : State) (ids : List Nat) (kind : SumKind) (fires : List Pend) :
    (s0.beginSummon s ids kind fires).me.summonedUp = s0.me.summonedUp ∧
      (s0.beginSummon s ids kind fires).me.specials = s0.me.specials ∧
      (s0.beginSummon s ids kind fires).me.monsters = s.me.monsters ∧
      (s0.beginSummon s ids kind fires).me.normalSummoned = s.me.normalSummoned ∧
      (s0.beginSummon s ids kind fires).opp = s.opp :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 对方没有盖放的卡的话，召唤之际的窗口不打开（召唤直接成功，和以前一样） -/
theorem State.negatable_faceUp {s : State} (h : ∀ c ∈ s.opp.spellTraps, c.faceUp = true) (kind : SumKind)
    (sure : Bool) : s.negatable kind sure = false := by
  unfold State.negatable
  rw [Bool.and_eq_false_iff, List.any_eq_false]
  right
  intro c hc
  simp [h c hc]

/-- **召唤之际只能发动召唤无效的卡**：「没有条件」的时点（速攻魔法、大部分陷阱卡）不满足 -/
theorem State.triggerOk_free_summoning {s : State} (h : s.summoning = true) (who : Side) :
    s.triggerOk who .free = false := by
  simp [State.triggerOk, h]

/-- 召唤无效的陷阱卡的时点：召唤之际（连锁 1：ygopro 的 `NegateSummonCondition`），
或者另一个时点（神之宣告：连锁上最后一环是它能无效的发动） -/
theorem State.triggerOk_summoning {s : State} {who : Side} {w : SumWhen}
    (h : s.triggerOk who (.summoning w) = true) :
    (s.summoning = true ∧ s.chain = []) ∨ ∃ l ls, s.chain = l :: ls ∧ w.alt.ok l = true := by
  simp only [State.triggerOk] at h
  split at h
  · rename_i hw hc
    exact Or.inl ⟨by simp [State.summoning, hw], hc⟩
  · exact Or.inr ⟨_, _, ‹s.chain = _ :: _›, h⟩
  · simp at h

/-- 召唤之际发动召唤无效的效果：那次召唤里要有满足条件的怪兽（混沌落穴：光·暗属性） -/
theorem State.refFor_negateSummon {s : State} {who : Side} {f : MonsterFilter} {fate : Fate}
    {ids : List Nat} {kind : SumKind} {later fires : List Pend} {r : Option Ref}
    (hw : s.window = some (.summoning ids kind later fires)) (hc : s.chain = [])
    (h : s.refFor who (.negateSummon f fate) none = some r) :
    r = none ∧ ∃ m ∈ s.me.monsters, ids.contains m.id = true ∧ f.matches who .mine m = true := by
  simp only [State.refFor, hw, hc] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h
    refine ⟨h.symm, ?_⟩
    obtain ⟨m, hm, hp⟩ := List.any_eq_true.1 ha
    simp only [Bool.and_eq_true] at hp
    exact ⟨m, hm, hp.1, hp.2⟩
  · contradiction

/-- **召唤被无效的怪兽离场**（破坏、除外）：召唤之际的、满足条件的怪兽都不在怪兽区了 -/
theorem State.negateSummon_gone {s : State} {who : Side} {ids : List Nat} {flip : Bool} {f : MonsterFilter}
    {fate : Fate} (hf : fate ≠ .hand) {m : Monster} (hm : m ∈ (s.negateSummon who ids flip f fate).me.monsters) :
    (ids.contains m.id && f.matches who .mine m) = false := by
  unfold State.negateSummon at hm
  split at hm
  · exact absurd rfl hf
  · dsimp only at hm
    split at hm
    · have := State.removeMonsters_monsters s .mine .mine (fun m => ids.contains m.id && f.matches who .mine m)
        (fate == .banish)
      simp only [State.player, ↓reduceIte] at this
      rw [this, List.mem_filter] at hm
      have h2 := hm.2
      revert h2
      cases (ids.contains m.id && f.matches who .mine m) <;> simp
    · cases hb : (fate == Fate.banish) <;>
        simp only [hb, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer, Player.bury,
          Player.put, ↓reduceIte, Bool.false_eq_true, List.mem_filter] at hm <;>
      have h2 := hm.2 <;>
      revert h2 <;>
      cases (ids.contains m.id && f.matches who .mine m) <;> simp

/-- **通常召唤、特殊召唤被无效的怪兽不是从场上离开**：「从场上送去墓地时」的效果不诱发（ygopro 的
`STATUS_SUMMON_DISABLED`：`previous.location` 是 0）。被破坏的话，召唤之际被无效的怪兽按 `TrigEvent.negated`
诱发（只有不看位置的「这张卡被破坏送去墓地时」：`TrigWhen.destroyed_firesOn_negated`）；除外、回到手卡的什么都
不诱发 -/
theorem State.negateSummon_pending (s : State) (who : Side) (ids : List Nat) (f : MonsterFilter) (fate : Fate)
    (p : Pend) (hp : p.spellFx = false) : p ∈ (s.negateSummon who ids false f fate).pending ↔
      p ∈ s.pending ∨ fate = .destroy ∧ ∃ m ∈ s.me.monsters, (ids.contains m.id && f.matches who .mine m) = true ∧
        p ∈ m.fires .mine .negated := by
  cases fate with
  | hand =>
    have h : p ∈ (s.negateSummon who ids false f .hand).pending ↔ p ∈ s.pending := by
      unfold State.negateSummon
      dsimp only
      split
      · exact State.bounceMonster_pending _ _ _ p hp
      · rfl
    simp [h]
  | destroy => simp [State.negateSummon, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
      mem_segoc, and_assoc, Card.not_mem_leaveFires hp]
  | banish => simp [State.negateSummon, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
      mem_segoc, Card.not_mem_leaveFires hp]

/-- **召唤被无效的怪兽送去墓地**（神之宣告、升天之角笛）：不算正规召唤过（`Card.reset`：额外卡组、仪式的怪兽
不能用死者苏生这些特殊召唤），灵摆怪兽也送去墓地（ygopro 的 `field.cpp`：`STATUS_SUMMON_DISABLED` 的不加入额外卡组） -/
theorem State.negateSummon_grave {s : State} {who : Side} {ids : List Nat} {f : MonsterFilter} {m : Monster}
    (hm : m ∈ s.me.monsters) (hit : (ids.contains m.id && f.matches who .mine m) = true) (ht : m.token = false) :
    m.toCard.reset ∈ (s.negateSummon who ids false f .destroy).me.grave := by
  have hb : (Fate.destroy == Fate.banish) = false := rfl
  simp only [State.negateSummon, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
    Player.put, Player.bury, hb, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inl (Or.inl (Or.inr ⟨m, ⟨⟨hm, hit⟩, by simp [ht]⟩, rfl⟩))

/-- 召唤被无效的怪兽除外（混沌落穴）：不算正规召唤过 -/
theorem State.negateSummon_banished {s : State} {who : Side} {ids : List Nat} {f : MonsterFilter} {m : Monster}
    (hm : m ∈ s.me.monsters) (hit : (ids.contains m.id && f.matches who .mine m) = true) (ht : m.token = false) :
    m.toCard.reset ∈ (s.negateSummon who ids false f .banish).me.banished := by
  have hb : (Fate.banish == Fate.banish) = true := rfl
  simp only [State.negateSummon, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
    Player.put, Player.bury, hb, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨m, ⟨⟨hm, hit⟩, by simp [ht]⟩, rfl⟩

/-- **召唤被无效也算通常召唤过**：这回合不能再通常召唤（`State.normalSummon` 看 `Player.normalSummoned`） -/
theorem State.negateSummon_normalSummoned (s : State) (who : Side) (ids : List Nat) (flip : Bool) (f : MonsterFilter)
    (fate : Fate) : (s.negateSummon who ids flip f fate).me.normalSummoned = s.me.normalSummoned :=
  (State.Frame.negateSummon (State.Frame.refl s)).normalSummoned

/-- **召唤被无效的额外卡组的怪兽不能用效果特殊召唤**（ygopro 的 `EFFECT_REVIVE_LIMIT`：没有正规召唤过） -/
theorem Card.canSpecial_extra {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (he : spec.extra.isSome = true) (hp : c.proper = false) : c.canSpecial = false := by
  simp [Card.canSpecial, hk, he, hp]

/-- **「必须融合召唤」的怪兽正规召唤过也不能用效果特殊召唤**（`MonsterSpec.noSpecial`：ygopro 的 `aux.fuslimit`、
`aux.synlimit`、`aux.xyzlimit`、`aux.linklimit`）：和只要正规召唤过就行的别的额外卡组的怪兽（`Card.canSpecial_extra`）
不同，`Card.proper` 为真也不行。融合、同调、超量、连接召唤不看 `noSpecial`（`State.fusionOk` 这些） -/
theorem Card.canSpecial_noSpecial {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (hn : spec.noSpecial = true) : c.canSpecial = false := by
  simp [Card.canSpecial, hk, hn]

/-- 所以死者苏生这类卡选不到墓地里「必须融合召唤」的怪兽（究极龙骑士、元素英雄 凤凰人），正规召唤过的也不行 -/
theorem State.refFor_reborn_mustSummon (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) {c : Card} {spec : MonsterSpec} (hc : (s.player side).grave[i]? = some c)
    (hk : c.kind = .monster spec) (hn : spec.noSpecial = true) :
    s.refFor who (.reborn own f dfn neg) (some (.grave side i)) = none :=
  State.refFor_reborn_noSpecial s who own f dfn neg side i hc (Card.canSpecial_noSpecial hk hn)

/-- **召唤规则的特殊召唤被无效的话，「1 回合 1 次」不算用过**（ygopro 的 `EFFECT_COUNT_CODE_OATH`）：
召唤之际被无效、不在场上的怪兽，它的卡名的记录去掉了 -/
theorem State.finishSummon_refund {s : State} {ids : List Nat} {sps : List Special} {later fires : List Pend}
    {id : Nat} {sp : Special} (hb : s.battle = none) (hmem : (id, sp) ∈ ids.zip sps) (hproc : sp.how = .proc)
    (hgone : s.me.monster? id = none) :
    (Side.mine, sp.card.name, Ability.proc) ∉ (s.finishSummon ids (.special sps) later fires).used := by
  have hA : ∀ t : State, t.battle = none → (t.addPending later).afterChain.used = t.used := by
    intro t ht
    unfold State.afterChain
    simp only [State.addPending, ht]
    split <;> rfl
  intro hu
  simp only [State.finishSummon] at hu
  split at hu
  · rw [hA _ (by exact hb)] at hu
    simp at hu
    exact hu.2 id sp hmem (Or.inr hgone) hproc rfl
  · simp [State.openWindow, State.addPending, State.modifyPlayer] at hu
    exact hu.2 id sp hmem (Or.inr hgone) hproc rfl

/-- **反冲：召唤被无效的怪兽回到手卡**（召唤之际的、满足条件的第 1 只；不算正规召唤过） -/
theorem State.negateSummon_hand {s : State} {who : Side} {ids : List Nat} {flip : Bool} {f : MonsterFilter}
    {m : Monster} (hm : s.me.monsters.find? (fun m => ids.contains m.id && f.matches who .mine m) = some m)
    (hf : m.foreign = false) (ht : m.token = false) (hx : m.toCard.isExtra = false) :
    (s.negateSummon who ids flip f .hand).me.hand = s.me.hand ++ [m.toCard.reset] := by
  simp only [State.negateSummon, hm]
  exact State.bounceMonster_hand s .mine m hf ht hx

/-- **召唤之际的怪兽全部被无效的话，召唤没有成功**：「这回合召唤过」「这回合的特殊召唤」不记下，
召唤成功时诱发的效果（`fires`）不诱发，只有之前诱发的（解放的怪兽的，`later`）加入 `pending` -/
theorem State.finishSummon_negated {s : State} {ids : List Nat} {kind : SumKind} {later fires : List Pend}
    (hb : s.battle = none) (hn : ∀ id ∈ ids, s.me.monster? id = none) :
    (s.finishSummon ids kind later fires).me = s.me ∧
      (s.finishSummon ids kind later fires).pending = segoc (s.pending ++ later) := by
  have hup : (ids.filter fun id => (s.me.monster? id).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    intro id hid
    simp [hn id hid]
  have hA : ∀ t : State, t.battle = none →
      (t.addPending later).afterChain.me = t.me ∧
        (t.addPending later).afterChain.pending = segoc (t.pending ++ later) := by
    intro t ht
    unfold State.afterChain
    simp only [State.addPending, ht]
    split <;> exact ⟨rfl, rfl⟩
  unfold State.finishSummon
  cases kind <;> simp only [hup] <;> exact hA _ hb

/-- **召唤成功**（召唤之际的怪兽有留在场上的）：通常召唤记下「这回合召唤过」，之前诱发的效果和召唤成功时
诱发的效果加入 `pending`，打开「召唤成功时」的窗口（落穴这些） -/
theorem State.finishSummon_normal {s : State} {ids : List Nat} {later fires : List Pend} {id : Nat}
    {rest : List Nat} (hup : (ids.filter fun id => (s.me.monster? id).isSome) = id :: rest) :
    (s.finishSummon ids .normal later fires).me.summonedUp = true ∧
      (s.finishSummon ids .normal later fires).pending = segoc (s.pending ++ (later ++ fires)) ∧
      (s.finishSummon ids .normal later fires).window = some (.summoned id false) := by
  simp only [State.finishSummon, hup]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 改变表示形式（伊塔库亚的暴风、重力解除、地震、卡片反转者、『攻击』封禁、太阳之书） -/

/-- **全部改变表示形式的效果的发动条件**：范围内要有会改变表示形式的怪兽（连接怪兽不算；`PosMap.moves`） -/
theorem State.refFor_positions (s : State) (who : Side) (mine opp : Bool) (p : PosMap) :
    (s.refFor who (.positions mine opp p) none).isSome =
      ((mine && (s.player who).monsters.any p.moves) || (opp && (s.player who.other).monsters.any p.moves)) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **以 1 只怪兽为对象改变表示形式**：对象在范围内（`mine` 是自己场上，`opp` 是对方场上），
而且会按 `p` 改变表示形式 -/
theorem State.refFor_repos {s : State} {who side : Side} {mine opp : Bool} {p : PosMap} {i : Nat} {r : Option Ref}
    (h : s.refFor who (.repos mine opp p) (some (.monster side i)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ p.moves m = true ∧
      (if side = who then mine else opp) = true ∧ r = some (.monster m.id) := by
  simp only [State.refFor] at h
  cases hm : (s.player side).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    refine ⟨m, rfl, ?_⟩
    by_cases hsw : side = who
    · subst hsw
      simp only [beq_self_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨hok.2, by simp [hok.1], (Option.some.inj h).symm⟩
      · contradiction
    · have hne : (side == who) = false := by cases side <;> cases who <;> simp_all
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨hok.2, by simp [hsw, hok.1], (Option.some.inj h).symm⟩
      · contradiction

/-- 翻成表侧表示（`State.flipTo`）只改变那只怪兽的表示形式：攻击次数、这回合召唤过、手动改变过表示形式的记录
都不变（效果改变表示形式之后还能手动改变表示形式，和 ocgcore 一样） -/
theorem State.flipTo_monster {s : State} {side : Side} {id : Nat} {m : Monster} {pos : Position}
    (hm : (s.player side).monster? id = some m) :
    ((s.flipTo side id pos).player side).monster? id = some { m with pos } := by
  have key : ((s.updateMonster side id fun m => { m with pos }).player side).monster? id = some { m with pos } := by
    have hf : ((fun x : Monster => x.id == id) ∘ fun x : Monster => if x.id == id then { x with pos } else x) =
        fun x : Monster => x.id == id := by
      funext x; simp only [Function.comp]; split <;> simp_all
    cases side <;>
      simp only [State.updateMonster, State.modifyPlayer, State.player, Player.monster?, List.find?_map, hf] at hm ⊢ <;>
      rw [hm] <;> simp only [Option.map_some] <;> have := List.find?_some hm <;> simp_all
  unfold State.flipTo
  rw [hm]
  simp only
  split
  · simpa [State.addPending, State.player] using key
  · exact key

/-- **连接怪兽不能改变表示形式**（ocgcore 的 `change_position` 去掉 `TYPE_LINK`） -/
theorem State.reposAt_link {s : State} {p : PosMap} {side : Side} {id : Nat} {m : Monster}
    (hm : (s.player side).monster? id = some m) (hl : m.spec.isLink = true) : s.reposAt p side id = s := by
  simp [State.reposAt, hm, hl]

/-- **改变表示形式**：那只怪兽变成 `p` 给出的表示形式，别的都不变；里侧表示的翻开时它的反转效果诱发
（太阳之书、卡片反转者让反转效果发动） -/
theorem State.reposAt_monster {s : State} {p : PosMap} {side : Side} {id : Nat} {m : Monster} {pos : Position}
    (hm : (s.player side).monster? id = some m) (hl : m.spec.isLink = false) (hp : p.apply m.pos = some pos) :
    ((s.reposAt p side id).player side).monster? id = some { m with pos } ∧
      (s.reposAt p side id).pending =
        if m.pos == .faceDown then segoc (s.pending ++ m.fires side .flip) else s.pending := by
  have he : s.reposAt p side id = s.flipTo side id pos := by simp [State.reposAt, hm, hl, hp]
  rw [he]
  refine ⟨State.flipTo_monster hm, ?_⟩
  unfold State.flipTo
  rw [hm]
  simp only
  split <;> simp_all [State.addPending, State.updateMonster, State.modifyPlayer]
  all_goals cases side <;> rfl

/-! ## 抽卡、丢弃（天使的施舍、成金哥布林、强欲的赠物、手札抹杀、变形壶） -/

/-- **天使的施舍的发动条件**：自己卡组有 `n` 张以上（ocgcore 的 `Duel.IsPlayerCanDraw(tp,3)`） -/
theorem State.refFor_drawDiscard (s : State) (who : Side) (n m : Nat) :
    (s.refFor who (.drawDiscard n m) none).isSome = decide (n ≤ (s.player who).deck.length) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **成金哥布林、强欲的赠物的发动条件**：自己卡组有 `mine` 张以上，对方卡组有 `opp` 张以上 -/
theorem State.refFor_draws (s : State) (who : Side) (mine opp gain : Nat) :
    (s.refFor who (.draws mine opp gain) none).isSome =
      (decide (mine ≤ (s.player who).deck.length) && decide (opp ≤ (s.player who.other).deck.length)) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **手札抹杀的发动条件**：（这张卡离开手卡之后）双方手卡合计 1 张以上，自己卡组的张数在自己手卡的张数以上
（对方的卡组不够也能发动：ocgcore 的 `IsPlayerCanDraw(1-tp)` 只看对方能不能抽卡） -/
theorem State.refFor_handReset (s : State) (who : Side) :
    (s.refFor who (.handReset none) none).isSome = true ↔
      0 < (s.player who).hand.length + (s.player who.other).hand.length ∧
        (s.player who).hand.length ≤ (s.player who).deck.length := by
  simp only [State.refFor]
  split <;> simp_all

/-- **变形壶**的反转效果总能发动（没有发动条件） -/
theorem State.refFor_handReset_some (s : State) (who : Side) (k : Nat) :
    s.refFor who (.handReset (some k)) none = some none := by
  simp [State.refFor]

/-- 手札抹杀这张卡算在手卡外：发动时先离开手卡，再看手卡的张数 -/
theorem Effect.costFirst_handReset : (Effect.handReset none).costFirst = true := rfl

/-- **天使的施舍的结算**（选法合法时）：抽 `n` 张，然后丢弃 `m` 张（手卡不够的话全部）；手卡少的、墓地多的正好是丢弃的
张数，卡组少 `n` 张，场上不变 -/
theorem Player.drawDiscard_spec {p : Player} {n m : Nat} {hs : List Nat} (hok : p.discardOk n m hs = true) :
    (p.drawDiscard n hs).hand.length + min m (p.hand.length + n) = p.hand.length + n ∧
      (p.drawDiscard n hs).grave.length = p.grave.length + min m (p.hand.length + n) ∧
      (p.drawDiscard n hs).deck.length + n = p.deck.length ∧
      (p.drawDiscard n hs).monsters = p.monsters ∧ (p.drawDiscard n hs).spellTraps = p.spellTraps := by
  simp only [Player.discardOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨hn, hinc⟩, hall⟩, hlen⟩ := hok
  have hq : (p.draw n).hand.length = p.hand.length + n := by
    simp only [Player.draw, List.length_append, List.length_take]
    omega
  have hall' : hs.all (· < (p.draw n).hand.length) = true := by rw [hq]; exact hall
  have h1 := length_dropIdxs_of hinc hall'
  have h2 := length_pickIdxs (p.draw n).hand hs 0 hinc fun t ht =>
    ⟨Nat.zero_le _, by simpa using List.all_eq_true.1 hall' t ht⟩
  have hle : min m (p.hand.length + n) ≤ p.hand.length + n := Nat.min_le_right _ _
  simp only [Player.drawDiscard, List.length_append]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · rw [h1, hq, hlen]; omega
  · rw [h2, hlen]; rfl
  · simp only [Player.draw, List.length_drop]; omega

/-- **天使的施舍的结算**：卡组不足 `n` 张的话，能抽的全部抽，不丢弃（ocgcore：`if Duel.Draw(p,d,REASON_EFFECT)==3`） -/
theorem State.resolve_drawDiscard_short {s : State} {who : Side} {n m : Nat} (h : (s.player who).deck.length < n)
    (r : Option Ref) : s.resolve who (.drawDiscard n m) r = s.modifyPlayer who (·.draw n) := by
  have hno : ∀ hs, (s.player who).discardOk n m hs = false := fun hs => by
    simp only [Player.discardOk]
    have : decide (n ≤ (s.player who).deck.length) = false := by simp; omega
    simp [this]
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨hs⟩ <;> simp [State.resolve, hno]

/-- **成金哥布林、强欲的赠物的结算**：自己抽 `mine` 张、对方抽 `opp` 张；自己真的抽到了的话对方回复 `gain` 基本分 -/
theorem State.resolve_draws (s : State) (who : Side) (mine opp gain : Nat) (r : Option Ref) :
    (s.resolve who (.draws mine opp gain) r).player who = (s.player who).draw mine ∧
      (s.resolve who (.draws mine opp gain) r).player who.other =
        ((s.player who.other).draw opp).heal
          (if mine ≠ 0 ∧ (s.player who).deck.length ≠ 0 then gain else 0) := by
  have hz : ∀ p : Player, p.heal 0 = p := fun _ => rfl
  cases who <;> rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;>
    simp only [State.resolve] <;> split <;> rename_i hc
  all_goals simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  all_goals first
    | (rw [ite_eq_left hc]; exact ⟨rfl, rfl⟩)
    | (rw [ite_eq_right hc, hz]; exact ⟨rfl, rfl⟩)

/-- **手札抹杀、变形壶的结算**：双方都把手卡全部送去墓地，再抽丢弃的张数（变形壶是 5 张；卡组不够就抽完为止） -/
theorem State.resolve_handReset (s : State) (who : Side) (n : Option Nat) (r : Option Ref) (side : Side) :
    ((s.resolve who (.handReset n) r).player side).hand = (s.player side).deck.take (n.getD (s.player side).hand.length) ∧
      ((s.resolve who (.handReset n) r).player side).deck = (s.player side).deck.drop (n.getD (s.player side).hand.length) ∧
      ((s.resolve who (.handReset n) r).player side).grave = (s.player side).grave ++ (s.player side).hand ∧
      ((s.resolve who (.handReset n) r).player side).monsters = (s.player side).monsters := by
  cases who <;> cases side <;> rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;>
    simp [State.resolve, State.modifyPlayer, State.player, Side.other, Player.handReset, Player.draw, State.addPending]

/-- 抽卡、丢弃不会让预算增加（`Effect.safe`）：抽卡时手卡和卡组的预算一样，丢弃的卡进墓地之后不算预算 -/
theorem Effect.draw_family_safe (n m mine opp gain : Nat) (k : Option Nat) :
    (Effect.drawDiscard n m).safe = true ∧ (Effect.draws mine opp gain).safe = true ∧
      (Effect.handReset k).safe = true := ⟨rfl, rfl, rfl⟩

/-! ## 按张数给与伤害、回复基本分（革命、自业自得、内置式机枪、太阳射线、圣精灵的祝福、剑之女王、死亡树熊、天空蜂鸟） -/

/-- **按张数给与伤害的发动条件**：`need` 为真时数的地方至少要有 1 张（ocgcore 的 `Duel.GetFieldGroupCount(...)>0`、
`Duel.IsExistingMatchingCard`）；剑之女王、死亡树熊这样的反转效果（`need` 为假）总能发动 -/
theorem State.refFor_tally (s : State) (who : Side) (n : Nat) (t : Tally) (g : Bool) :
    (s.refFor who (.tally n t g) none).isSome = (!t.need || decide (0 < s.tally who t)) := by
  simp only [State.refFor]
  split <;> simp_all

/-- 按张数给与伤害、回复基本分的效果不取对象 -/
theorem State.refFor_tally_target (s : State) (who : Side) (n : Nat) (t : Tally) (g : Bool) (x : Target) :
    s.refFor who (.tally n t g) (some x) = none := by
  cases x <;> rfl

/-- **按张数给与伤害的结算**：对方受到 `n` × **结算时**的张数的伤害（连锁上先结算的效果让张数变了的话按变了的算；
受到的伤害变成 0 的话没有，`State.takes`），别的都不变 -/
theorem State.resolve_tally_damage (s : State) (who : Side) (n : Nat) (t : Tally) (r : Option Ref) :
    s.resolve who (.tally n t false) r =
      s.modifyPlayer who.other (·.damage (s.takes who.other (n * s.tally who t))) := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- **按张数回复基本分的结算**：自己回复 `n` × 结算时的张数，别的都不变 -/
theorem State.resolve_tally_gain (s : State) (who : Side) (n : Nat) (t : Tally) (r : Option Ref) :
    s.resolve who (.tally n t true) r = s.modifyPlayer who (·.heal (n * s.tally who t)) := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- 结算之后：对方的基本分少 `n` × 张数（最少到 0；受到的伤害变成 0 的话不变，`State.takes`），自己不变 -/
theorem State.resolve_tally_lp (s : State) (who : Side) (n : Nat) (t : Tally) (r : Option Ref) :
    ((s.resolve who (.tally n t false) r).player who.other).lp =
        (s.player who.other).lp - s.takes who.other (n * s.tally who t) ∧
      (s.resolve who (.tally n t false) r).player who = s.player who := by
  rw [State.resolve_tally_damage]
  cases who <;> exact ⟨rfl, rfl⟩

/-- **数的地方**：对方的手卡（革命、死亡树熊）、对方场上的怪兽（自业自得、漏雷：里侧表示的也算）、
对方的手卡和场上的卡（内置式机枪）、对方墓地（公墓炸弹）、对方除外的卡（D.D.炸药）、对方的魔法与陷阱区（剑之女王）、
场上的怪兽（圣精灵的祝福）。对方的魔法与陷阱区也要数连锁上对方发动的卡（`State.chainCards`） -/
theorem State.tally_simple (s : State) (who : Side) :
    s.tally who { oppHand := true } = (s.player who.other).hand.length ∧
      s.tally who { opp := true } = (s.player who.other).monsters.length ∧
      s.tally who { opp := true, oppSpellTraps := true, oppHand := true } =
        (s.player who.other).monsters.length + ((s.player who.other).spellTraps.length +
          (s.chainCards who.other).length) + (s.player who.other).hand.length ∧
      s.tally who { oppGrave := true } = (s.player who.other).grave.length ∧
      s.tally who { oppBanished := true } = (s.player who.other).banished.length ∧
      s.tally who { oppSpellTraps := true } =
        (s.player who.other).spellTraps.length + (s.chainCards who.other).length ∧
      s.tally who { mine := true, opp := true } =
        (s.player who).monsters.length + (s.player who.other).monsters.length := by
  simp [State.tally, List.countP_true]

/-- 只数表侧表示的怪兽时（太阳射线、元素充能、死亡兔），里侧表示的怪兽不算；死亡兔的衍生物不算 -/
theorem State.tally_faceUp (s : State) (who : Side) (f : Option CardFilter) (nt : Bool) :
    s.tally who { f, mine := true, faceUp := true, noTokens := nt } =
      (s.player who).monsters.countP fun x => x.faceUp && !(nt && x.token) && f.all (·.matches x.seen) := by
  simp [State.tally]

/-- **按自己墓地的张数**（炎狱恶魔：自己墓地的炎族怪兽；魔力爆发：自己墓地的魔法卡）：数的是自己墓地里满足条件的卡 -/
theorem State.tally_myGrave (s : State) (who : Side) (f : CardFilter) (need : Bool) :
    s.tally who { myGrave := some f, need } = (s.player who).grave.countP (f.matches ·.lying) := by
  simp [State.tally]

/-- 按张数给与伤害、回复基本分不会让局面「变大」（`Effect.safe`）：怪兽的起动效果、诱发效果可以是这样的效果 -/
theorem Effect.tally_safe (n : Nat) (t : Tally) (g : Bool) :
    (Effect.tally n t g).safe = true ∧ (TrigEffect.tally n t g).safe = true ∧
      (IgnEffect.trig (.tally n t g)).safe = true := ⟨rfl, rfl, rfl⟩

/-! ## 特殊召唤成功时 -/

/-- **「特殊召唤成功时」诱发**（`TrigWhen.spSummoned`）：特殊召唤成功时总是诱发；「通常召唤或者特殊召唤成功时」
（`normal`）的通常召唤成功时也诱发，「召唤成功时」（`flip`：守墓的咒术师）的反转召唤成功时也诱发；
被翻开（反转）不算召唤 -/
theorem TrigWhen.spSummoned_firesOn (n fl : Bool) (how : SpHow) (ts : List Card) :
    (TrigWhen.spSummoned n fl).firesOn (.specialSummon how) = true ∧
      (TrigWhen.spSummoned n fl).firesOn (.normalSummon ts) = n ∧
      (TrigWhen.spSummoned n fl).firesOn .flipSummon = fl ∧ (TrigWhen.spSummoned n fl).firesOn .flip = false := by
  cases n <;> cases fl <;> simp [TrigWhen.firesOn]

/-- 只写「通常召唤成功时」的效果（`TrigWhen.summoned`）特殊召唤成功时不诱发 -/
theorem Monster.fires_summoned_special (m : Monster) (side : Side) (t : TrigAbility) (fl : Bool) (how : SpHow)
    (ht : m.spec.trigger = some t) (hw : t.when = .summoned fl) : m.fires side (.specialSummon how) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn]

/-- **特殊召唤成功时诱发的效果**（圣鸟 仙鹤、绿色零件、星因士 天津四）：在这只怪兽特殊召唤成功时诱发，
由控制者在场上发动（记住这只怪兽：无效的话「那只怪兽破坏」）；
不算通常召唤成功时诱发的效果（叠返不能无效） -/
theorem Monster.fires_specialSummon (m : Monster) (side : Side) (t : TrigAbility) (n fl : Bool) (how : SpHow)
    (ht : m.spec.trigger = some t) (hw : t.when = .spSummoned n fl) :
    m.fires side (.specialSummon how) =
      [{ who := side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := some m.id, onSummon := false, cond := t.cond }] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn, TrigEvent.isToGrave]

/-- **效果的特殊召唤**（从卡组、手卡特殊召唤）：特殊召唤的怪兽「特殊召唤成功时」的效果诱发，
和同时诱发的效果按 SEGOC 的顺序排进待处理的队列（连锁结算完之后发动；后面还有别的环要结算的话，
「……时，可以……」的效果错过时点：`State.resolveLink`） -/
theorem State.resolve_summonCard_pending (s : State) (who : Side) (src : SummonFrom) (f : CardFilter)
    (pos : Option Position) (fromDeck : Bool) (c : Card) (d : Bool) {spec : MonsterSpec}
    (hk : c.kind = .monster spec)
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand).contains c = true)
    (hroom : mainCount (s.player who).monsters < maxMonsters) :
    (s.resolve who (.summonCard src f pos) (some (.card fromDeck c d))).pending =
      segoc (s.pending ++
        (Monster.negateIf src.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec := spec, series := c.series,
            pos := if d then .defense else .attack, summoned := true, limit := src.limit,
            improper := src.ritual && !c.proper,
            immunes := (src.immune.map (who, ·)).toList }).fires who (.specialSummon .effect)) := by
  simp only [State.resolve, hk, hc, hroom, decide_true, Bool.and_self, ↓reduceIte]
  cases who <;> rfl

/-- **死者苏生这类效果的特殊召唤**：从墓地特殊召唤的怪兽「特殊召唤成功时」的效果诱发（由特殊召唤的一方发动，
从对方墓地特殊召唤的也是） -/
theorem State.resolve_reborn_pending (s : State) (who side : Side) (own : Bool) (f : CardFilter) (i j : Nat)
    (c : Card) (z : Zone) {spec : MonsterSpec} (hj : graveIdx side s.graveOut i = some j)
    (hc : (s.player side).grave[j]? = some c) (hk : c.kind = .monster spec)
    (hok : (placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
      s.maySpecial who c .effect) = true) :
    (s.resolve who (.reborn own f) (some (.grave side i c z))).pending =
      segoc (s.pending ++
        (Monster.doze { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
                        foreign := side != who, zone := z }).fires who (.specialSummon .effect)) := by
  simp only [Bool.and_eq_true] at hok
  simp only [State.resolve, Monster.wake_false, hj, hc, hk, beq_self_eq_true, hok.1, hok.2, Bool.and_self, ↓reduceIte]
  cases who <;> cases side <;> rfl

/-- **规则上的特殊召唤成功**（同调、超量、连接、灵摆召唤，召唤规则的特殊召唤）：召唤之际的窗口关上、
召唤的怪兽还在场上的话，召唤成功时诱发的效果（`fires`）和之前诱发的效果（`later`：作为素材离场的怪兽的）
一起加入待处理的队列，打开召唤成功的响应窗口 -/
theorem State.finishSummon_special_pending (s : State) (ids : List Nat) (sps : List Special) (later fires : List Pend)
    (id : Nat) (rest : List Nat) (hup : ids.filter (fun id => (s.me.monster? id).isSome) = id :: rest) :
    (s.finishSummon ids (.special sps) later fires).pending = segoc (s.pending ++ (later ++ fires)) ∧
      (s.finishSummon ids (.special sps) later fires).window = some (.special id) := by
  simp only [State.finishSummon, hup]
  exact ⟨rfl, rfl⟩


/-! ## 以自己墓地的怪兽为对象的诱发效果，守备表示特殊召唤 -/

/-- **以墓地的怪兽为对象加入手卡、特殊召唤的诱发效果会让局面「变大」**（`TrigEffect.safe` 不成立）：
发动一次用掉 1 次 `Player.effectsLeft`（`TrigEffect.units`）。极星灵 暗精灵、遗式兽、食恶餐刀鬼 -/
theorem TrigEffect.grave_unsafe (f : CardFilter) (d n : Bool) :
    (TrigEffect.recover f).safe = false ∧ (TrigEffect.reborn f d n).safe = false ∧
      (TrigEffect.reborn f d n).units = 1 := ⟨rfl, rfl, by simp [TrigEffect.units, Effect.units, Effect.growth,
        TrigEffect.toEffect, Effect.safe]⟩

/-- 诱发效果的「加入手卡」「特殊召唤」和卡的效果一样：对象是自己墓地满足条件的卡 -/
theorem TrigEffect.recover_toEffect (f : CardFilter) (d n : Bool) :
    (TrigEffect.recover f).toEffect = .recover f ∧
      (TrigEffect.reborn f d n).toEffect = .reborn true f d n := ⟨rfl, rfl⟩

/-- **守备表示特殊召唤**（战线复归、浮上、遗式兽）：连接怪兽不能守备表示特殊召唤，不能作为对象 -/
theorem State.refFor_reborn_link (s : State) (who side : Side) (own : Bool) (f : CardFilter) (i : Nat) (z : Zone)
    (c : Card) (hc : (s.player side).grave[i]? = some c) (hl : c.isLink = true) :
    s.refFor who (.reborn own f true) (some (.grave side i z)) = none := by
  simp [State.refFor, hc, hl]

/-- **守备表示特殊召唤的怪兽是表侧守备表示**：对象还在墓地里、能特殊召唤的话，在自己场上表侧守备表示特殊召唤 -/
theorem State.resolve_reborn_defense (s : State) (who side : Side) (own : Bool) (f : CardFilter) (i j : Nat)
    (c : Card) (z : Zone) {spec : MonsterSpec} (hj : graveIdx side s.graveOut i = some j)
    (hc : (s.player side).grave[j]? = some c) (hk : c.kind = .monster spec)
    (hok : (placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
      s.maySpecial who c .effect) = true) :
    ((s.resolve who (.reborn own f true) (some (.grave side i c z))).player who).monsters =
      (s.player who).monsters ++
        [Monster.doze { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
                        foreign := side != who, zone := z, pos := .defense }] := by
  simp only [Bool.and_eq_true] at hok
  simp only [State.resolve, Monster.wake_false, hj, hc, hk, beq_self_eq_true, hok.1, hok.2, Bool.and_self, ↓reduceIte]
  cases who <;> cases side <;> rfl


/-! ## 效果无效（废品同调士、黑色炸弹球、缔结契约的龙之战士、禁忌的圣杯） -/

/-- **效果无效的怪兽没有持续效果**：贯穿、直接攻击、攻击两次、攻击力上升的效果、怪兽的持续效果、
不会被战斗破坏都没有了；**发动的效果留着**：起动效果、诱发即时效果、诱发效果照样能发动
（ygopro 的 `effect::is_activateable` 不看 `STATUS_DISABLED`），结算时不处理（`State.resolveBody_monNegated`） -/
theorem Monster.negate_spec (m : Monster) :
    m.negate.spec.piercing = false ∧ m.negate.spec.directAttack = false ∧ m.negate.spec.doubleAttack = false ∧
      m.negate.spec.atkPer = none ∧ m.negate.spec.boosts = [] ∧ m.negate.spec.battleProof = none ∧
      m.negate.spec.shields = [] ∧ m.negate.spec.noBattleDamage = false ∧
      m.negate.spec.ignition = (if m.spec.gemini then none else m.spec.ignition) ∧
      m.negate.spec.quick = (if m.spec.gemini then none else m.spec.quick) ∧
      m.negate.spec.trigger = (if m.spec.gemini then none else m.spec.trigger) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **等级、攻击力、守备力、种族、属性、卡的种类不是效果**：效果无效也不变；攻击力变化里只有这张卡自己的效果给的部分
（`Monster.own`）消失 -/
theorem Monster.negate_stats (m : Monster) :
    m.negate.spec.level = m.spec.level ∧ m.negate.spec.atk = m.spec.atk ∧ m.negate.spec.dfn = m.spec.dfn ∧
      m.negate.spec.race = m.spec.race ∧ m.negate.spec.attr = m.spec.attr ∧ m.negate.spec.tuner = m.spec.tuner ∧
      m.negate.spec.normal = (m.spec.normal && !m.asleep) ∧ m.negate.spec.extra = m.spec.extra ∧
      m.negate.atk = m.spec.atk + (m.atkBonus - m.own.atkUp) ∧
      m.negate.name = m.name ∧ m.negate.id = m.id ∧ m.negate.pos = m.pos :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **离场之后恢复原本的样子**：送去墓地、除外、回到手卡的是原本的卡（`Monster.toCard` 用 `Monster.orig`）；
再被无效一次也一样 -/
theorem Monster.negate_toCard (m : Monster) : m.negate.toCard = m.toCard ∧ m.negate.orig = m.orig ∧
    m.negate.negate.orig = m.orig := ⟨rfl, rfl, rfl⟩

/-- **效果无效的怪兽的诱发效果照样诱发**：「特殊召唤成功时」「召唤成功时」「反转时」……都和没有无效时一样 -/
theorem Monster.negate_fires (m : Monster) (hg : m.spec.gemini = false) (side : Side) (ev : TrigEvent) :
    m.negate.fires side ev = m.fires side ev := by
  have h : m.negate.spec.trigger = m.spec.trigger := by simp [Monster.negate, MonsterSpec.strip, hg]
  unfold Monster.fires
  rw [h]; rfl

/-- 刚出现在场上的怪兽都这样：二重怪兽还没有再度召唤，本来就没有诱发效果 -/
theorem Monster.negate_doze_fires (m : Monster) (hb : m.base = none) (side : Side) (ev : TrigEvent) :
    m.doze.negate.fires side ev = m.doze.fires side ev := by
  cases hg : m.spec.gemini with
  | false => exact Monster.negate_fires _ (by rw [Monster.doze_eq m hg]; exact hg) side ev
  | true =>
    have h1 : m.doze.spec.trigger = none := by simp [Monster.doze, hg, hb, MonsterSpec.dormant, MonsterSpec.strip]
    have h2 : m.doze.negate.spec.trigger = none := by simp [Monster.negate, MonsterSpec.strip, h1]
    unfold Monster.fires
    rw [h1, h2]

/-- **在场上诱发的效果记住那只怪兽**（`Pend.mon`）：发动之后连锁上的这一环也记着（`Link.mon`），
结算时那只怪兽还在场上、效果无效的话不处理（`State.resolveBody_monNegated`） -/
theorem Monster.fires_mon (m : Monster) (side : Side) (ev : TrigEvent) (hev : ev.isToGrave = false)
    (hn : ev ≠ .negated) : ∀ p ∈ m.fires side ev, p.mon = some m.id := by
  intro p hp
  unfold Monster.fires at hp
  split at hp
  · split at hp
    · cases ev <;> simp_all [TrigEvent.isToGrave]
    · simp at hp
  · simp at hp

/-- **废品同调士、黑色炸弹球**：对象还在墓地里、能特殊召唤的话，效果无效地特殊召唤；
它「特殊召唤成功时」的效果和没有无效时一样诱发（发动了也不处理） -/
theorem State.resolve_reborn_negate (s : State) (who side : Side) (own : Bool) (f : CardFilter) (dfn : Bool)
    (i j : Nat) (c : Card) (z : Zone) {spec : MonsterSpec} (hj : graveIdx side s.graveOut i = some j)
    (hc : (s.player side).grave[j]? = some c) (hk : c.kind = .monster spec)
    (hok : (placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
      s.maySpecial who c .effect) = true) :
    ((s.resolve who (.reborn own f dfn true) (some (.grave side i c z))).player who).monsters =
      (s.player who).monsters ++
        [Monster.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
            foreign := side != who, zone := z, pos := if dfn then .defense else .attack }] ∧
      (s.resolve who (.reborn own f dfn true) (some (.grave side i c z))).pending =
        segoc (s.pending ++
          (Monster.doze
            { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, foreign := side != who,
              zone := z, pos := if dfn then .defense else .attack }).fires who (.specialSummon .effect)) := by
  simp only [Bool.and_eq_true] at hok
  simp only [State.resolve, hj, hc, hk, beq_self_eq_true, hok.1, hok.2, Bool.and_self, ↓reduceIte,
    Monster.wake_false, Monster.negateIf, State.addPending]
  cases who <;> cases side <;> refine ⟨rfl, ?_⟩ <;> rw [Monster.negate_doze_fires _ rfl] <;> rfl

/-- **效果无效的特殊召唤**（缔结契约的龙之战士、黑羽-苍炎之修罗）：从卡组、手卡特殊召唤的怪兽
「特殊召唤成功时」的效果和没有无效时一样诱发（发动了也不处理） -/
theorem State.resolve_summonCard_negate_pending (s : State) (who : Side) (src : SummonFrom) (f : CardFilter)
    (pos : Option Position) (fromDeck : Bool) (c : Card) (d : Bool) {spec : MonsterSpec}
    (hk : c.kind = .monster spec) (hn : src.negate = true)
    (hc : (if fromDeck then (s.player who).deck else (s.player who).hand).contains c = true)
    (hroom : mainCount (s.player who).monsters < maxMonsters) :
    (s.resolve who (.summonCard src f pos) (some (.card fromDeck c d))).pending =
      segoc (s.pending ++
        (Monster.doze { id := s.nextId, name := c.name, spec := spec, series := c.series,
                        pos := if d then .defense else .attack, summoned := true, limit := src.limit,
                        improper := src.ritual && !c.proper,
                        immunes := (src.immune.map (who, ·)).toList }).fires who (.specialSummon .effect)) := by
  rw [State.resolve_summonCard_pending s who src f pos fromDeck c d hk hc hroom, hn]
  simp only [Monster.negateIf, ↓reduceIte, Monster.negate_doze_fires]

/-- **效果无效的怪兽的效果不处理**：连锁上的效果结算时，发动那个效果的怪兽还在场上、效果被无效了的话
（禁忌的圣杯连锁怪兽的效果），那一环什么都不做（ygopro `solve_chain`：`STATUS_DISABLED` 的卡的、
还有关系的连锁的效果无效） -/
theorem State.resolveBody_monNegated {s : State} {neg : List Nat} {pos : Nat} {l : Link} {m : Monster}
    (hl : l.mon = some m.id) (hm : m ∈ s.me.monsters ++ s.opp.monsters) (hb : m.muted = true) :
    s.resolveBody neg pos l = (s.skipLink (decide (pos ∈ neg)) l, neg) := by
  have h : s.monNegated l = true := by
    simp only [State.monNegated, hl, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact Or.inr ⟨m, hm, rfl, hb⟩
  unfold State.resolveBody
  simp [h]

/-- **发动时效果已经无效的怪兽的效果不处理**：那只怪兽之后离场了（比如解放自己作为代价）也一样
（ygopro 的 `add_chain` 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`，离场时不重置） -/
theorem State.resolveBody_linkNegated {s : State} {neg : List Nat} {pos : Nat} {l : Link} {id : Nat}
    (hl : l.mon = some id) (hd : l.negated = true) :
    s.resolveBody neg pos l = (s.skipLink (decide (pos ∈ neg)) l, neg) := by
  have h : s.monNegated l = true := by simp [State.monNegated, hl, hd]
  unfold State.resolveBody
  simp [h]

/-- **效果无效的怪兽照样能发动起动效果**：发动之后连锁上的这一环记着这只怪兽，效果已经无效的话记下来
（`Link.negated`，结算时不处理：`State.resolveBody_linkNegated`） -/
theorem State.ignite_negated {s t : State} {i : Nat} {ts : List Nat} {tg : Option Target} {m : Monster}
    (hm : s.me.monsters[i]? = some m) (h : s.ignite i ts tg = some t) :
    ∃ l, t.chain.head? = some l ∧ l.mon = some m.id ∧ l.negated = m.muted := by
  unfold State.ignite at h
  split at h
  · rename_i m' hm'
    rw [hm] at hm'
    cases hm'
    split at h
    · split at h
      · dsimp only at h
        split at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨_, rfl, rfl, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h


/-- **禁忌的圣杯**：结算时对象还表侧表示在场上的话，攻击力上升，效果也无效（`Monster.base` 记下原本的样子） -/
theorem State.resolve_pump_negate (s : State) (who side : Side) (p : Pump) (id : Nat) (hn : p.negate = true) :
    ∀ m ∈ ((s.resolve who (.pump p) (some (.monster id))).player side).monsters, m.id = id → m.faceUp = true →
      m.base.isSome = true := by
  intro m hm hid hf
  cases who <;> cases side <;>
    simp only [State.resolve, State.updateMonster, State.modifyPlayer, State.player, List.mem_map] at hm <;>
    obtain ⟨a, -, rfl⟩ := hm <;> by_cases h1 : a.id = id <;> by_cases h2 : a.faceUp = true <;>
    cases ht : p.twice <;> cases ha : p.anyTime <;> cases hi : p.immune <;>
      simp_all [Monster.negateIf, Monster.negate, Monster.faceUp, Monster.exempted]

/-! ## 「被丢弃时」的效果 -/

/-- **「被丢弃时」的效果什么时候诱发**（`TrigWhen.discarded e o`）：被丢弃的手卡是这样的怪兽卡的话，`e` 为真的
（「被效果丢弃时」：暗黑界的刺客 卡其、暗黑界的策士 格林）作为代价丢弃时不诱发，`o` 为真的（「被对方的效果丢弃时」：
电蛇）被自己的效果丢弃时不诱发，`e`、`o` 都是假的（魔轰神兽 凯希）怎么丢弃都诱发。诱发的效果由持有者发动 -/
theorem Card.discardFires_spec {c : Card} {spec : MonsterSpec} {t : TrigAbility} {e o : Bool} (who : Side)
    (byEffect byOpp : Bool) (hk : c.kind = .monster spec) (ht : spec.trigger = some t) (hw : t.when = .discarded e o) :
    c.discardFires who byEffect byOpp =
      if (!e || byEffect) && (!o || byOpp) then
        [{ who, name := c.name, effect := t.effect, optional := t.optional, once := t.once, canMiss := t.canMiss }]
      else [] := by
  unfold Card.discardFires
  rw [hk]
  simp only [ht, hw]

/-- 丢弃的卡诱发的效果都是它自己的「被丢弃时」的效果，丢弃的方法满足它的条件（作为代价丢弃的只有「被丢弃时」都诱发的，
被自己的效果丢弃的没有「被对方的效果丢弃时」的） -/
theorem Card.discardFires_when {c : Card} {who : Side} {byEffect byOpp : Bool} {p : Pend}
    (h : p ∈ c.discardFires who byEffect byOpp) :
    ∃ spec t e o, c.kind = .monster spec ∧ spec.trigger = some t ∧ t.when = .discarded e o ∧
      (e = true → byEffect = true) ∧ (o = true → byOpp = true) := by
  unfold Card.discardFires at h
  split at h
  · rename_i spec hk
    cases ht : spec.trigger with
    | none => simp [ht] at h
    | some t =>
      cases hw : t.when with
      | discarded a b =>
        simp only [ht, hw] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
          refine ⟨spec, t, a, b, hk, ht, hw, fun ha => ?_, fun hb => ?_⟩
          · rcases hc.1 with h' | h' <;> simp_all
          · rcases hc.2 with h' | h' <;> simp_all
        · simp at h
      | _ => simp [ht, hw] at h
  · simp at h

/-- 丢弃的卡诱发的效果：由丢弃的卡的持有者在墓地里发动（不记着场上的怪兽） -/
theorem Card.discardFires_mem {c : Card} {who : Side} {e o : Bool} {p : Pend} (h : p ∈ c.discardFires who e o) :
    p.who = who ∧ p.name = c.name ∧ p.mon = none := by
  unfold Card.discardFires at h
  split at h
  · rename_i spec _
    cases ht : spec.trigger with
    | none => simp [ht] at h
    | some t =>
      cases hw : t.when with
      | discarded a b =>
        simp only [ht, hw] at h
        split at h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨rfl, rfl, rfl⟩
        · simp at h
      | _ => simp [ht, hw] at h
  · simp at h

theorem discardFires_mem {cs : List Card} {who : Side} {e o : Bool} {p : Pend} (h : p ∈ discardFires who e o cs) :
    ∃ c ∈ cs, p.who = who ∧ p.name = c.name ∧ p.mon = none := by
  unfold discardFires at h
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 h
  exact ⟨c, hc, Card.discardFires_mem hp⟩

/-- **天使的施舍的结算**：丢弃的卡（被自己的效果丢弃）的「被丢弃时」的效果加入待处理的队列 -/
theorem State.resolve_drawDiscard_pending (s : State) (who : Side) (n m : Nat) (hs : List Nat)
    (h : (s.player who).discardOk n m hs = true) :
    (s.resolve who (.drawDiscard n m) (some (.discard hs))).pending =
      segoc (s.pending ++ discardFires who true false (pickIdxs hs ((s.player who).draw n).hand)) := by
  simp only [State.resolve, h, ↓reduceIte, State.addPending, State.modifyPlayer_pending]

/-- **手札抹杀、变形壶的结算**：双方丢弃的卡的「被丢弃时」的效果加入待处理的队列；对方的卡是被对方的效果丢弃的
（电蛇的效果诱发） -/
theorem State.resolve_handReset_pending (s : State) (who : Side) (n : Option Nat) (r : Option Ref) :
    (s.resolve who (.handReset n) r).pending =
      segoc (s.pending ++ (discardFires who true false (s.player who).hand ++
        discardFires who.other true true (s.player who.other).hand)) := by
  cases r <;> simp only [State.resolve, State.addPending, State.modifyPlayer_pending]

/-- **作为发动的代价丢弃**：丢弃的卡的「被丢弃时」的效果（作为代价丢弃的：`byEffect` 为假）和解放的怪兽诱发的效果
一起放在连锁的这一环上（不会错过时点的），这一环结算之后发动 -/
theorem State.pushLink_after (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref)
    (src : Option Nat) (d : List Nat) :
    ∃ l, (s.pushLink fromHand i c e r src d).chain = l :: s.chain ∧
      l.after = ((s.paid fromHand i c d).pending ++ if c.sendCost then [] else
        discardFires s.priority false false (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c))).filter
        fun p => !p.misses :=
  ⟨_, rfl, rfl⟩

/-- **「从手卡送去墓地」的代价**（魔法再生、电脑网挖矿）不是丢弃：送去墓地的卡什么都不诱发 -/
theorem State.pushLink_after_send (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref)
    (src : Option Nat) (d : List Nat) (h : c.sendCost = true) :
    ∃ l, (s.pushLink fromHand i c e r src d).chain = l :: s.chain ∧
      l.after = (s.paid fromHand i c d).pending.filter fun p => !p.misses :=
  ⟨_, rfl, by simp [h]⟩

/-! ## 诱发效果的「全部破坏」 -/

/-- **「某种属性以外的怪兽」**：`notAttrs` 里的属性的表侧表示怪兽不满足条件（狂怒大地不破坏表侧表示的地属性怪兽） -/
theorem MonsterFilter.matches_notAttrs {f : MonsterFilter} {who side : Side} {m : Monster}
    (hu : m.faceUp = true) (ha : m.spec.attr ∈ f.notAttrs) : f.matches who side m = false := by
  simp [MonsterFilter.matches, hu, ha]

/-- **「里侧表示的怪兽」不看属性**：狂怒大地这样的条件（`faceDown := true`、`notAttrs`）选得到所有里侧表示的怪兽，
里侧表示的地属性怪兽也一样（ygopro：`c:IsFacedown() or c:GetAttribute()~=ATTRIBUTE_EARTH`） -/
theorem MonsterFilter.matches_faceDown_notAttrs (who side : Side) (as : List Attribute) {m : Monster}
    (hd : m.faceUp = false) :
    ({ faceDown := true, notAttrs := as } : MonsterFilter).matches who side m = true := by
  simp [MonsterFilter.matches, hd]

/-- **「N 星怪兽」**：`minLevel`、`maxLevel` 都是 `n` 的条件只选得到现在的等级正好是 `n` 的怪兽
（死之四星瓢虫；超量怪兽、连接怪兽的等级是 0，选不到） -/
theorem MonsterFilter.matches_level {f : MonsterFilter} {who side : Side} {m : Monster} {n : Nat}
    (h1 : f.minLevel = n) (h2 : f.maxLevel = n) (hn : n < 12) (h : f.matches who side m = true) : m.level = n := by
  simp only [MonsterFilter.matches, h1, h2, levelMax_eq hn, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- 诱发效果的全部破坏结算时不会让局面「变大」（`TrigEffect.safe`：可以是任何时候诱发的诱发效果，也可以是起动效果），
效果和魔法卡的全部破坏一样（`Effect.destroyMonsters`） -/
theorem TrigEffect.destroyMonsters_safe (mine opp : Bool) (f : MonsterFilter) :
    (TrigEffect.destroyMonsters mine opp f).safe = true ∧
      (TrigEffect.destroyMonsters mine opp f).toEffect = .destroyMonsters mine opp f := ⟨rfl, rfl⟩

/-- **全部破坏的结算**：发动的一方 `who` 的诱发效果 `TrigEffect.destroyMonsters mine opp f` 结算之后，
范围内的一方场上没有要破坏的怪兽了（`MonsterFilter.hits`：满足 `f` 的，「这张卡以外的」的话除了记着的发动的怪兽 `r`） -/
theorem State.resolve_trig_destroyMonsters (s : State) (who side : Side) (mine opp : Bool) (f : MonsterFilter)
    (r : Option Ref) (hs : (side = who ∧ mine = true) ∨ (side = who.other ∧ opp = true)) :
    ((s.resolve who (TrigEffect.destroyMonsters mine opp f).toEffect r).player side).monsters.all
      (fun m => !f.hits who side r m) = true := by
  simp only [TrigEffect.toEffect, State.resolve]
  cases side <;> cases who <;> cases mine <;> cases opp <;>
    simp_all [State.removeMonsters_monsters, Side.other, List.all_filter]

/-- 不是「这张卡以外的」的话（黑洞、狂怒大地），要破坏的就是满足 `f` 的怪兽 -/
theorem MonsterFilter.hits_eq {f : MonsterFilter} (hf : f.others = false) (who side : Side) (r : Option Ref)
    (m : Monster) :
    f.hits who side r m = f.matches who side m := by
  simp [MonsterFilter.hits, hf]

/-- **全部破坏只破坏范围内满足条件的怪兽**：结算之后每一方场上的怪兽正好是原来的怪兽去掉范围内要破坏的那些，
顺序不变（别的怪兽留在原来的位置） -/
theorem State.resolve_trig_destroyMonsters_keep (s : State) (who side : Side) (mine opp : Bool) (f : MonsterFilter)
    (r : Option Ref) :
    ((s.resolve who (TrigEffect.destroyMonsters mine opp f).toEffect r).player side).monsters =
      (s.player side).monsters.filter fun m =>
        !((side = who ∧ mine = true ∨ side = who.other ∧ opp = true) && f.hits who side r m) := by
  simp only [TrigEffect.toEffect, State.resolve]
  cases mine <;> cases opp <;> cases side <;> cases who <;>
    simp [State.removeMonsters_monsters, Side.other] <;>
    exact (List.filter_eq_self.2 (by simp)).symm

/-! ## 诱发效果的发动条件 -/

/-- **发动条件不成立的话不能发动**：诱发的效果 `p` 的发动条件（`TrigCond`）现在不成立的话，以任何对象发动都不合法 -/
theorem State.trigRef_cond {s : State} {p : Pend} (hc : s.trigCond p.who p.cond = false) (t : Option Target) :
    s.trigRef p t = none := by
  simp [State.trigRef, hc]

/-- 发动条件不成立的诱发效果现在不能发动（`State.canTrigger`） -/
theorem State.canTrigger_cond {s : State} {p : Pend} (hc : s.trigCond p.who p.cond = false) :
    s.canTrigger p = false := by
  simp [State.canTrigger, State.trigRef_cond hc]

/-- **发动条件在发动的时候检查**：待处理的诱发效果里，发动条件现在不成立的那个不能发动（加入连锁） -/
theorem State.trigger_cond {s : State} {p q : Pend} {ps : List Pend} {k : Nat} (hr : s.resolving = none)
    (hp : s.pending = p :: ps) (hq : (p :: ps)[k]? = some q) (hc : s.trigCond q.who q.cond = false)
    (t : Option Target) : s.step (.trigger k t) = none := by
  unfold State.step
  split
  · rfl
  · rw [State.stepCore_cons hr hp]
    simp [State.pendStep, hq, State.trigRef_cond hc]

/-- 发动条件不成立的效果，即使是必发效果，也可以不发动 -/
theorem State.cond_skip {s : State} {p : Pend} {ps : List Pend} (hr : s.resolving = none)
    (hp : s.pending = p :: ps) (hc : s.trigCond p.who p.cond = false) :
    s.step .pass = some (({ s with pending := ps } : State).afterPend.adjust s.battle.isSome) ∨
      s.gameOver = true := by
  unfold State.step
  split
  · exact Or.inr ‹_›
  · rw [State.stepCore_cons hr hp]
    exact Or.inl (by simp [State.pendStep, State.canTrigger_cond hc])

/-- 没有发动条件的诱发效果（`TrigCond.free`）：只看卡名的限制、「不能发动……」（`State.gagged`）、还能发动几次
「会让局面变大的效果」（`Player.effectsLeft`）、对象（`State.aimOk`）和效果自己的要求 -/
theorem State.trigRef_free {s : State} {p : Pend} (hc : p.cond = .free) (t : Option Target) :
    s.trigRef p t =
      if !(s.player p.who).locked.contains p.name && !s.usedUp p && (!s.gagged p.who (.fx p.spellFx) &&
          decide (p.effect.units ≤ (s.player p.who).effectsLeft)) && s.rangeFor t &&
          s.aimOk (.of p.who none p.spellFx p.effect.toEffect p.mon) p.effect.toEffect t then
        s.refFor p.who p.effect.toEffect t
      else none := by
  simp [State.trigRef, hc, State.trigCond]

/-- **诱发的效果带着这只怪兽的发动条件**（国王骑士、机甲士兵、自然南瓜、锁链共鸣者） -/
theorem Monster.fires_cond {m : Monster} {side : Side} {ev : TrigEvent} {t : TrigAbility}
    (ht : m.spec.trigger = some t) : ∀ p ∈ m.fires side ev, p.cond = t.cond := by
  intro p hp
  simp only [Monster.fires, ht] at hp
  split at hp
  · simp at hp
    rw [hp]
  · simp at hp

/-- **「自己场上没有别的怪兽」**（机甲士兵）：自己场上的怪兽（包括里侧表示的）只有 1 只 -/
theorem State.trigCond_alone (s : State) (who : Side) :
    s.trigCond who .alone = true ↔ (s.player who).monsters.length = 1 := by
  simp [State.trigCond]

/-- **「对方场上有怪兽」**（自然南瓜）：对方场上有怪兽（包括里侧表示的） -/
theorem State.trigCond_oppHas (s : State) (who : Side) :
    s.trigCond who .oppHas = true ↔ (s.player who.other).monsters ≠ [] := by
  simp [State.trigCond]

/-- **「自己场上有……存在」**（国王骑士的「王后骑士」）：自己场上有满足条件的表侧表示怪兽 -/
theorem State.trigCond_control (s : State) (who : Side) (f : CardFilter) :
    s.trigCond who (.control f) = true ↔ ∃ m ∈ (s.player who).monsters, m.faceUp = true ∧ f.matches m.seen = true := by
  simp [State.trigCond]

/-- **「场上有同调怪兽存在」**（锁链共鸣者）：双方场上有表侧表示的同调怪兽，和哪一方发动无关 -/
theorem State.trigCond_synchro (s : State) (who : Side) :
    s.trigCond who .synchro = true ↔
      ∃ side : Side, ∃ m ∈ (s.player side).monsters, m.faceUp = true ∧ m.isSynchro = true := by
  constructor
  · intro h
    simp only [State.trigCond, List.any_append, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact ⟨.mine, m, hm, h⟩
    · exact ⟨.opp, m, hm, h⟩
  · rintro ⟨side, m, hm, h⟩
    cases side <;> simp only [State.trigCond, List.any_append, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    · exact Or.inl ⟨m, hm, h⟩
    · exact Or.inr ⟨m, hm, h⟩

/-! ## 战斗的三个时点：伤害步骤开始时、伤害计算后、伤害步骤结束时 -/

/-- **「伤害步骤开始时」「伤害计算后」「伤害步骤结束时」的效果只在那个时点诱发**：别的诱发效果不在这时诱发；
「攻击的场合」（`some true`）、「被攻击的场合」（`some false`）的效果只在这张卡攻击（被攻击）时诱发，`none` 两种都诱发 -/
theorem TrigWhen.firesOn_clash (w : TrigWhen) (t : BattleTime) (atk : Bool) :
    w.firesOn (.clash t atk) = true ↔ w = .clash t none ∨ w = .clash t (some atk) := by
  cases w <;> simp [TrigWhen.firesOn]
  rename_i u r
  cases r <;> cases u <;> cases t <;> simp

/-- 一次战斗里 `who` 一方战斗的怪兽：攻击的是回合玩家的怪兽，攻击对象是对方的 -/
theorem State.fighter_mine (s : State) (b : Attack) (hb : s.battle = some b) :
    s.fighter .mine = s.me.monster? b.attacker := by
  simp [State.fighter, hb]

theorem State.fighter_opp (s : State) (b : Attack) (hb : s.battle = some b) :
    s.fighter .opp = b.target.bind s.opp.monster? := by
  simp [State.fighter, hb]

/-- **和这张卡战斗的怪兽**：攻击的怪兽的是攻击对象，被攻击的怪兽的是攻击的怪兽（直接攻击的话没有） -/
theorem State.foe_mine (s : State) (b : Attack) (hb : s.battle = some b) :
    s.foe .mine = b.target.bind s.opp.monster? := by
  cases ht : b.target <;> simp [State.foe, State.fighter, Side.other, hb, ht]

theorem State.foe_opp (s : State) (b : Attack) (hb : s.battle = some b) :
    s.foe .opp = if b.target.isSome then s.me.monster? b.attacker else none := by
  simp [State.foe, State.fighter, Side.other, hb]

/-- **「攻击……表示的怪兽时」**（一刀两断侍、忍者头领 佐助、燃烧拳击手 击后脑勺拳手、纳米破坏者）：
攻击对象的表示形式在 `pos` 里、满足 `f` -/
theorem State.trigCond_foe (s : State) (who : Side) (pos : List Position) (f : MonsterFilter) :
    s.trigCond who (.foe pos f) = true ↔ ∃ d, s.foe who = some d ∧ d.pos ∈ pos ∧ f.matches who who.other d = true := by
  simp only [State.trigCond]
  cases s.foe who <;> simp

/-- 直接攻击时「攻击……表示的怪兽时」的发动条件不成立 -/
theorem State.trigCond_foe_direct (s : State) (who : Side) (pos : List Position) (f : MonsterFilter) (b : Attack)
    (hb : s.battle = some b) (ht : b.target = none) : s.trigCond who (.foe pos f) = false := by
  simp [State.trigCond, State.foe, hb, ht]

/-- **不诱发的话和以前一样**：战斗的怪兽没有发动条件成立的「伤害步骤开始时」的效果的话，攻击宣言的窗口关上之后
直接进入伤害计算前的窗口 -/
theorem State.battleStart_quiet {s : State} {b : Attack} (h : s.clashFires b .start = []) :
    s.battleStart b = s.toDamageCalc b := by
  simp [State.battleStart, h]

/-- 没有「伤害步骤开始时」这些效果的怪兽在战斗的三个时点都不诱发 -/
theorem Monster.fires_clash_none {m : Monster} (side : Side) (t : BattleTime) (atk : Bool)
    (h : ∀ x, m.spec.trigger = some x → ∀ r, x.when ≠ .clash t r) : m.fires side (.clash t atk) = [] := by
  unfold Monster.fires
  cases ht : m.spec.trigger with
  | none => rfl
  | some x =>
    have hw : x.when.firesOn (.clash t atk) = false := by
      cases hq : x.when.firesOn (.clash t atk) with
      | false => rfl
      | true =>
        rcases (TrigWhen.firesOn_clash _ _ _).1 hq with h1 | h1 <;> exact absurd h1 (h x ht _)
    simp [hw]

/-- 战斗的两只怪兽都没有时点 `t` 的效果的话，这个时点没有效果诱发 -/
theorem State.clashFires_none (s : State) (b : Attack) (t : BattleTime)
    (ha : ∀ m, s.me.monster? b.attacker = some m → m.fires .mine (.clash t true) = [])
    (hd : ∀ m, b.target.bind s.opp.monster? = some m → m.fires .opp (.clash t false) = []) :
    s.clashFires b t = [] := by
  unfold State.clashFires
  cases h1 : s.me.monster? b.attacker <;> cases h2 : b.target.bind s.opp.monster? <;>
    simp_all [Option.filter] <;> (repeat' split) <;> simp_all

/-- **里侧表示的怪兽不诱发**：「伤害步骤开始时」攻击对象还没有翻开，它的效果不诱发 -/
theorem State.clashFires_faceDown (s : State) (b : Attack) (t : BattleTime) (d : Monster)
    (ha : ∀ m, s.me.monster? b.attacker = some m → m.fires .mine (.clash t true) = [])
    (hd : b.target.bind s.opp.monster? = some d) (hf : d.faceUp = false) : s.clashFires b t = [] := by
  unfold State.clashFires
  cases h1 : s.me.monster? b.attacker <;> simp_all [Option.filter] <;> (repeat' split) <;> simp_all

/-- **诱发的话**：攻击进入「伤害步骤开始时」这一步，诱发的效果加入待处理的队列，打开伤害步骤里的窗口
（先处理诱发的效果），场上不变 -/
theorem State.battleStart_fires {s : State} {b : Attack} (hne : s.clashFires b .start ≠ []) :
    (s.battleStart b).pending = segoc (s.pending ++ s.clashFires b .start) ∧
      (s.battleStart b).battle = some { b with step := .started } ∧
      (s.battleStart b).window = some (.trigger true) ∧ (s.battleStart b).priority = .mine ∧
      (s.battleStart b).me = s.me ∧ (s.battleStart b).opp = s.opp := by
  have : (s.clashFires b .start).isEmpty = false := by cases h : s.clashFires b .start <;> simp_all
  simp [State.battleStart, this, State.openTriggers, State.addPending]

/-- **处理完「伤害步骤开始时」的连锁之后**：攻击还有效的话进入伤害计算前的窗口，否则（比如攻击对象被破坏了）
不进行伤害计算，伤害步骤结束（`State.endDamageStep`：长枪龙照样变成守备表示） -/
theorem State.afterChain_started {s : State} {b : Attack} (hp : s.hasPending = false) (hb : s.battle = some b)
    (hs : b.step = .started) (hg : s.gameOver = false) :
    s.afterChain = if s.attackValid b then s.toDamageCalc b else s.endDamageStep b := by
  unfold State.afterChain
  simp [hp, hb, hs, hg]

/-- **攻击对象在伤害步骤开始时被破坏的话不进行伤害计算**：这次攻击结束，没有战斗伤害，攻击对象也不会被翻开
（一刀两断侍破坏里侧守备表示的怪兽：它的反转效果不诱发） -/
theorem State.afterChain_started_gone {s : State} {b : Attack} {t : Nat} (hp : s.hasPending = false)
    (hb : s.battle = some b) (hs : b.step = .started) (hg : s.gameOver = false) (ht : b.target = some t)
    (hgone : s.opp.monster? t = none) : s.afterChain = s.endDamageStep b := by
  rw [State.afterChain_started hp hb hs hg]
  have : s.attackValid b = false := by
    unfold State.attackValid
    cases s.me.monster? b.attacker <;> simp [ht, hgone]
  simp [this]

/-- **发动时记住攻击对象**（不取对象）：攻击对象还在对方场上就能发动 -/
theorem State.refFor_destroyFoe (s : State) (who : Side) (pos : List Position) (f : MonsterFilter) :
    s.refFor who (.destroyFoe pos f) none = (s.foe who).map fun d => some (.monster d.id) := by
  simp only [State.refFor]
  cases s.foe who <;> rfl

/-- **破坏攻击对象的结算**：结算之后对方场上没有那只怪兽了，除非它已经不满足条件（变成了 `pos` 以外的表示形式等）
（一刀两断侍只看它还在不在，刷拉拉骑士还要守备表示，纳米破坏者还要表侧表示的 3 星以下） -/
theorem State.resolve_destroyFoe (s : State) (who : Side) (pos : List Position) (f : MonsterFilter) (id : Nat) :
    ((s.resolve who (.destroyFoe pos f) (some (.monster id))).player who.other).monsters =
      (s.player who.other).monsters.filter fun m => !(m.id == id && pos.contains m.pos && f.matches who who.other m) := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters]
  simp

/-- 破坏攻击对象的效果不碰自己场上的怪兽 -/
theorem State.resolve_destroyFoe_mine (s : State) (who : Side) (pos : List Position) (f : MonsterFilter) (id : Nat) :
    ((s.resolve who (.destroyFoe pos f) (some (.monster id))).player who).monsters = (s.player who).monsters := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters]
  cases who <;> simp [Side.other]

/-- 破坏攻击对象的诱发效果结算时不会让局面「变大」，不取对象 -/
theorem TrigEffect.destroyFoe_safe (pos : List Position) (f : MonsterFilter) :
    (TrigEffect.destroyFoe pos f).safe = true ∧ (TrigEffect.destroyFoe pos f).toEffect = .destroyFoe pos f ∧
      (Effect.destroyFoe pos f).safe = true ∧ (Effect.destroyFoe pos f).targeted = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 从手卡发动的起动效果（守墓的司令官、电虫、傀儡植物、傀儡虫、嗜杀恐龙、垃圾食人魔） -/

/-- **自己的主要阶段、开放状态**（`Trigger.main`）：只有回合玩家，没有响应窗口（所以也没有连锁） -/
theorem State.triggerOk_main (s : State) (who : Side) :
    s.triggerOk who .main = true ↔ who = .mine ∧ s.window = none ∧ s.isMain = true := by
  simp [State.triggerOk, State.isOpen, Option.isNone_iff_eq_none, and_assoc]

/-- **从手卡发动的起动效果的时点**：只能从手卡发动，只能是自己在自己的主要阶段、开放状态下发动
（战斗阶段、对方的回合、连锁里都不行） -/
theorem State.timingOk_main (s : State) (who : Side) (fromHand : Bool) {spec : MonsterSpec} {e : Effect}
    (h : spec.handTrap = some (.main, e)) :
    s.timingOk who fromHand (.monster spec) = true ↔
      fromHand = true ∧ who = .mine ∧ s.window = none ∧ s.isMain = true := by
  simp [State.timingOk, h, State.triggerOk, State.isOpen, Option.isNone_iff_eq_none, and_assoc]

/-- **速度 1**：从手卡发动的起动效果的速度是 1，不能连锁别的卡和效果 -/
theorem CardKind.speed_main {spec : MonsterSpec} {e : Effect} (h : spec.handTrap = some (.main, e)) :
    (CardKind.monster spec).speed = 1 := by
  simp [CardKind.speed, h]

/-- 手坑（时点不是 `Trigger.main` 的）的速度是 2 -/
theorem CardKind.speed_handTrap {spec : MonsterSpec} {tr : Trigger} {e : Effect} (h : spec.handTrap = some (tr, e))
    (ht : tr ≠ .main) : (CardKind.monster spec).speed = 2 := by
  cases tr <;> simp_all [CardKind.speed]

/-- **只能作为连锁的第 1 环**：局面良好的话，能发动从手卡发动的起动效果时没有连锁、没有要处理的诱发效果，
是回合玩家在自己的主要阶段从手卡发动 -/
theorem State.canActivate_main {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} {spec : MonsterSpec} {e : Effect} (hs : s.WF) (hk : c.kind = .monster spec)
    (h : spec.handTrap = some (.main, e)) (hc : s.canActivate fromHand i c t d = true) :
    fromHand = true ∧ s.window = none ∧ s.chain = [] ∧ s.priority = .mine ∧ s.hasPending = false ∧
      s.isMain = true := by
  simp only [State.canActivate, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ht⟩, -⟩, -⟩, -⟩, -⟩ := hc
  rw [hk, State.timingOk_main _ _ _ h] at ht
  obtain ⟨h1, -, h3, h4⟩ := ht
  obtain ⟨h5, h6, h7⟩ := hs.idle h3
  exact ⟨h1, h3, h5, h6, h7, h4⟩

/-- **是怪兽的效果的发动**：从手卡发动的怪兽效果那一环没有发动的卡，速度和卡一样，不是陷阱卡的发动；
之后对手可以用「怪兽的效果发动时」的卡连锁（天罚），「魔法卡发动时」「陷阱卡发动时」的卡不行 -/
theorem State.pushLink_monster (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref)
    (src : Option Nat) (d : List Nat) {spec : MonsterSpec} (hk : c.kind = .monster spec) :
    (s.pushLink fromHand i c e r src d).chain.head?.map (fun l => (l.card, l.speed, l.isTrap)) =
        some (none, c.kind.speed, false) ∧
      (s.pushLink fromHand i c e r src d).triggerOk s.priority.other (.monsterEffect true) = true ∧
      (s.pushLink fromHand i c e r src d).triggerOk s.priority.other .spellActivated = false ∧
      (s.pushLink fromHand i c e r src d).triggerOk s.priority.other .trapActivated = false := by
  have hm : c.isMonster = true := by simp [Card.isMonster, hk]
  have ht : c.kind.isTrap = false := by simp [hk, CardKind.isTrap]
  simp [State.pushLink, State.triggerOk, hm, ht]
  cases s.priority <;> simp [Side.other]

/-- **「这个卡名的效果 1 回合只能使用 1 次」被无效也算用过**：怪兽的效果那一环（没有发动的卡）被无效、
离开连锁时，发动时记下的卡名不去掉，这回合不能再用（垃圾食人魔；ygopro 的 `SetCountLimit`）。
「这个卡名的卡 1 回合只能发动 1 张」的魔法陷阱卡的发动被无效的话不算：`State.resolveBody_negated_once` -/
theorem State.resolveBody_negated_monster_locked {s : State} {neg : List Nat} {pos : Nat} {l : Link}
    (hn : pos ∈ neg) (hc : l.card = none) :
    ((s.resolveBody neg pos l).1.player l.who).locked = (s.player l.who).locked := by
  unfold State.resolveBody State.skipLink
  simp only [hn, decide_true, Bool.or_true, ↓reduceIte, hc]
  cases l.who <;> rfl

/-! ## 破坏攻击力最高（最低）的 1 只怪兽（槌击、万能地雷 阔剑式、地碎、地割） -/

/-- **发动条件**：不取对象，候选（`Top.ok`）至少有 1 只才能发动（ygopro 的 `IsExistingMatchingCard`） -/
theorem State.refFor_destroyTop (s : State) (who : Side) (t : Top) :
    s.refFor who (.destroyTop t) none =
      if [Side.mine, .opp].any fun w => (s.player w).monsters.any (t.ok who w) then some none else none := by
  simp only [State.refFor]

/-- **「最高的」的意思**：最高（`t.low` 为真时：最低）的怪兽不比双方场上的任何候选低（高） -/
theorem State.isTop_le {s : State} {who : Side} {t : Top} {side w : Side} {m x : Monster}
    (hm : s.isTop who t side m = true) (hx : x ∈ (s.player w).monsters) (hok : t.ok who w x = true) :
    if t.low then s.topStat t side m ≤ s.topStat t w x else s.topStat t w x ≤ s.topStat t side m := by
  unfold State.isTop at hm
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true] at hm
  obtain ⟨-, h1, h2⟩ := hm
  cases w
  · have h := h1 x hx
    simp only [hok, Bool.not_true, Bool.false_or] at h
    split <;> simp_all
  · have h := h2 x hx
    simp only [hok, Bool.not_true, Bool.false_or] at h
    split <;> simp_all

/-- 每一个结算时没有比它更高（低）的候选的候选都是「最高的」之一（相同的都算） -/
theorem State.isTop_of_le {s : State} {who : Side} {t : Top} {side : Side} {m : Monster}
    (hok : t.ok who side m = true)
    (hle : ∀ w, ∀ x ∈ (s.player w).monsters, t.ok who w x = true →
      if t.low then s.topStat t side m ≤ s.topStat t w x else s.topStat t w x ≤ s.topStat t side m) :
    s.isTop who t side m = true := by
  unfold State.isTop
  simp only [hok, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · cases hx' : t.ok who _ x
    · simp
    · have := hle _ x hx hx'
      split at this <;> simp_all

theorem exists_extreme {α : Type} (f : α → Nat) (low : Bool) :
    ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, if low then f a ≤ f b else f b ≤ f a
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by intro b hb; simp at hb; subst hb; split <;> exact Nat.le_refl _⟩
  | a :: b :: l, _ => by
    obtain ⟨c, hc, hmax⟩ := exists_extreme f low (b :: l) (by simp)
    by_cases hac : (if low then f a ≤ f c else f c ≤ f a)
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · split <;> exact Nat.le_refl _
      · have := hmax x hx
        split at hac <;> split at this <;> simp_all <;> omega
    · refine ⟨c, List.mem_cons_of_mem _ hc, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · split at hac <;> simp_all <;> omega
      · exact hmax x hx

/-- **一定有最高的**：有候选的话，最高（最低）的怪兽至少有 1 只；所以发动之后候选还在的话，结算时一定破坏 1 只 -/
theorem State.topCount_pos (s : State) (who : Side) (t : Top)
    (h : ∃ w, ∃ m ∈ (s.player w).monsters, t.ok who w m = true) : 0 < s.topCount who t := by
  let l := [Side.mine, .opp].flatMap fun w => ((s.player w).monsters.filter (t.ok who w)).map (w, ·)
  have hmem : ∀ w x, (w, x) ∈ l ↔ x ∈ (s.player w).monsters ∧ t.ok who w x = true := by
    intro w x
    cases w <;> simp [l]
  obtain ⟨w0, m0, hm0, hok0⟩ := h
  have hne : l ≠ [] := by
    intro he
    have := (hmem w0 m0).2 ⟨hm0, hok0⟩
    rw [he] at this
    simp at this
  obtain ⟨⟨w, m⟩, hwm, hmax⟩ := exists_extreme (fun p : Side × Monster => s.topStat t p.1 p.2) t.low l hne
  obtain ⟨hm, hok⟩ := (hmem w m).1 hwm
  have htop : s.isTop who t w m = true :=
    State.isTop_of_le hok fun w' x hx hx' => hmax (w', x) ((hmem w' x).2 ⟨hx, hx'⟩)
  have hc : 0 < (s.player w).monsters.countP (s.isTop who t w) := List.countP_pos_iff.2 ⟨m, hm, htop⟩
  unfold State.topCount
  cases w <;> omega

/-- **结算时选卡**：最高（最低）的有 2 只以上时，选的是双方场上其中 1 只（第 `i` 只），记住它；
不是最高的、或者最高的只有 1 只的话不能选 -/
theorem State.choiceRef_destroyTop (s : State) (who : Side) (t : Top) (side : Side) (i : Nat) (m : Monster)
    (hm : (s.player side).monsters[i]? = some m) :
    s.choiceRef who (.destroyTop t) (some (.monster side i)) =
      if 2 ≤ s.topCount who t ∧ s.isTop who t side m = true then some (.monster m.id) else none := by
  simp [State.choiceRef, hm]

/-- **相同的有几只时才要选**：结算到这一环时停下来选，正好是最高（最低）的怪兽有 2 只以上的时候；
只有 1 只（或者没有）的话照常结算，不用选（ygopro：`tg:GetCount()>1` 时才 `Select`） -/
theorem State.canChoose_destroyTop (s : State) (who : Side) (t : Top) :
    s.canChoose who (.destroyTop t) = decide (2 ≤ s.topCount who t) := by
  unfold State.canChoose State.choiceTargets
  have hbase : (s.baseTargets who).any (fun x => (s.choiceRef who (.destroyTop t) (some x)).isSome) = false := by
    rw [List.any_eq_false]
    intro x hx
    cases x with
    | monster side i =>
      exfalso
      simp [State.baseTargets, State.fusionTargets, State.ritualTargets, State.refillTargets] at hx
    | _ => simp [State.choiceRef]
  rw [List.any_append, hbase, Bool.false_or]
  by_cases h2 : 2 ≤ s.topCount who t
  · simp only [h2, decide_true]
    have hpos : 0 < (s.player .mine).monsters.countP (s.isTop who t .mine) ∨
        0 < (s.player .opp).monsters.countP (s.isTop who t .opp) := by
      unfold State.topCount at h2
      omega
    rw [List.any_eq_true]
    rcases hpos with hp | hp
    · obtain ⟨m, hm, hmt⟩ := List.countP_pos_iff.1 hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
      refine ⟨.monster .mine i, ?_, ?_⟩
      · simp [State.effectTargets, lt_length_of_getElem? hi]
      · simp [State.choiceRef, hi, h2, hmt]
    · obtain ⟨m, hm, hmt⟩ := List.countP_pos_iff.1 hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
      refine ⟨.monster .opp i, ?_, ?_⟩
      · simp [State.effectTargets, lt_length_of_getElem? hi]
      · simp [State.choiceRef, hi, h2, hmt]
  · simp only [h2, decide_false]
    rw [List.any_eq_false]
    intro x _
    cases x with
    | monster side i =>
      simp only [State.choiceRef]
      split
      · simp [show ¬ 2 ≤ s.topCount who t from h2]
      · simp
    | _ => simp [State.choiceRef]

/-- 只改变一方的誓约（`State.lift`） -/
abbrev State.setOaths (s : State) (w : Side) (g : List Oath → List Oath) : State :=
  s.modifyPlayer w fun p => { p with oaths := g p.oaths }

/-! 誓约不影响攻击力·守备力：一项一项地证（整个攻击力一起展开的话内核比较不过来） -/

theorem State.mods_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster)
    {z : List Nat} : (s.setOaths w g).mods side m z = s.mods side m z := by cases w <;> rfl

theorem State.boost_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster)
    {z : List Nat} : (s.setOaths w g).boost side m z = s.boost side m z := by cases w <;> rfl

theorem State.battleMod_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster) :
    (s.setOaths w g).battleMod side m = s.battleMod side m := by cases w <;> rfl

theorem State.auraPer_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (m : Monster) {z : List Nat} :
    (s.setOaths w g).auraPer m z = s.auraPer m z := by cases w <;> rfl

theorem State.flux_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster)
    {z : List Nat} : (s.setOaths w g).flux side m z = s.flux side m z := by cases w <;> rfl

theorem State.perCount_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster)
    (p : StatPer) : (s.setOaths w g).perCount side m p = s.perCount side m p := by
  cases w <;> cases side <;> rfl

/-- 誓约不改变怪兽不受哪些卡的影响 -/
theorem State.deaf_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster) :
    (s.setOaths w g).deaf side m = s.deaf side m := by
  cases w <;> rfl

theorem State.atkWith_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster)
    (c : Mods) : (s.setOaths w g).atkWith side m c = s.atkWith side m c := by
  simp only [State.atkWith, State.deaf_setOaths, State.mods_setOaths, State.boost_setOaths, State.battleMod_setOaths,
    State.auraPer_setOaths, State.flux_setOaths, State.atkPerBonus, State.atkPerLoss, State.perCount_setOaths]

theorem State.clashMods_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster) :
    (s.setOaths w g).clashMods side m = s.clashMods side m := by
  simp only [State.clashMods, State.atkNoClash, State.atkWith_setOaths]
  cases w <;> rfl

theorem State.atkOf_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster) :
    (s.setOaths w g).atkOf side m = s.atkOf side m := by
  simp only [State.atkOf, State.clashMods_setOaths, State.atkWith_setOaths]

theorem State.defOf_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (side : Side) (m : Monster) :
    (s.setOaths w g).defOf side m = s.defOf side m := by
  simp only [State.defOf, State.deaf_setOaths, State.clashMods_setOaths, State.mods_setOaths, State.battleMod_setOaths,
    State.auraPer_setOaths, State.flux_setOaths, State.defPerBonus, State.defPerLoss, State.perCount_setOaths]

theorem State.isTop_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (who : Side) (t : Top)
    (side : Side) (m : Monster) : (s.setOaths w g).isTop who t side m = s.isTop who t side m := by
  simp only [State.isTop, State.topStat, State.atkOf_setOaths, State.defOf_setOaths]
  cases w <;> rfl

theorem State.topCount_setOaths (s : State) (w : Side) (g : List Oath → List Oath) (who : Side) (t : Top) :
    (s.setOaths w g).topCount who t = s.topCount who t := by
  have h : ∀ side, (s.setOaths w g).isTop who t side = s.isTop who t side :=
    fun side => funext (State.isTop_setOaths s w g who t side)
  simp only [State.topCount, h]
  cases w <;> rfl

/-- 「这张卡的效果」的例外只动誓约，最高的怪兽有几只不变 -/
theorem State.lift_topCount (s : State) (l : Link) (who : Side) (t : Top) :
    (s.lift l).topCount who t = s.topCount who t := by
  unfold State.lift
  split
  · exact State.topCount_setOaths s l.who (·.erase l.ownOath) who t
  · rfl

/-- **连锁结算停下来**：结算到破坏最高的怪兽的一环时，决斗还没结束、这一环没有被无效（也没有被人造人-念力震慑者、
王宫的通告无效：`State.trapNegated`；怪兽的效果没有被无效：`State.monNegated`）、最高的有 2 只以上的话
停下来等发动的一方选（`State.resolveFrom`），否则照常结算 -/
theorem State.needsChoice_destroyTop (s : State) (neg : List Nat) (pos : Nat) (l : Link) (t : Top)
    (he : l.effect = .destroyTop t) :
    s.needsChoice neg pos l =
      (!s.gameOver && !decide (pos ∈ neg) && !s.monNegated l && !s.trapNegated l &&
        decide (2 ≤ s.topCount l.who t)) := by
  simp only [State.needsChoice, he, State.canChoose_destroyTop, State.lift_topCount]

/-- **结算（不用选的时候）**：最高（最低）的怪兽破坏（只有 1 只；没有候选的话什么都不破坏），别的怪兽留在场上 -/
theorem State.resolve_destroyTop (s : State) (who : Side) (t : Top) (w : Side) :
    ((s.resolve who (.destroyTop t) none).player w).monsters =
      (s.player w).monsters.filter fun m => !s.isTop who t w m := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
  cases w <;> simp

/-- 所以不用选的时候，双方场上的怪兽正好少了 `State.topCount` 只（最高的只有 1 只的话就是 1 只） -/
theorem State.resolve_destroyTop_count (s : State) (who : Side) (t : Top) :
    let r := s.resolve who (.destroyTop t) none
    (r.player .mine).monsters.length + (r.player .opp).monsters.length + s.topCount who t =
      (s.player .mine).monsters.length + (s.player .opp).monsters.length := by
  intro r
  simp only [r, State.resolve_destroyTop, State.topCount]
  have h : ∀ (p : Monster → Bool) (l : List Monster), (l.filter fun a => !p a).length + l.countP p = l.length := by
    intro p l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.countP_cons, List.length_cons]
      cases p a <;> simp <;> omega
  have h1 := h (s.isTop who t .mine) (s.player .mine).monsters
  have h2 := h (s.isTop who t .opp) (s.player .opp).monsters
  omega

/-- **结算（选了的时候）**：破坏选的那只（编号 `id`），别的怪兽留在场上 -/
theorem State.resolve_destroyTop_chosen (s : State) (who : Side) (t : Top) (id : Nat) (w : Side) :
    ((s.resolve who (.destroyTop t) (some (.monster id))).player w).monsters =
      (s.player w).monsters.filter fun m => !(m.id == id) := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
  cases w <;> simp

/-- 破坏最高的怪兽的效果结算时不会让局面「变大」，不取对象（发动时不选，相同的话结算时才选） -/
theorem Effect.destroyTop_safe (t : Top) :
    (Effect.destroyTop t).safe = true ∧ (Effect.destroyTop t).targeted = false := ⟨rfl, rfl⟩

/-! ## 从卡组送去墓地（愚蠢的埋葬、终末之骑士） -/

/-- **送去墓地的卡和从卡组检索一样选**：只能选自己卡组里满足条件的卡（`.deck i false`，选的是那张卡本身），
手卡、墓地、额外卡组的卡都选不到 -/
theorem State.choiceRef_dump (s : State) (who : Side) (f : CardFilter) (lock : Bool) (t : Option Target) :
    s.choiceRef who (.dump f) t = s.choiceRef who (.search f lock false) t := by
  rcases t with _ | t
  · rfl
  · cases t <;> try rfl
    all_goals (rename_i i d; cases d <;> rfl)

/-- **能不能发动**：自己卡组里有满足条件的卡才有可以选的卡（ygopro：`IsExistingMatchingCard(…,tp,LOCATION_DECK,0,1,nil)`） -/
theorem State.canChoose_dump (s : State) (who : Side) (f : CardFilter) :
    s.canChoose who (.dump f) = (s.player who).deck.any f.matches := by
  unfold State.canChoose State.choiceTargets
  rw [List.any_append, show s.effectTargets who (.dump f) = [] from rfl, List.any_nil, Bool.or_false]
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, -, hs⟩
    cases x with
    | deck i d =>
      cases d with
      | true => simp [State.choiceRef] at hs
      | false =>
        simp only [State.choiceRef] at hs
        cases hc : (s.player who).deck[i]? with
        | none => simp [hc] at hs
        | some c =>
          simp only [hc] at hs
          refine ⟨c, List.mem_of_getElem? hc, ?_⟩
          split at hs
          · assumption
          · simp at hs
    | _ => simp [State.choiceRef] at hs
  · rintro ⟨c, hc, hm⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    refine ⟨.deck i false, ?_, ?_⟩
    · simp [State.baseTargets, lt_length_of_getElem? hi]
    · simp [State.choiceRef, hi, hm]

/-- 发动（不取对象）：可以选的卡有的话才能发动 -/
theorem State.refFor_dump (s : State) (who : Side) (f : CardFilter) :
    s.refFor who (.dump f) none = if (s.player who).deck.any f.matches then some none else none := by
  simp only [State.refFor, State.canChoose_dump]

/-- 「这张卡的效果」的例外只动誓约，卡组不变 -/
theorem State.lift_deck (s : State) (l : Link) (w : Side) : ((s.lift l).player w).deck = (s.player w).deck := by
  unfold State.lift
  split
  · cases l.who <;> cases w <;> rfl
  · rfl

/-- **连锁结算停下来**：结算到送去墓地的一环时，决斗还没结束、这一环没有被无效（`State.monNegated`、`State.trapNegated` 也算）、
卡组里还有满足条件的卡的话
停下来等发动的一方选；没有的话照常结算（什么都不做） -/
theorem State.needsChoice_dump (s : State) (neg : List Nat) (pos : Nat) (l : Link) (f : CardFilter)
    (he : l.effect = .dump f) :
    s.needsChoice neg pos l =
      (!s.gameOver && !decide (pos ∈ neg) && !s.monNegated l && !s.trapNegated l &&
        (s.player l.who).deck.any f.matches) := by
  simp only [State.needsChoice, he, State.canChoose_dump, State.lift_deck]

/-- **结算**：选的卡离开卡组，放在自己墓地的最后；手卡、场上的怪兽不变 -/
theorem State.resolve_dump (s : State) (who : Side) (f : CardFilter) (c : Card) (d : Bool)
    (hc : (s.player who).deck.contains c = true) :
    let p := (s.resolve who (.dump f) (some (.card true c d))).player who
    p.deck = (s.player who).deck.erase c ∧ p.grave = (s.player who).grave ++ [c] ∧
      p.hand = (s.player who).hand ∧ p.monsters = (s.player who).monsters := by
  simp only [State.resolve, hc, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player]

/-- 卡组少 1 张，墓地多 1 张 -/
theorem State.resolve_dump_count (s : State) (who : Side) (f : CardFilter) (c : Card) (d : Bool)
    (hc : (s.player who).deck.contains c = true) :
    let p := (s.resolve who (.dump f) (some (.card true c d))).player who
    p.deck.length + 1 = (s.player who).deck.length ∧ p.grave.length = (s.player who).grave.length + 1 := by
  obtain ⟨h1, h2, -, -⟩ := State.resolve_dump s who f c d hc
  refine ⟨?_, ?_⟩
  · rw [h1]; exact length_erase_of_contains hc
  · rw [h2]; simp

/-- **对方的卡不受影响** -/
theorem State.resolve_dump_other (s : State) (who : Side) (f : CardFilter) (r : Option Ref) :
    (s.resolve who (.dump f) r).player who.other = s.player who.other := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve]
  split
  · cases who <;> rfl
  · rfl

/-- 诱发效果、魔法卡都一样：不取对象，「安全」（结算时预算不增加，`State.dump_core`） -/
theorem TrigEffect.dump_safe (f : CardFilter) :
    (TrigEffect.dump f).safe = true ∧ (TrigEffect.dump f).toEffect = .dump f ∧
      (Effect.dump f).safe = true ∧ (Effect.dump f).targeted = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 破坏了的话抽卡、按破坏的怪兽数给与伤害（鱼弹突击、粗人对刺、雷轰、冰晶） -/

/-- 怪兽离场不动卡组 -/
theorem State.removeMonsters_deck (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').deck = (s.player side').deck := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- 怪兽离场不动基本分 -/
theorem State.removeMonsters_lp (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool) :
    ((s.removeMonsters side pred b g).player side').lp = (s.player side').lp := by
  unfold State.removeMonsters State.release
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- 魔法与陷阱区的卡离场不动手卡 -/
theorem State.removeSpellTraps_hand (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').hand = (s.player side').hand := by
  unfold State.removeSpellTraps
  simp only [State.dropBound_hand]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- 魔法与陷阱区的卡离场不动卡组 -/
theorem State.removeSpellTraps_deck (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').deck = (s.player side').deck := by
  unfold State.removeSpellTraps State.dropBound
  simp only [State.removeMonsters_deck]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- **破坏了的话抽卡**（鱼弹突击、粗人对刺）：对象的怪兽结算时还在场上、还是条件里的表示形式的话，
破坏之后自己从卡组抽 `n` 张（手卡后面多了卡组最上面的 `n` 张） -/
theorem State.resolve_destroyCard_draw (s : State) (who side : Side) (f : FieldFilter) (b : Bool) (n : Nat)
    (m : Monster) (hm : m ∈ (s.player side).monsters) (hf : (if m.faceUp then f.faceUp else f.faceDown) = true) :
    ((s.resolve who (.destroyCard f b n) (some (.monster m.id))).player who).hand =
      (s.player who).hand ++ (s.player who).deck.take n := by
  simp only [State.resolve, killer_none, State.breaks_none, State.burnIf_none]
  split
  · simp only [State.player_modifyPlayer, ↓reduceIte, Player.draw, State.removeMonsters_hand,
      State.removeMonsters_deck]
  · rename_i hc
    have hn : n = 0 := by
      refine Classical.byContradiction fun hn => hc ?_
      have hm' : (m.id == m.id) = true ∧ (if m.faceUp = true then f.faceUp else f.faceDown) = true := ⟨by simp, hf⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hn, not_false_eq_true, true_and, Bool.or_eq_true,
        List.any_eq_true]
      cases side
      · exact Or.inl ⟨m, hm, hm'⟩
      · exact Or.inr ⟨m, hm, hm'⟩
    subst hn
    simp only [State.removeMonsters_hand, List.take_zero, List.append_nil]


/-- 魔法与陷阱区的卡也一样：对象结算时还在、还是条件里的表示形式的话，破坏之后抽 `n` 张 -/
theorem State.resolve_destroyCard_draw_spellTrap (s : State) (who side : Side) (f : FieldFilter) (b : Bool) (n : Nat)
    (c : SetCard) (hc : c ∈ (s.player side).spellTraps) (hf : (if c.faceUp then f.faceUp else f.faceDown) = true) :
    ((s.resolve who (.destroyCard f b n) (some (.spellTrap c.id))).player who).hand =
      (s.player who).hand ++ (s.player who).deck.take n := by
  simp only [State.resolve, State.burnIf_none]
  split
  · simp only [State.player_modifyPlayer, ↓reduceIte, Player.draw, State.removeSpellTraps_hand,
      State.removeSpellTraps_deck]
  · rename_i h
    have hn : n = 0 := by
      refine Classical.byContradiction fun hn => h ?_
      have hc' : (c.id == c.id) = true ∧ (if c.faceUp = true then f.faceUp else f.faceDown) = true := ⟨by simp, hf⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hn, not_false_eq_true, true_and, Bool.or_eq_true,
        List.any_eq_true]
      cases side
      · exact Or.inl ⟨c, hc, hc'⟩
      · exact Or.inr ⟨c, hc, hc'⟩
    subst hn
    simp only [State.removeSpellTraps_hand, List.take_zero, List.append_nil]

/-- **不在了的话不抽**：对象的怪兽结算时已经不在场上的话，什么都不破坏，也不抽卡 -/
theorem State.resolve_destroyCard_gone (s : State) (who : Side) (f : FieldFilter) (b : Bool) (n id : Nat)
    (h : ∀ side, ∀ m ∈ (s.player side).monsters, m.id ≠ id) :
    ((s.resolve who (.destroyCard f b n) (some (.monster id))).player who).hand = (s.player who).hand ∧
      ((s.resolve who (.destroyCard f b n) (some (.monster id))).player who).deck = (s.player who).deck := by
  simp only [State.resolve, killer_none, State.breaks_none, State.burnIf_none]
  split
  · rename_i hc
    exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨_, ⟨m, hm, hm', _⟩ | ⟨m, hm, hm', _⟩⟩ := hc
    · exact h _ m hm hm'
    · exact h _ m hm hm'
  · exact ⟨by rw [State.removeMonsters_hand, State.removeMonsters_hand],
      by rw [State.removeMonsters_deck, State.removeMonsters_deck]⟩

/-- **卡组不够的话不能发动**：卡组不足 `n` 张时不能发动「破坏了的话抽 `n` 张」的效果
（ygopro 的 `IsPlayerCanDraw(tp,1)`） -/
theorem State.refFor_destroyCard_deck (s : State) (who side : Side) (f : FieldFilter) (b : Bool) (n i : Nat)
    (hd : (s.player who).deck.length < n) :
    s.refFor who (.destroyCard f b n) (some (.monster side i)) = none ∧
      s.refFor who (.destroyCard f b n) (some (.spellTrap side i)) = none := by
  have : decide (n ≤ (s.player who).deck.length) = false := decide_eq_false (Nat.not_le.mpr hd)
  constructor <;> simp only [State.refFor] <;> split <;> simp [this]

/-- **按破坏的怪兽数给与伤害**（雷轰、冰晶）：对方基本分减少 `burn` × 破坏的怪兽数（`State.destroyCount`；破坏之后的局面里
受到的伤害会变成 0 的话不减少，`State.takes`），自己的基本分不变；`burn` 是 0 的话（黑洞这些）基本分都不变 -/
theorem State.resolve_destroyMonsters_lp (s : State) (who : Side) (mine opp : Bool) (f : MonsterFilter) (burn : Nat)
    (g : Bool) (r : Option Ref) :
    ((s.resolve who (.destroyMonsters mine opp f burn g) r).player who.other).lp =
        (s.player who.other).lp - (s.resolve who (.destroyMonsters mine opp f 0 g) r).takes who.other
          (burn * s.destroyCount who mine opp f g) ∧
      ((s.resolve who (.destroyMonsters mine opp f burn g) r).player who).lp = (s.player who).lp := by
  have hk : ∀ t : State, (t.player who).lp = (s.player who).lp → (t.player who.other).lp = (s.player who.other).lp →
      ((if burn == 0 then t else t.modifyPlayer who.other fun x =>
          x.damage (t.takes who.other (burn * s.destroyCount who mine opp f g))).player who.other).lp =
        (s.player who.other).lp - t.takes who.other (burn * s.destroyCount who mine opp f g) ∧
      ((if burn == 0 then t else t.modifyPlayer who.other fun x =>
          x.damage (t.takes who.other (burn * s.destroyCount who mine opp f g))).player who).lp =
        (s.player who).lp := by
    intro t h1 h2
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      subst hb
      simp [h1, h2, State.takes]
    · generalize t.takes who.other (burn * s.destroyCount who mine opp f g) = k
      cases who <;> simp [State.modifyPlayer, State.player, Side.other, Player.damage] at h1 h2 ⊢ <;> simp [h1, h2]
  simp only [State.resolve, beq_self_eq_true, ↓reduceIte]
  apply hk <;> cases mine <;> cases opp <;> simp [State.removeMonsters_lp]

/-- 只数送去墓地的（冰晶）不会比数全部破坏的（雷轰）多：衍生物、灵摆怪兽不算 -/
theorem State.destroyCount_grave_le (s : State) (who : Side) (mine opp : Bool) (f : MonsterFilter) :
    s.destroyCount who mine opp f true ≤ s.destroyCount who mine opp f false := by
  simp only [State.destroyCount, State.breaks_none, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
    Bool.and_true]
  have h := fun (side : Side) => List.countP_mono_left (l := (s.player side).monsters)
    (p := fun m => f.matches who side m && (!m.token && !m.toCard.isPendulum)) (q := fun m => f.matches who side m)
    (fun m _ hm => by simp only [Bool.and_eq_true] at hm; exact hm.1)
  have h1 := h who
  have h2 := h who.other
  cases mine <;> cases opp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- **闪光防护罩 -光明之力-**：对方场上（攻击宣言的一方）攻击表示的怪兽要有 `n` 只以上才能发动（`n` 是 0 的话和
1 一样，至少要有 1 只可以破坏） -/
theorem State.refFor_massRemoval_min (s : State) (who : Side) (ap b burn : Bool) (n : Nat) :
    (s.refFor who (.massRemoval ap b n burn) none).isSome =
      decide (max n 1 ≤ (s.player who.other).monsters.countP (fun m => (m.pos == .attack) == ap)) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **神圣防护罩 -反射镜力-** 要对方场上有攻击表示的怪兽才能发动（邪恶防护罩 -暗黑之力- 要守备表示的）：攻击的怪兽
作为粗人对刺的代价被解放了、别的怪兽是守备表示的话不能发动 -/
theorem State.refFor_massRemoval (s : State) (who : Side) (ap b burn : Bool) :
    (s.refFor who (.massRemoval ap b 1 burn) none).isSome =
      (s.player who.other).monsters.any (fun m => (m.pos == .attack) == ap) := by
  rw [State.refFor_massRemoval_min]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, List.any_eq_true, Nat.max_self]
  exact List.countP_pos_iff


/-! ## 以复数的卡为对象破坏（二重旋风、超兽的咆哮、神鸟攻击、双龙卷） -/

/-- **以复数的卡为对象破坏**：不选对象不能发动 -/
theorem State.refFor_destroyCards_none (s : State) (who : Side) (fs : List FieldFilter) (up : Bool) :
    s.refFor who (.destroyCards fs up) none = none := by
  simp [State.refFor]

/-- 合法的对象：每一张都在场上、满足对应的条件（`State.spotIds`），至少 1 张、不超过 `fs.length` 张
（不是「最多」的话正好 `fs.length` 张），各不相同；记住的是这些卡的编号 -/
theorem State.refFor_destroyCards_spec {s : State} {who : Side} {fs : List FieldFilter} {up : Bool}
    {xs : List Spot} {r : Option Ref} (h : s.refFor who (.destroyCards fs up) (some (.cards xs)) = some r) :
    ∃ ids, s.spotIds who fs xs = some ids ∧ r = some (.cards ids) ∧ 0 < xs.length ∧ xs.length ≤ fs.length ∧
      (up = true ∨ xs.length = fs.length) ∧ ids.Nodup ∧ ids.length = xs.length ∧ ascSame fs ids = true := by
  simp only [State.refFor] at h
  split at h
  · rename_i ids hids
    obtain ⟨hlen, hl, -⟩ := State.spotIds_spec hids
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hc
      exact ⟨ids, hids, h.symm, hc.1.1.1, hlen, hc.1.1.2, hc.1.2, hl, hc.2⟩
    · contradiction
  · contradiction

/-- 对象满足条件里的那种卡、那一方（「自己的魔法·陷阱卡」不能选怪兽，也不能选对方的卡），表示形式也满足 -/
theorem State.spotId_ok {s : State} {who : Side} {f : FieldFilter} {x : Spot} {i : Nat}
    (h : s.spotId who f x = some i) :
    (if x.monster then f.monsters else f.spellTraps) = true ∧
      ∀ r, f.side = some r → x.side = (if r == .mine then who else who.other) := by
  obtain ⟨side, mon, idx⟩ := x
  unfold State.spotId at h
  cases mon with
  | true =>
    simp only [↓reduceIte] at h ⊢
    cases hm : (s.player side).monsters[idx]? with
    | none => simp [hm] at h
    | some m =>
      simp only [hm] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, FieldFilter.ok] at hc
        refine ⟨hc.1, fun r hr => ?_⟩
        have := hc.2
        simp only [hr, beq_iff_eq] at this
        simpa using this.2
      · contradiction
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hc' : (s.player side).spellTraps[idx]? with
    | none => simp [hc'] at h
    | some c =>
      simp only [hc'] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, FieldFilter.ok] at hc
        refine ⟨hc.1.1, fun r hr => ?_⟩
        have := hc.1.2
        simp only [hr, beq_iff_eq] at this
        simpa using this.2
      · contradiction

/-- 两个对象的条件相同（神鸟攻击的「场上 2 张卡」）时只是顺序不同的选法只有一种合法 -/
theorem State.refFor_destroyCards_swap {s : State} {who : Side} {f : FieldFilter} {up : Bool} {x y : Spot}
    {r : Option Ref} (h : s.refFor who (.destroyCards [f, f] up) (some (.cards [x, y])) = some r) :
    s.refFor who (.destroyCards [f, f] up) (some (.cards [y, x])) = none := by
  obtain ⟨ids, hids, -, -, -, -, -, -, hasc⟩ := State.refFor_destroyCards_spec h
  simp only [State.spotIds] at hids
  cases hx : s.spotId who f x with
  | none => simp [hx] at hids
  | some i =>
    cases hy : s.spotId who f y with
    | none => simp [hx, hy] at hids
    | some j =>
      simp only [hx, hy, Option.some.injEq] at hids
      subst hids
      simp only [ascSame, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, Bool.and_true] at hasc
      simp only [State.refFor, State.spotIds, hx, hy, ascSame, bne_self_eq_false, Bool.false_or, Bool.and_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        omega
      · rfl

/-- 魔法与陷阱区的卡离场：怪兽只会变少（和活死人的呼声同生共死的怪兽被破坏） -/
theorem State.removeSpellTraps_monsters_sub (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool)
    {m : Monster} (hm : m ∈ ((s.removeSpellTraps side pred b g).player side').monsters) :
    m ∈ (s.player side').monsters := by
  unfold State.removeSpellTraps at hm
  have h0 : ((s.dropSpellTraps side pred b (!g)).player side').monsters = (s.player side').monsters := by
    cases b <;> cases g <;> cases side <;> cases side' <;>
      simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]
  rw [← h0]
  exact State.dropBound_monsters_sub _ _ _ hm

/-- **结算**：结算时还在场上、还是对象的条件里的表示形式的对象怪兽都离场了（被破坏） -/
theorem State.resolve_destroyCards_gone (s : State) (who side : Side) (fs : List FieldFilter) (up : Bool)
    (ids : List Nat) {m : Monster}
    (hm : m ∈ ((s.resolve who (.destroyCards fs up) (some (.cards ids))).player side).monsters) :
    ((fs.zip ids).any fun (f, j) =>
      j == m.id && f.monsters && (if m.faceUp then f.faceUp else f.faceDown)) = false := by
  simp only [State.resolve] at hm
  have h1 := State.removeSpellTraps_monsters_sub _ _ _ _ _ _ (State.removeSpellTraps_monsters_sub _ _ _ _ _ _ hm)
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters] at h1
  cases side <;> simp only [reduceCtorEq, ↓reduceIte, List.mem_filter] at h1 <;> simpa using h1.2

/-- **发动的盖放的卡不能以自己为对象**：对象（以复数的卡为对象的话，其中的一张）是编号为 `j` 的这张卡自己的话
不能发动（发动之后它就不在魔法与陷阱区了；ygopro 的 `SelectTarget` 排除 `e:GetHandler()`） -/
theorem State.activateCard_hitsSelf {s : State} {fromHand : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    {c : Card} {j : Nat} {e : Effect} {r : Option Ref} {t' : Option Target} (he : c.pick t = some (e, t'))
    (hr : (s.targetState fromHand i c d).refFor s.priority e t' = some r) (hj : Ref.hitsSelf r (some j) = true) :
    s.activateCard fromHand i t d c (some j) = none := by
  unfold State.activateCard
  simp only [he]
  split
  · simp [hr, hj]
  · rfl

/-- 以复数的卡为对象的话，编号 `j` 在对象里就是以自己为对象 -/
theorem Ref.hitsSelf_cards {ids : List Nat} {j : Nat} (h : j ∈ ids) :
    Ref.hitsSelf (some (.cards ids)) (some j) = true := by
  simp [Ref.hitsSelf, h]

/-- **大风暴、邪神之大灾害不算自己**：盖放的卡（编号 `j`）发动「破坏魔法与陷阱区的全部卡」的效果，范围里除了它自己
没有卡的话不能发动（ygopro：`Duel.IsExistingMatchingCard(...,1,c)`） -/
theorem State.activateCard_onlySelf {s : State} {fromHand : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    {c : Card} {j : Nat} {e : Effect} {t' : Option Target} (he : c.pick t = some (e, t'))
    (ho : s.onlySelf s.priority e (some j) = true) :
    s.activateCard fromHand i t d c (some j) = none := by
  unfold State.activateCard
  simp only [he]
  split
  · split <;> simp [ho]
  · rfl

/-- 双方的魔法与陷阱区的话：除了编号 `j` 的卡自己，双方的魔法与陷阱区都没有卡 -/
theorem State.onlySelf_both (s : State) (who : Side) (j : Nat) :
    s.onlySelf who (.destroySpellTraps true true) (some j) =
      ((s.player who).spellTraps.all (·.id == j) && (s.player who.other).spellTraps.isEmpty) := by
  simp only [State.onlySelf, Bool.true_and, Bool.not_not]
  congr 1
  rw [← Bool.not_not ((s.player who).spellTraps.all _), List.not_all_eq_any_not]
  rfl

/-! ## 把场上符合条件的卡全部破坏、盖放的卡全部回到手卡（扰乱三角飓风！！、最终战争、武装解除、局部性飓风……） -/

/-- `t` 的魔法与陷阱区的卡都是 `s` 里原来就在那里的（编号也一样；只可能不再连着怪兽） -/
def State.SetsFrom (s t : State) : Prop :=
  ∀ side, ∀ c ∈ (t.player side).spellTraps, ∃ c0 ∈ (s.player side).spellTraps,
    c0.card = c.card ∧ c0.faceUp = c.faceUp ∧ c0.id = c.id

theorem State.SetsFrom.refl (s : State) : s.SetsFrom s := fun _ c hc => ⟨c, hc, rfl, rfl, rfl⟩

theorem State.SetsFrom.trans {s t u : State} (h1 : s.SetsFrom t) (h2 : t.SetsFrom u) : s.SetsFrom u := by
  intro side c hc
  obtain ⟨c1, hc1, e1, f1, i1⟩ := h2 side c hc
  obtain ⟨c0, hc0, e0, f0, i0⟩ := h1 side c1 hc1
  exact ⟨c0, hc0, e0.trans e1, f0.trans f1, i0.trans i1⟩

theorem State.SetsFrom.of_eq {s t : State} (h : ∀ side, (t.player side).spellTraps = (s.player side).spellTraps) :
    s.SetsFrom t := fun side c hc => ⟨c, h side ▸ hc, rfl, rfl, rfl⟩

theorem State.dropSpellTraps_spellTraps (s : State) (side side' : Side) (pred : SetCard → Bool) (b d : Bool) :
    ((s.dropSpellTraps side pred b d).player side').spellTraps =
      if side' = side then (s.player side').spellTraps.filter (fun c => !pred c) else (s.player side').spellTraps := by
  cases b <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

theorem State.SetsFrom.dropSpellTraps (s : State) (side : Side) (pred : SetCard → Bool) (b d : Bool) :
    s.SetsFrom (s.dropSpellTraps side pred b d) := by
  intro side' c hc
  rw [State.dropSpellTraps_spellTraps] at hc
  split at hc
  · exact ⟨c, (List.mem_filter.1 hc).1, rfl, rfl, rfl⟩
  · exact ⟨c, hc, rfl, rfl, rfl⟩

theorem SetCard.release_same (ids : List Nat) (st off : Bool) (c : SetCard) :
    (c.release ids st off).card = c.card ∧ (c.release ids st off).faceUp = c.faceUp ∧
      (c.release ids st off).id = c.id := by
  unfold SetCard.release
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem State.SetsFrom.release (s : State) (ids : List Nat) (b : Bool) : s.SetsFrom (s.release ids b) := by
  intro side c hc
  have : c ∈ (s.player side).spellTraps.map fun c => c.release ids b (s.auraOff c) := by
    cases side <;> simpa [State.release, State.modifyPlayer, State.player] using hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 this
  exact ⟨c0, hc0, (SetCard.release_same ..).1.symm, (SetCard.release_same ..).2.1.symm,
    (SetCard.release_same ..).2.2.symm⟩

theorem State.SetsFrom.dropMonsters (s : State) (side : Side) (pred : Monster → Bool) (b g : Bool) :
    s.SetsFrom (s.dropMonsters side pred b g) := by
  refine .of_eq fun side' => ?_
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropMonsters, State.toGrave, State.addPending, State.modifyPlayer, State.player, Side.other]

theorem State.SetsFrom.removeMonsters (s : State) (side : Side) (pred : Monster → Bool) (b g : Bool) :
    s.SetsFrom (s.removeMonsters side pred b g) :=
  State.SetsFrom.trans (State.SetsFrom.trans (.release s _ (b || g)) (.dropMonsters _ side pred b g))
    (State.SetsFrom.trans (.dropSpellTraps _ _ _ _ _) (.dropSpellTraps _ _ _ _ _))

theorem State.SetsFrom.dropBound (s : State) (gone : List SetCard) : s.SetsFrom (s.dropBound gone) :=
  .trans (.trans (.trans (.removeMonsters _ _ _ _ _) (.removeMonsters _ _ _ _ _)) (.removeMonsters _ _ _ _ _))
    (.removeMonsters _ _ _ _ _)

theorem State.SetsFrom.removeSpellTraps (s : State) (side : Side) (pred : SetCard → Bool) (b g : Bool) :
    s.SetsFrom (s.removeSpellTraps side pred b g) :=
  .trans (.dropSpellTraps _ _ _ _ _) (.dropBound _ _)

/-- 魔法与陷阱区里满足 `pred`（只看是什么卡、是不是表侧表示）的卡全部离场之后，那里没有这样的卡了 -/
theorem State.removeSpellTraps_gone (s : State) (side : Side) (pred : SetCard → Bool) (b g : Bool)
    (hp : ∀ c c' : SetCard, c.card = c'.card → c.faceUp = c'.faceUp → pred c = pred c') :
    ∀ c ∈ ((s.removeSpellTraps side pred b g).player side).spellTraps, pred c = false := by
  intro c hc
  obtain ⟨c0, hc0, e, f, -⟩ := State.SetsFrom.dropBound _ _ side c hc
  simp only [State.dropSpellTraps_spellTraps, ↓reduceIte] at hc0
  rw [← hp c0 c e f]
  simpa using (List.mem_filter.1 hc0).2

/-- 只看编号的 `pred` 也一样：剩下的卡的编号都不满足它 -/
theorem State.removeSpellTraps_ids (s : State) (side : Side) (p : Nat → Bool) (b g : Bool) :
    ∀ c ∈ ((s.removeSpellTraps side (fun x => p x.id) b g).player side).spellTraps, p c.id = false := by
  intro c hc
  obtain ⟨c0, hc0, -, -, e⟩ := State.SetsFrom.dropBound _ _ side c hc
  simp only [State.dropSpellTraps_spellTraps, ↓reduceIte] at hc0
  rw [← e]
  simpa using (List.mem_filter.1 hc0).2

theorem Sweep.hits_congr (w : Sweep) (own : Bool) (c c' : SetCard) (h1 : c.card = c'.card)
    (h2 : c.faceUp = c'.faceUp) : w.hits own c = w.hits own c' := by
  simp only [Sweep.hits, h1, h2]

/-- **灵摆区的怪兽卡当作魔法卡**：「场上表侧表示的魔法卡全部破坏」（电子化女主角）的范围里有灵摆区的卡，
「场上表侧表示的永续魔法卡全部破坏」（魔力净化）的范围里没有 -/
theorem Sweep.hits_pendulum (own : Bool) (c : SetCard) (hm : c.card.isMonster = true) (hf : c.faceUp = true) :
    Sweep.hits { faceDown := false, f := { sort := .spell none } } own c = true ∧
      Sweep.hits { faceDown := false, f := { sort := .spell (some .continuous) } } own c = false := by
  cases own <;> simp [Sweep.hits, hm, hf]

/-- 「破坏，然后回复」之前的局面（`Effect.sweep`）：范围里的怪兽、魔法与陷阱区的卡都离场了 -/
theorem State.resolve_sweep_eq (s : State) (who : Side) (w : Sweep) (r : Option Ref) :
    ∀ side, ((s.resolve who (.sweep w) r).player side).monsters =
        (((((s.removeMonsters who (w.strikes r true) w.ban w.send).removeMonsters who.other
          (w.strikes r false) w.ban w.send).removeSpellTraps who (w.hits true) w.ban w.send).removeSpellTraps
            who.other (w.hits false) w.ban w.send).player side).monsters ∧
      ((s.resolve who (.sweep w) r).player side).spellTraps =
        (((((s.removeMonsters who (w.strikes r true) w.ban w.send).removeMonsters who.other
          (w.strikes r false) w.ban w.send).removeSpellTraps who (w.hits true) w.ban w.send).removeSpellTraps
            who.other (w.hits false) w.ban w.send).player side).spellTraps := by
  intro side
  simp only [State.resolve, killer_none, State.breaks_none]
  generalize ((((s.removeMonsters who (w.strikes r true) w.ban w.send).removeMonsters who.other
    (w.strikes r false) w.ban w.send).removeSpellTraps who (w.hits true) w.ban w.send).removeSpellTraps who.other
      (w.hits false) w.ban w.send) = t
  split
  · exact ⟨rfl, rfl⟩
  · cases who <;> cases side <;> exact ⟨rfl, rfl⟩

/-- **全部破坏（怪兽）**：结算之后场上没有要破坏的怪兽了（`w.strikes`；`side == who` 是自己的怪兽） -/
theorem State.resolve_sweep_monsters (s : State) (who side : Side) (w : Sweep) (r : Option Ref) :
    ∀ m ∈ ((s.resolve who (.sweep w) r).player side).monsters, w.strikes r (side == who) m = false := by
  intro m hm
  rw [(State.resolve_sweep_eq s who w r side).1] at hm
  have h1 := State.removeSpellTraps_monsters_sub _ _ _ _ _ _ (State.removeSpellTraps_monsters_sub _ _ _ _ _ _ hm)
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters] at h1
  cases who <;> cases side <;>
    simp only [Side.other, reduceCtorEq, ↓reduceIte, List.mem_filter, Bool.not_eq_true'] at h1 <;> exact h1.2

/-- **全部破坏（魔法陷阱卡）**：结算之后魔法与陷阱区没有范围里的卡了（`w.hits`；`side == who` 是自己的卡） -/
theorem State.resolve_sweep_spellTraps (s : State) (who side : Side) (w : Sweep) (r : Option Ref) :
    ∀ c ∈ ((s.resolve who (.sweep w) r).player side).spellTraps, w.hits (side == who) c = false := by
  intro c hc
  rw [(State.resolve_sweep_eq s who w r side).2] at hc
  by_cases h : side = who
  · subst h
    obtain ⟨c0, hc0, e, f, -⟩ := State.SetsFrom.removeSpellTraps _ _ _ _ _ side c hc
    rw [beq_self_eq_true, ← w.hits_congr true c0 c e f]
    exact State.removeSpellTraps_gone _ _ _ _ _ (w.hits_congr true) c0 hc0
  · have hs : side = who.other := by cases side <;> cases who <;> simp_all [Side.other]
    subst hs
    have hf : (who.other == who) = false := by cases who <;> rfl
    rw [hf]
    exact State.removeSpellTraps_gone _ _ _ _ _ (w.hits_congr false) c hc

/-- **最终战争、朱罗纪冲击**：「场上的卡全部破坏」结算之后双方场上都没有卡了 -/
theorem State.resolve_sweep_all (s : State) (who side : Side) (r : Option Ref) :
    ((s.resolve who (.sweep { monsters := true }) r).player side).monsters = [] ∧
      ((s.resolve who (.sweep { monsters := true }) r).player side).spellTraps = [] := by
  constructor
  · refine List.eq_nil_iff_forall_not_mem.2 fun m hm => ?_
    simpa [Sweep.strikes, Sweep.hitsMonster] using State.resolve_sweep_monsters s who side _ r m hm
  · refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
    have h := State.resolve_sweep_spellTraps s who side _ r c hc
    cases hk : c.card.kind <;> simp [Sweep.hits, CardFilter.matches, Card.isMonster, hk] at h

/-- **发动**：不取对象；范围里一张卡都没有的话不能发动 -/
theorem State.refFor_sweep (s : State) (who : Side) (w : Sweep) (t : Option Target) :
    (s.refFor who (.sweep w) t).isSome = (t.isNone && w.inRange s who fun _ => true) := by
  cases t with
  | none => simp only [State.refFor]; cases w.inRange s who fun _ => true <;> rfl
  | some x => cases x <;> rfl

/-- 盖放的卡（编号 `j`）发动的话，范围里除了它自己没有卡就不能发动（`State.activateCard_onlySelf`） -/
theorem State.onlySelf_sweep (s : State) (who : Side) (w : Sweep) (j : Nat) :
    s.onlySelf who (.sweep w) (some j) = !w.inRange s who (·.id != j) := rfl

/-- **盖放的卡全部回到手卡**（局部性飓风）：盖放的卡都离开魔法与陷阱区，表侧表示的留下；怪兽、墓地都不变 -/
theorem State.bounceSets_field (s : State) (side : Side) :
    ((s.bounceSets side).player side).spellTraps = (s.player side).spellTraps.filter SetCard.faceUp ∧
      ((s.bounceSets side).player side).monsters = (s.player side).monsters ∧
      ((s.bounceSets side).player side).grave = (s.player side).grave ∧
      (s.bounceSets side).player side.other = s.player side.other := by
  cases side <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 那些卡加入手卡（盖放的卡都不是额外卡组的怪兽卡） -/
theorem State.bounceSets_hand (s : State) (side : Side)
    (h : ∀ c ∈ (s.player side).spellTraps, c.card.isExtra = false) :
    ((s.bounceSets side).player side).hand =
      (s.player side).hand ++ ((s.player side).spellTraps.filter fun c => !c.faceUp).map fun c => c.card.reset := by
  have hf : (((s.player side).spellTraps.filter fun c => !c.faceUp).map SetCard.card).filter (!·.isExtra) =
      ((s.player side).spellTraps.filter fun c => !c.faceUp).map SetCard.card := by
    refine List.filter_eq_self.2 fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    simp [h c (List.mem_filter.1 hc).1]
  cases side <;> simp only [State.bounceSets, State.modifyPlayer, State.player, Player.takeBack] at hf ⊢ <;>
    rw [hf, List.map_map] <;> rfl

theorem State.dropBound_lp (s : State) (gone : List SetCard) (side : Side) :
    ((s.dropBound gone).player side).lp = (s.player side).lp := by
  simp only [State.dropBound, State.removeMonsters_lp]

theorem State.removeSpellTraps_lp (s : State) (side side' : Side) (pred : SetCard → Bool) (b g : Bool) :
    ((s.removeSpellTraps side pred b g).player side').lp = (s.player side').lp := by
  simp only [State.removeSpellTraps, State.dropBound_lp]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- **狮鹫的羽毛扫**：「全部破坏，回复破坏的数量 × `gain`」：发动的一方回复 `gain` × 范围里魔法与陷阱区的卡的张数
（`Sweep.count`，结算之前数），对方的基本分不变 -/
theorem State.resolve_sweep_lp (s : State) (who side : Side) (w : Sweep) (r : Option Ref) :
    ((s.resolve who (.sweep w) r).player side).lp =
      (s.player side).lp + if side = who then w.gain * w.count s who else 0 := by
  have h : ((((((s.removeMonsters who (w.strikes r true) w.ban w.send).removeMonsters who.other
      (w.strikes r false) w.ban w.send).removeSpellTraps who (w.hits true) w.ban w.send).removeSpellTraps who.other
        (w.hits false) w.ban w.send).player side).lp) = (s.player side).lp := by
    simp only [State.removeSpellTraps_lp, State.removeMonsters_lp]
  simp only [State.resolve, killer_none, State.breaks_none]
  generalize ((((s.removeMonsters who (w.strikes r true) w.ban w.send).removeMonsters who.other
    (w.strikes r false) w.ban w.send).removeSpellTraps who (w.hits true) w.ban w.send).removeSpellTraps who.other
      (w.hits false) w.ban w.send) = t at h ⊢
  split
  · rename_i h0
    simp only [h, h0, ite_self, Nat.add_zero]
  · rw [State.player_modifyPlayer]
    split
    · exact congrArg (· + _) h
    · exact h

/-! ## 基本分（死亡流星、古之叶、身份转换、英豪礼物、生命转换、伤停补时、对活路的希望） -/

/-- **发动条件**：「基本分……的场合才能发动」的卡（`Card.ifLP`），发动的一方和对方现在的基本分不满足条件的话
不能发动（支付代价之前的基本分：古之叶 9000 以上才能支付 2000 抽 2 张） -/
theorem State.cond_no_activate_lp {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} {k : LPCond} (hc : c.ifLP = some k)
    (hk : k.holds (s.player s.priority).lp (s.player s.priority.other).lp = false) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by simp [State.condOk, hc, hk]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-- 「双方的基本分相差 8000 以上」（生命转换）：哪一方多都可以（ygopro：`Duel.GetLP(tp)-Duel.GetLP(1-tp)>=8000 or
Duel.GetLP(1-tp)-Duel.GetLP(tp)>=8000`） -/
theorem LPCond.holds_gap (n a b : Nat) : (LPCond.gap n).holds a b = true ↔ b + n ≤ a ∨ a + n ≤ b := by
  simp only [LPCond.holds, lpGap]
  split <;> simp only [decide_eq_true_eq] <;> exact ⟨fun h => by omega, fun h => by omega⟩

/-- 「对方的基本分比 3000 多」（死亡流星：`.oppAtLeast 3001`）、「对方的基本分比自己多 1000 以上」（对活路的希望）
的意思 -/
theorem LPCond.holds_opp (n a b : Nat) :
    ((LPCond.oppAtLeast (n + 1)).holds a b = true ↔ n < b) ∧ ((LPCond.behind n).holds a b = true ↔ a + n ≤ b) := by
  refine ⟨?_, ?_⟩ <;> simp only [LPCond.holds, decide_eq_true_eq] <;> exact ⟨fun h => by omega, fun h => by omega⟩

/-- **看双方基本分的效果的发动条件**（`LPFx.ok`）：身份转换要自己的基本分比对方多，英豪礼物、对活路的希望的卡组要有
抽的张数，伤停补时要对方 4000 以上、自己还不是比对方少 1000 -/
theorem State.refFor_lp (s : State) (who : Side) (k : LPFx) :
    (s.refFor who (.lp k) none).isSome = k.ok (s.player who).lp (s.player who.other).lp (s.player who).deck.length := by
  simp only [State.refFor]
  split <;> simp_all

/-- **看双方基本分的效果的结算**：发动的一方的基本分变成 `k.mine a b`、对方的变成 `k.opp a b`（`a`、`b` 是结算时的），
然后发动的一方从卡组抽 `k.draws a b` 张；别的都不变（不是伤害也不是回复：ygopro 的 `Duel.SetLP`） -/
theorem State.resolve_lp (s : State) (who : Side) (k : LPFx) (r : Option Ref) :
    (s.resolve who (.lp k) r).player who =
        { (s.player who).draw (k.draws (s.player who).lp (s.player who.other).lp) with
          lp := k.mine (s.player who).lp (s.player who.other).lp } ∧
      (s.resolve who (.lp k) r).player who.other =
        { s.player who.other with lp := k.opp (s.player who).lp (s.player who.other).lp } := by
  cases who <;> simp [State.resolve, State.modifyPlayer, State.player, Side.other, Player.draw]

/-- **身份转换**：自己的基本分比对方多的话交换，不然什么都不做（结算时再看一次：ygopro 的 `if lp1>lp2`） -/
theorem LPFx.swap_spec (a b : Nat) :
    (b < a → LPFx.swap.mine a b = b ∧ LPFx.swap.opp a b = a) ∧
      (a ≤ b → LPFx.swap.mine a b = a ∧ LPFx.swap.opp a b = b) ∧ LPFx.swap.draws a b = 0 := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩
  · simp [LPFx.mine, LPFx.opp, h]
  · simp [LPFx.mine, LPFx.opp, Nat.not_lt.2 h]

/-- **连锁两张身份转换**（同一方的）：后结算的那张看到的是已经交换过的基本分，什么都不做，所以只交换一次 -/
theorem LPFx.swap_twice (a b : Nat) :
    LPFx.swap.mine (LPFx.swap.mine a b) (LPFx.swap.opp a b) = LPFx.swap.mine a b ∧
      LPFx.swap.opp (LPFx.swap.mine a b) (LPFx.swap.opp a b) = LPFx.swap.opp a b := by
  simp only [LPFx.mine, LPFx.opp]
  by_cases h : b < a
  · simp [h, Nat.lt_asymm h]
  · simp [h]

/-- **生命转换**：双方的基本分都变成 `n`，不抽卡 -/
theorem LPFx.both_spec (n a b : Nat) :
    (LPFx.both n).mine a b = n ∧ (LPFx.both n).opp a b = n ∧ (LPFx.both n).draws a b = 0 := ⟨rfl, rfl, rfl⟩

/-- **英豪礼物**：对方的基本分已经是 `n`（8000）的话什么都不做（也不抽卡：ygopro 的
`if Duel.GetLP(1-tp)==8000 then return end`），不然变成 `n`，然后自己抽 `d` 张 -/
theorem LPFx.reset_spec (n d a b : Nat) :
    (LPFx.reset n d).mine a b = a ∧ (LPFx.reset n d).opp a b = n ∧
      (LPFx.reset n d).draws a b = if b = n then 0 else d := ⟨rfl, rfl, rfl⟩

/-- **伤停补时**：对方的基本分在 `min` 以上的话，自己的基本分变成比对方少 `n`；已经是的话不能发动，
结算两次和一次一样 -/
theorem LPFx.trail_spec (n m a b deck : Nat) (h : m ≤ b) :
    (LPFx.trail n m).mine a b = b - n ∧ (LPFx.trail n m).opp a b = b ∧
      (LPFx.trail n m).ok (b - n) b deck = false ∧
      (LPFx.trail n m).mine ((LPFx.trail n m).mine a b) b = (LPFx.trail n m).mine a b := by
  simp [LPFx.mine, LPFx.opp, LPFx.ok, h]

/-- **对活路的希望**：结算时双方的基本分每相差 `per` 抽 1 张（`math.floor(s/2000)`），基本分不变；
发动时支付了代价之后再看卡组够不够（`Effect.costFirst`：ygopro 的 `local lp=Duel.GetLP(tp)-cost`） -/
theorem LPFx.drawGap_spec (per a b : Nat) :
    (LPFx.drawGap per).mine a b = a ∧ (LPFx.drawGap per).opp a b = b ∧
      (LPFx.drawGap per).draws a b = lpGap a b / per ∧ (Effect.lp (.drawGap per)).costFirst = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 看双方基本分的效果不会让局面「变大」（`Effect.safe`）：只改变基本分、从卡组抽卡 -/
theorem Effect.lp_safe (k : LPFx) : (Effect.lp k).safe = true := rfl

/-! ## 召唤成功时发动的陷阱（落穴、奈落的落穴、激流葬、伏兵） -/

/-- **召唤成功时的时点**（`Trigger.summon`）：召唤成功的响应窗口里（`special` 为假时只限通常召唤、反转召唤），
只有对方（`anyone` 为真时哪一方都可以）能发动；`minAtk` 不是 0 的话，召唤的怪兽里要有还表侧表示在场上、
攻击力 `minAtk` 以上的（落穴、奈落的落穴的 `target` 在 `chk==0` 时的检查） -/
theorem State.triggerOk_summon (s : State) (who : Side) (k : Nat) (sp any : Bool) :
    s.triggerOk who (.summon k sp any) = true ↔
      (any = true ∨ who = .opp) ∧ ∃ ms, s.summonedNow sp = some ms ∧ (k = 0 ∨ s.summonedAtk ms k = true) := by
  simp only [State.triggerOk]
  cases h : s.summonedNow sp <;> simp

/-- 通常召唤、反转召唤成功的窗口里，召唤的怪兽是那个编号的 1 只（还在场上的话） -/
theorem State.summonedNow_summoned {s : State} {id : Nat} {flip : Bool} (h : s.window = some (.summoned id flip))
    (sp : Bool) : s.summonedNow sp = some (s.me.monsters.filter (·.id == id)) := by
  simp [State.summonedNow, h]

/-- 规则上的特殊召唤（同调、超量、连接、灵摆召唤，召唤规则的特殊召唤）成功的窗口里：`special` 为假的时点
（落穴、伏兵）看不到召唤的怪兽，为真的（奈落的落穴、激流葬）看到的是这次召唤的全部怪兽（编号从窗口记的第一只起） -/
theorem State.summonedNow_special {s : State} {id : Nat} (h : s.window = some (.special id)) :
    s.summonedNow false = none ∧ s.summonedNow true = some (s.me.monsters.filter (id ≤ ·.id)) := by
  simp [State.summonedNow, h]

/-- 落穴、伏兵不能响应规则上的特殊召唤 -/
theorem State.triggerOk_summon_special {s : State} {id : Nat} (h : s.window = some (.special id)) (who : Side)
    (k : Nat) (any : Bool) : s.triggerOk who (.summon k false any) = false := by
  simp [State.triggerOk, State.summonedNow, h]

/-- **激流葬**：任何召唤成功的窗口里，哪一方都能发动（召唤的怪兽已经不在场上也可以；场上要有怪兽是另一个条件，
见 `State.refFor` 的 `.destroyMonsters`） -/
theorem State.triggerOk_summon_any (s : State) (who : Side) (h : (s.summonedNow true).isSome = true) :
    s.triggerOk who (.summon 0 true true) = true := by
  rw [State.triggerOk_summon]
  obtain ⟨ms, hm⟩ := Option.isSome_iff_exists.1 h
  exact ⟨.inl rfl, ms, hm, .inl rfl⟩

/-- **奈落的落穴、落穴的对象**：召唤的怪兽全部（ygopro 的 `Duel.SetTargetCard(eg)`），其中要有表侧表示、
攻击力 `k` 以上的才能发动 -/
theorem State.refFor_destroySummoned (s : State) (who : Side) (k : Nat) (b : Bool) :
    s.refFor who (.destroySummoned k b) none =
      match s.summonedNow true with
      | some ms => if s.summonedAtk ms k then some (some (.cards (ms.map (·.id)))) else none
      | none => none := by
  cases h : s.summonedNow true <;> simp [State.refFor, h]

/-- **奈落的落穴、落穴的结算**：作为对象的怪兽里，结算时还表侧表示而且攻击力 `k` 以上的破坏（`b`：然后除外），
别的都留在场上。连锁途中控制权变成了发动的一方的也一样被破坏（ygopro 的脚本不看控制者） -/
theorem State.resolve_destroySummoned (s : State) (who side : Side) (k : Nat) (b : Bool) (ids : List Nat) :
    ((s.resolve who (.destroySummoned k b) (some (.cards ids))).player side).monsters =
      (s.player side).monsters.filter (fun m => !(ids.contains m.id && m.faceUp && decide (k ≤ s.atkOf side m))) := by
  simp only [State.resolve, State.breaks_none]
  split
  · cases who <;> cases side <;> simp only [State.removeMonsters_monsters, Side.other, reduceCtorEq, ↓reduceIte] <;>
      rfl
  · rename_i h
    rw [State.removeMonsters_monsters]
    split
    · rename_i hs; rw [hs]
    · rename_i hs
      have : side = who := by cases who <;> cases side <;> simp_all [Side.other]
      subst this
      refine (List.filter_eq_self.2 fun m hm => ?_).symm
      rw [Bool.not_eq_true, List.any_eq_false] at h
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      exact h m hm

/-- 发动的一方场上没有作为对象的怪兽的话（召唤的是对方的怪兽，控制权没有变），发动的一方的怪兽不变 -/
theorem State.resolve_destroySummoned_mine (s : State) (who : Side) (k : Nat) (b : Bool) (ids : List Nat)
    (h : ∀ m ∈ (s.player who).monsters, m.id ∉ ids) :
    ((s.resolve who (.destroySummoned k b) (some (.cards ids))).player who).monsters = (s.player who).monsters := by
  rw [State.resolve_destroySummoned, List.filter_eq_self]
  intro m hm
  simp [h m hm]

/-- 结算时再看一次（ygopro 落穴的结算是 `tc:IsFaceup() and tc:IsRelateToEffect(e) and tc:GetAttack()>=1000`）：
连锁月之书变成里侧表示了的、攻击力不到 `k` 了的怪兽不会被破坏 -/
theorem State.destroySummoned_keeps {s : State} {who : Side} {k : Nat} {b : Bool} {ids : List Nat} {m : Monster}
    (hm : m ∈ (s.player who.other).monsters) (h : m.faceUp = false ∨ s.atkOf who.other m < k) :
    m ∈ ((s.resolve who (.destroySummoned k b) (some (.cards ids))).player who.other).monsters := by
  rw [State.resolve_destroySummoned, List.mem_filter]
  refine ⟨hm, ?_⟩
  rcases h with h | h
  · simp [h]
  · simp [Nat.not_le.2 h]

/-- 破坏召唤的怪兽的效果不会让局面「变大」，也不用在发动时选对象（对象就是召唤的怪兽） -/
theorem Effect.destroySummoned_safe (k : Nat) (b : Bool) :
    (Effect.destroySummoned k b).safe = true ∧ (Effect.destroySummoned k b).targeted = false := ⟨rfl, rfl⟩

/-! ## 「从以下效果选择 1 个发动」（隐居者的猛毒药、闪电风暴、治安战警队对决） -/

/-- **选哪个效果**：对象不是 `Target.alt`、`Target.altAt` 的话发动的是卡的第 1 个效果（`CardKind.effect?`），
对象原样；`.alt k` 是第 `k + 2` 个效果（`Card.altEffect`），不取对象；`.altAt k t` 也是它，对象是 `t` -/
theorem Card.pick_spec (c : Card) (k : Nat) (t : Target) :
    c.pick none = c.kind.effect?.map (·, none) ∧
    c.pick (some (.alt k)) = (c.altEffect k).map (·, none) ∧
    c.pick (some (.altAt k t)) = (c.altEffect k).map (·, some t) := ⟨rfl, rfl, rfl⟩

/-- 怪兽卡没有可以选的别的效果（手坑只有一个效果） -/
theorem Card.altEffect_monster {c : Card} {spec : MonsterSpec} (h : c.kind = .monster spec) (k : Nat) :
    c.altEffect k = none := by
  simp [Card.altEffect, h]

/-- **发动**：发动的是选的效果（`Card.pick`）：按那个效果和它的对象判断能不能发动（`State.canActivate`、
`State.refFor`），加入连锁的也是那个效果（`State.pushLink`） -/
theorem State.activateCard_pick {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    {c : Card} {srcId : Option Nat} (h : s.activateCard fromHand i t d c srcId = some x) :
    ∃ e t' r, c.pick t = some (e, t') ∧ s.canActivate fromHand i c t' d = true ∧
      (s.targetState fromHand i c d).refFor s.priority e t' = some r ∧
      x = s.pushLink fromHand i c e r srcId d := by
  unfold State.activateCard at h
  split at h
  · contradiction
  · rename_i e t' hp
    split at h
    · rename_i hc
      split at h
      · contradiction
      · rename_i r hr
        split at h
        · contradiction
        · exact ⟨e, t', r, hp, hc, hr, (Option.some.inj h).symm⟩
    · contradiction

/-- 以 `.alt k` 发动的话，加入连锁的是第 `k + 2` 个效果 -/
theorem State.activateCard_alt {s x : State} {fromHand : Bool} {i : Nat} {k : Nat} {d : List Nat} {c : Card}
    {srcId : Option Nat} (h : s.activateCard fromHand i (some (.alt k)) d c srcId = some x) :
    ∃ e r, c.altEffect k = some e ∧ x = s.pushLink fromHand i c e r srcId d := by
  obtain ⟨e, t', r, hp, -, -, rfl⟩ := State.activateCard_pick h
  simp only [Card.pick, Option.map_eq_some_iff, Prod.mk.injEq] at hp
  obtain ⟨e', he, rfl, rfl⟩ := hp
  exact ⟨e', r, he, rfl⟩

/-- 没有第 `k + 2` 个效果（`Card.altEffect` 是 `none`：卡只有 `k + 1` 个以下的效果，或者是怪兽卡）的话
不能以 `.alt k`、`.altAt k t` 发动 -/
theorem State.activateCard_no_alt {s : State} {fromHand : Bool} {i : Nat} {k : Nat} {d : List Nat} {c : Card}
    {srcId : Option Nat} (h : c.altEffect k = none) (t : Target) :
    s.activateCard fromHand i (some (.alt k)) d c srcId = none ∧
      s.activateCard fromHand i (some (.altAt k t)) d c srcId = none := by
  simp [State.activateCard, Card.pick, h]

/-- **闪电风暴的发动条件**：「自己场上没有表侧表示的卡存在的场合才能发动」（`Card.ifNoFaceUp`）的卡，
自己的怪兽区或者魔法与陷阱区（场地区、灵摆区也算）有表侧表示的卡的话不能发动（选哪个效果都一样） -/
theorem State.cond_no_activate_faceUp {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (hc : c.ifNoFaceUp = true)
    (hf : (s.player s.priority).monsters.any (·.faceUp) = true ∨
      (s.player s.priority).spellTraps.any (·.faceUp) = true) :
    s.canActivate fromHand i c t d = false := by
  have : s.condOk s.priority c = false := by
    simp only [List.any_eq_true] at hf
    rcases hf with ⟨m, hm, hu⟩ | ⟨x, hx, hu⟩
    · have : (s.player s.priority).monsters.all (!·.faceUp) = false :=
        List.all_eq_false.2 ⟨m, hm, by simp [hu]⟩
      simp [State.condOk, hc, this]
    · have : (s.player s.priority).spellTraps.all (!·.faceUp) = false :=
        List.all_eq_false.2 ⟨x, hx, by simp [hu]⟩
      simp [State.condOk, hc, this]
  simp only [State.canActivate, this, Bool.and_false, Bool.false_and]

/-! ## 把这张卡变成里侧守备表示（死亡骆驼、圣甲虫群、蝗虫的军势、隐形鸟、美杜莎蠕虫、石像迎击炮） -/

/-- **「反转召唤成功时」**（`TrigWhen.flipSummoned`）：只在反转召唤成功时诱发；被攻击翻开、被效果变成表侧表示
（`TrigEvent.flip`）不诱发，通常召唤、特殊召唤成功时也不诱发（ygopro：`EVENT_FLIP_SUMMON_SUCCESS`） -/
theorem TrigWhen.flipSummoned_firesOn (ev : TrigEvent) :
    TrigWhen.flipSummoned.firesOn ev = true ↔ ev = .flipSummon := by
  cases ev <;> simp [TrigWhen.firesOn]

/-- 「反转召唤成功时」的效果在反转召唤成功时诱发，由控制者在场上发动（记住这只怪兽）；被翻开、通常召唤、
特殊召唤的时候不诱发 -/
theorem Monster.fires_flipSummoned (m : Monster) (side : Side) (t : TrigAbility) (ht : m.spec.trigger = some t)
    (hw : t.when = .flipSummoned) (how : SpHow) (ts : List Card) :
    m.fires side .flipSummon =
      [{ who := side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := some m.id, onSummon := false, cond := t.cond }] ∧
      m.fires side .flip = [] ∧ m.fires side (.normalSummon ts) = [] ∧ m.fires side (.specialSummon how) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Monster.fires, ht, hw, TrigWhen.firesOn, TrigEvent.isToGrave]

/-- **反转时会诱发效果的怪兽不能发动「把这张卡变成里侧守备表示」**（`MonsterSpec.canTurnSet`）：反转效果、
「通常召唤·反转召唤成功时」的效果的怪兽（这一阶段不收录这样的卡：雀姐妹、齿轮齿轮铠甲人） -/
theorem State.ignite_turnSet_onFlip {s : State} {i : Nat} {ts : List Nat} {tg : Option Target} {m : Monster}
    {g : IgnAbility} {t : TrigAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (he : g.effect = .trig .turnSet) (ht : m.spec.trigger = some t) (hw : t.when.onFlip = true) :
    s.ignite i ts tg = none := by
  have hc : m.spec.canTurnSet = false := by simp [MonsterSpec.canTurnSet, ht, hw]
  simp [State.ignite, hm, hg, he, hc, State.selfOk]

/-- **「把这张卡变成里侧守备表示」记着的是发动的怪兽自己**（不是对象，`IgnEffect.selfRef`）：
加入连锁的这一环的效果是 `Effect.turnSet`，结算时它还表侧表示在场上的话变成里侧守备表示（`Monster.turnSet`） -/
theorem State.ignite_turnSet_ref {s x : State} {i : Nat} {ts : List Nat} {tg : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (he : g.effect = .trig .turnSet) (h : s.ignite i ts tg = some x) :
    ∃ l rest, x.chain = l :: rest ∧ l.effect = .turnSet ∧ l.ref = some (.monster m.id) ∧ l.mon = some m.id := by
  unfold State.ignite at h
  rw [hm] at h
  simp only [hg] at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, _, rfl, by simp [he, IgnEffect.eval, TrigEffect.toEffect], by simp [IgnEffect.selfRef, he], rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-- **结算之后的这只怪兽**（`Monster.turnSet`）：表侧表示、能用这个效果的话变成里侧守备表示，攻击力、守备力的变化
消失；「1 回合 1 次」用过了的还是用过了（ygopro 的脚本的重置条件里没有 `RESET_TURN_SET`；别的「1 回合 1 次」变成
里侧表示时重置），召唤过、改变过表示形式、攻击过这些也不变 -/
theorem Monster.turnSet_spec (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.pos = .faceDown ∧ m.turnSet.atkBonus = 0 ∧ m.turnSet.atkLoss = 0 ∧ m.turnSet.onceUsed = m.onceUsed ∧
      m.turnSet.id = m.id ∧ m.turnSet.orig = m.orig ∧ m.turnSet.summoned = m.summoned ∧
      m.turnSet.posChanged = m.posChanged ∧ m.turnSet.attacks = m.attacks := by
  simp [Monster.turnSet, hf, hc]
  rfl

/-- 结算时已经是里侧表示了（被月之书变成里侧表示）的话不变 -/
theorem Monster.turnSet_faceDown (m : Monster) (hf : m.faceUp = false) : m.turnSet = m := by
  simp [Monster.turnSet, hf]

/-- **变成里侧表示之后还能反转召唤**：这回合没有召唤、没有改变过表示形式、没有攻击的怪兽用这个效果变成里侧守备表示
之后，主要阶段还能反转召唤（ygopro：效果改变表示形式不设 `STATUS_CANNOT_CHANGE_FORM`）；反转召唤之后
「1 回合 1 次」还是用过了（`Monster.turnSet_spec`），这回合不能再发动 -/
theorem State.changePosition_turnSet {s : State} {i : Nat} {m : Monster} (hm : s.me.monsters[i]? = some m.turnSet)
    (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) (hmain : s.isMain = true) (hs : m.summoned = false)
    (hp : m.posChanged = false) (ha : m.attacks = 0) (hl : s.positionLocked m.turnSet = false)
    (hk : m.spec.isLink = false) (hn : s.me.noSummon = false) : (s.changePosition i).isSome = true := by
  obtain ⟨hpos, -, -, -, -, -, hs', hp', ha'⟩ := Monster.turnSet_spec m hf hc
  have hsp : m.turnSet.spec.isLink = false := by simp [Monster.turnSet, hf, hc, hk]
  simp [State.changePosition, hm, hmain, hs', hp', ha', hs, hp, ha, hl, hsp, hpos, hn]

/-! ## 可以作为 2 只的数量解放（帝王海马、双价体、圣构体、蔷薇之魔女） -/

/-- 一只怪兽算作 1 只或 2 只解放 -/
theorem Monster.tributeWeight_bounds (m : Monster) (c : Card) : 1 ≤ m.tributeWeight c ∧ m.tributeWeight c ≤ 2 := by
  unfold Monster.tributeWeight
  split
  · split <;> omega
  · omega

/-- **算作 2 只的条件**：这只怪兽「可以作为 2 只的数量解放」（`MonsterSpec.doubleTribute`），要召唤（盖放）的卡满足
它的条件 -/
theorem Monster.tributeWeight_eq_two {m : Monster} {c : Card} :
    m.tributeWeight c = 2 ↔ ∃ f, m.spec.doubleTribute = some f ∧ f.matches c = true := by
  cases hd : m.spec.doubleTribute with
  | none => simp [Monster.tributeWeight, hd]
  | some f => cases hf : f.matches c <;> simp [Monster.tributeWeight, hd, hf]

/-- **效果无效的怪兽只算 1 只**（ygopro：`STATUS_DISABLED` 的怪兽的 `EFFECT_DOUBLE_TRIBUTE` 不适用，
`effect::is_available`） -/
theorem Monster.tributeWeight_negate (m : Monster) (c : Card) : m.negate.tributeWeight c = 1 := by
  simp [Monster.tributeWeight, Monster.negate, MonsterSpec.strip]

/-- 算作的数量合计在只数和只数的 2 倍之间 -/
theorem tributeTotal_bounds (c : Card) (ms : List Monster) :
    ms.length ≤ tributeTotal c ms ∧ tributeTotal c ms ≤ 2 * ms.length := by
  induction ms with
  | nil => simp [tributeTotal]
  | cons m ms ih =>
    have := m.tributeWeight_bounds c
    simp only [tributeTotal, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- 没有算作 2 只的怪兽的话，合计就是只数 -/
theorem tributeTotal_ones {c : Card} {ms : List Monster} (h : ∀ m ∈ ms, m.tributeWeight c = 1) :
    tributeTotal c ms = ms.length := by
  induction ms with
  | nil => simp [tributeTotal]
  | cons m ms ih =>
    have h1 := h m (by simp)
    have h2 := ih (fun m' hm' => h m' (by simp [hm']))
    simp only [tributeTotal, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

/-- **没有算作 2 只的怪兽的话，解放的数量正好**：通常召唤或盖放一只 `L` 星怪兽，解放的怪兽都算作 1 只
（比如都没有「可以作为 2 只的数量解放」）、不是不用解放的召唤（`State.freeSummonOk` 不成立）、也不是解放 1 只就行的
上级召唤（`State.oneTributeOk` 不成立）的话，正好解放 `tributesFor L` 只 -/
theorem State.summon_tributes_exact {s s' : State} {i : Nat} {ts : List Nat} {c : Card} {spec : MonsterSpec}
    (h : s.stepCore (.summon i ts) = some s' ∨ s.stepCore (.set i ts) = some s')
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec)
    (hw : ∀ m ∈ pickIdxs ts s.me.monsters, m.tributeWeight c = 1) (hfree : s.freeSummonOk spec = false)
    (hone : s.oneTributeOk spec .attack ts = false) :
    (pickIdxs ts s.me.monsters).length = tributesFor spec.level := by
  obtain ⟨h1, h2 | h2 | h2, -⟩ := State.summon_tributes h hc hk
  · rw [tributeTotal_ones hw] at h2
    omega
  · rw [h2.2] at hfree
    contradiction
  · rw [h2] at hone
    contradiction

/-- **少解放的话，里面有算作 2 只的怪兽**：解放了怪兽（不是不用解放的召唤，也不是 `State.oneTributeOk`），只数比 `tributesFor L` 少
（一只就上级召唤了 7 星以上的怪兽）的话，解放的怪兽里有「可以作为 2 只的数量解放」、要召唤的卡满足它的条件的怪兽 -/
theorem State.summon_fewer_double {s s' : State} {i : Nat} {ts : List Nat} {c : Card} {spec : MonsterSpec}
    (h : s.stepCore (.summon i ts) = some s' ∨ s.stepCore (.set i ts) = some s')
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hne : ts ≠ [])
    (hlt : (pickIdxs ts s.me.monsters).length < tributesFor spec.level)
    (hone : s.oneTributeOk spec .attack ts = false) :
    ∃ m ∈ pickIdxs ts s.me.monsters, ∃ f, m.spec.doubleTribute = some f ∧ f.matches c = true := by
  by_cases hx : ∃ m ∈ pickIdxs ts s.me.monsters, m.tributeWeight c = 2
  · obtain ⟨m, hm, h2⟩ := hx
    exact ⟨m, hm, Monster.tributeWeight_eq_two.1 h2⟩
  · have hw : ∀ m ∈ pickIdxs ts s.me.monsters, m.tributeWeight c = 1 := by
      intro m hm
      have := m.tributeWeight_bounds c
      have : m.tributeWeight c ≠ 2 := fun h2 => hx ⟨m, hm, h2⟩
      omega
    obtain ⟨-, h2 | h2 | h2, -⟩ := State.summon_tributes h hc hk
    · rw [tributeTotal_ones hw] at h2
      omega
    · exact absurd h2.1 hne
    · rw [h2] at hone
      contradiction

/-- **一只就够**：要召唤（盖放）的卡 `c` 满足第 `j` 只怪兽的「可以作为 2 只的数量解放」的条件的话，只解放它
（`[j]`）就满足 5 星以上的怪兽的解放（7 星以上也是：它算作 2 只）；还要解放之后主要怪兽区放得下、
它不是「不能为上级召唤而解放」的 -/
theorem State.tributeOk_double {s : State} {c : Card} {level j : Nat} {m : Monster} {f : CardFilter}
    (hm : s.me.monsters[j]? = some m) (hd : m.spec.doubleTribute = some f) (hf : f.matches c = true)
    (hn : m.noTribute = false) (hroom : mainCount (dropIdxs [j] s.me.monsters) < maxMonsters)
    (hl : 5 ≤ level) : s.tributeOk c level [j] = true := by
  have hp : pickIdxs [j] s.me.monsters = [m] := by
    simpa using pickIdxs_singleton s.me.monsters 0 j m hm
  have hj := lt_length_of_getElem? hm
  have h1 : 1 ≤ tributesFor level := by
    unfold tributesFor
    split <;> (try split) <;> omega
  have h2 := tributesFor_le level
  simp [State.tributeOk, hp, strictlyIncreasing, hj, tributeTotal, Monster.tributeWeight, hd, hf, hn, hroom, h1,
    h2]

/-! ## 可以不用解放作召唤 -/

/-- 通常召唤、盖放成功的话，解放的选择合法（`State.summonOk`） -/
theorem State.normalSummon_summonOk {s s' : State} {i : Nat} {ts : List Nat} {pos : Position} {c : Card}
    {spec : MonsterSpec} (h : s.normalSummon i ts pos = some s') (hc : s.me.hand[i]? = some c)
    (hk : c.kind = .monster spec) : s.summonOk c spec pos ts = true := by
  unfold State.normalSummon at h
  split at h
  · rw [hc] at h
    simp only [hk] at h
    split at h
    · rename_i hok
      exact (Bool.and_eq_true_iff.1 hok).2
    · contradiction
  · contradiction

/-- 5 星以上的怪兽不解放的话，上级召唤的解放不合法 -/
theorem State.tributeOk_nil {s : State} {c : Card} {level : Nat} (hl : 5 ≤ level) : s.tributeOk c level [] = false := by
  have h1 : 1 ≤ tributesFor level := by
    unfold tributesFor
    split <;> (try split) <;> omega
  simp [State.tributeOk, pickIdxs_nil, tributeTotal, Nat.not_le.2 h1]

/-- **不用解放的召唤**：5 星以上的怪兽不解放就通常召唤了的话，它有「可以不用解放作召唤」，条件成立、
主要怪兽区有空位（`State.freeSummonOk`） -/
theorem State.summon_free {s s' : State} {i : Nat} {c : Card} {spec : MonsterSpec}
    (h : s.step (.summon i []) = some s') (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec)
    (hl : 5 ≤ spec.level) : ∃ k, spec.freeSummon = some k ∧ s.procCond k = true ∧ s.freeSummonOk spec = true := by
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, -, hs⟩ := State.stepCore_turn hu rfl
  have hok := State.normalSummon_summonOk hs hc hk
  simp only [State.summonOk, State.tributeOk_nil hl, State.oneTributeOk_nil, Bool.false_or, Bool.or_false,
    Bool.and_eq_true] at hok
  have hf := hok.2
  unfold State.freeSummonOk at hf
  split at hf
  · rename_i k hk'
    simp only [Bool.and_eq_true] at hf
    refine ⟨k, hk', hf.1, ?_⟩
    simp [State.freeSummonOk, hk', hf.1, hf.2]
  · contradiction

/-- **不能不解放地盖放**：「可以不用解放作召唤」只是召唤，5 星以上的怪兽盖放一定要解放
（「可以不用解放作召唤·盖放」的炮手龙除外，`MonsterSpec.freeSet`） -/
theorem State.set_not_free {s s' : State} {i : Nat} {c : Card} {spec : MonsterSpec}
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hl : 5 ≤ spec.level) (hf : spec.freeSet = false) :
    s.step (.set i []) ≠ some s' := by
  intro h
  obtain ⟨u, hu, -⟩ := State.step_core h
  obtain ⟨-, -, -, hs⟩ := State.stepCore_turn hu rfl
  have hok := State.normalSummon_summonOk hs hc hk
  simp [State.summonOk, State.tributeOk_nil hl, hf] at hok

/-- **条件成立就能不解放召唤**：自己的主要阶段、这回合还能通常召唤（没有通常召唤过，没有「不能通常召唤」「不能召唤」），
手卡的这张怪兽不是仪式怪兽、不是「这张卡不能通常召唤」（只能盖放的也是）的怪兽、「可以不用解放作召唤」的条件成立的话，
不解放就能通常召唤（解放的选择不用看） -/
theorem State.normalSummon_free_isSome {s : State} {i : Nat} {c : Card} {spec : MonsterSpec}
    (hm : s.isMain = true) (hn : s.me.normalSummoned = false) (hnn : s.me.noNormal = false)
    (hs : s.me.noSummon = false) (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec)
    (hr : spec.ritual = false) (hno : spec.nomi = false) (hso : spec.setOnly = false)
    (hf : s.freeSummonOk spec = true) : (s.normalSummon i [] .attack).isSome = true := by
  unfold State.normalSummon
  simp only [hm, hn, hnn, hs, hc, hk, hr, hno, State.summonOk, hf, MonsterSpec.normalOk, hso, pickIdxs_nil]
  simp

/-- 「唯一的手卡」（疾风之暗黑骑士 盖亚）：这张卡还在手卡里时数，就是手卡只有 1 张 -/
theorem State.procCond_handOnly (s : State) : s.procCond .handOnly = true ↔ s.me.hand.length = 1 := by
  simp [State.procCond]

/-- 「对方场上有 `n` 只以上怪兽」（强力侵略者）：里侧表示的也算 -/
theorem State.procCond_oppAtLeast (s : State) (n : Nat) :
    s.procCond (.oppAtLeast n) = true ↔ n ≤ s.opp.monsters.length := by
  simp [State.procCond]


/-! ## 只在伤害步骤内的攻击力变化（冲刺战士、电子化明星、蒸汽机人、月之女战士、正义盟军 风哮怪、人狮兽、复王龙EX） -/

/-- 没有进行中的攻击时没有这种变化 -/
theorem State.battleMod_noBattle (s : State) (side : Side) (m : Monster) (h : s.battle = none) :
    s.battleMod side m = {} := by
  simp [State.battleMod, h]

/-- **宣言攻击时还没有变化**：伤害步骤之前（攻击宣言的窗口）不算，所以魔法筒给与的伤害是冲刺战士原本的攻击力 -/
theorem State.battleMod_declared (s : State) (side : Side) (m : Monster) (b : Attack) (hb : s.battle = some b)
    (hd : b.step = .declared) : s.battleMod side m = {} := by
  simp [State.battleMod, hb, hd]

/-- 不在这次战斗里的怪兽没有变化：自己的怪兽不是攻击的怪兽，对方的怪兽不是攻击对象 -/
theorem State.battleMod_bystander (s : State) (side : Side) (m : Monster) (b : Attack) (hb : s.battle = some b)
    (ha : side = .mine → b.attacker ≠ m.id) (ht : side = .opp → b.target ≠ some m.id) : s.battleMod side m = {} := by
  cases side
  · simp [State.battleMod, hb, ha rfl]
  · simp [State.battleMod, hb, ht rfl]

/-- **冲刺战士**：伤害步骤里，攻击的这张卡的攻击力上升（攻击怪兽、直接攻击都一样） -/
theorem State.battleMod_attacks (s : State) (b : Attack) (a : Monster) (n : Nat) (hb : s.battle = some b)
    (hs : b.step ≠ .declared) (ha : b.attacker = a.id) (hf : a.faceUp = true)
    (hi : a.spec.inBattle = [{ when := .attacks, atkUp := n }]) : s.battleMod .mine a = { atkUp := n } := by
  simp [State.battleMod, hb, hs, ha, hf, hi, BattleWhen.holds, Mods.add]

/-- **电子化明星**：只在直接攻击时上升 -/
theorem State.battleMod_direct (s : State) (b : Attack) (a : Monster) (n : Nat) (hb : s.battle = some b)
    (hs : b.step ≠ .declared) (ha : b.attacker = a.id) (hf : a.faceUp = true)
    (hi : a.spec.inBattle = [{ when := .direct, atkUp := n }]) :
    (s.battleMod .mine a).atkUp = if b.target = none then n else 0 := by
  cases ht : b.target <;> simp [State.battleMod, hb, hs, ha, hf, hi, ht, BattleWhen.holds, Mods.add]

/-- **蒸汽机人、暗黑迅猛龙**：攻击对方怪兽时上升，被攻击时下降（对方的这张卡被攻击：只有下降） -/
theorem State.battleMod_attacked (s : State) (b : Attack) (d : Monster) (n k : Nat) (hb : s.battle = some b)
    (hs : b.step ≠ .declared) (ht : b.target = some d.id) (hf : d.faceUp = true)
    (hi : d.spec.inBattle = [{ when := .attacked, atkDown := n }, { when := .attacksMonster, atkUp := k }]) :
    s.battleMod .opp d = { atkDown := n } := by
  simp [State.battleMod, hb, hs, ht, hf, hi, BattleWhen.holds, Mods.add]

/-- **月之女战士、太阳之战士、正义盟军 雷剑兵**：攻击的这张卡和表侧表示的这些属性的怪兽战斗时上升
（里侧守备表示的攻击对象在伤害计算时翻开之后才算） -/
theorem State.battleMod_attr (s : State) (b : Attack) (a d : Monster) (n : Nat) (attrs : List Attribute)
    (hb : s.battle = some b) (hs : b.step ≠ .declared) (ha : b.attacker = a.id) (hf : a.faceUp = true)
    (ht : b.target = some d.id) (hd : s.opp.monster? d.id = some d)
    (hi : a.spec.inBattle = [{ when := .battlesAttr attrs, atkUp := n }]) :
    (s.battleMod .mine a).atkUp = if d.faceUp && attrs.contains d.spec.attr then n else 0 := by
  simp [State.battleMod, hb, hs, ha, hf, ht, hd, hi, BattleWhen.holds, Mods.add]
  split <;> rfl

/-- **正义盟军 风哮怪**（对方的）：被这些属性的怪兽攻击时上升 -/
theorem State.battleMod_attr_attacked (s : State) (b : Attack) (a d : Monster) (n : Nat) (attrs : List Attribute)
    (hb : s.battle = some b) (hs : b.step ≠ .declared) (ha : s.me.monster? b.attacker = some a)
    (ht : b.target = some d.id) (hf : d.faceUp = true)
    (hi : d.spec.inBattle = [{ when := .battlesAttr attrs, atkUp := n }]) :
    (s.battleMod .opp d).atkUp = if a.faceUp && attrs.contains a.spec.attr then n else 0 := by
  simp [State.battleMod, hb, hs, ha, hf, ht, hi, BattleWhen.holds, Mods.add]
  split <;> rfl

/-! ## 只在伤害计算时的攻击力·守备力变化（摩天楼、暗黑都市、亚马逊的斗志、紫炎的霞城、异界空间-A地带） -/

/-- 没有战斗的时候没有「只在伤害计算时」的变化 -/
theorem State.clashMods_noBattle (s : State) (side : Side) (m : Monster) (h : s.battle = none) :
    s.clashMods side m = {} := by
  simp [State.clashMods, h]

/-- 宣言攻击时、伤害步骤开始时（还没到伤害计算）也没有 -/
theorem State.clashMods_notCalc (s : State) (b : Attack) (side : Side) (m : Monster) (hb : s.battle = some b)
    (h : b.step ≠ .damageCalc) : s.clashMods side m = {} := by
  simp [State.clashMods, hb, h]

/-- 直接攻击也没有（「攻击怪兽的场合」：没有攻击对象） -/
theorem State.clashMods_direct (s : State) (b : Attack) (side : Side) (m : Monster) (hb : s.battle = some b)
    (h : b.target = none) : s.clashMods side m = {} := by
  cases side <;> simp +contextual [State.clashMods, hb, h]

/-- 不在这次战斗里的怪兽、里侧表示的怪兽也没有 -/
theorem State.clashMods_bystander (s : State) (b : Attack) (side : Side) (m : Monster) (hb : s.battle = some b)
    (h1 : side = .mine → b.attacker ≠ m.id) (h2 : side = .opp → b.target ≠ some m.id) : s.clashMods side m = {} := by
  cases side <;> simp_all [State.clashMods]

theorem State.clashMods_faceDown (s : State) (side : Side) (m : Monster) (h : m.faceUp = false) :
    s.clashMods side m = {} := by
  unfold State.clashMods
  split <;> simp [h]

/-- 没有这种变化的话，攻击力就是不算它的攻击力（`State.atkNoClash`） -/
theorem State.atkOf_noClash (s : State) (side : Side) (m : Monster) (h : s.clashMods side m = {}) :
    s.atkOf side m = s.atkNoClash side m := by
  simp [State.atkOf, State.atkNoClash, h]

/-- 条件都满足的话，上升、下降 `Clash` 里的数值 -/
theorem Clash.mods_hit (k : Clash) (who side : Side) (m o : Monster) (atk weaker : Bool)
    (hf : k.f.matches who side m = true) (hr : k.role.all (· == atk) = true)
    (ho : k.foe.all (·.matches who side.other o) = true) (hw : (!k.weaker || weaker) = true) :
    k.mods who side m o atk weaker = { atkUp := k.atkUp, atkDown := k.atkDown, defDown := k.defDown } := by
  simp [Clash.mods, hf, hr, ho, hw]

/-- **摩天楼、暗黑都市、亚马逊的斗志**：「攻击力比对方高的怪兽」（`Clash.weaker`）：
不比另一只低的话没有变化 -/
theorem Clash.mods_not_weaker (k : Clash) (who side : Side) (m o : Monster) (atk : Bool) (hk : k.weaker = true) :
    k.mods who side m o atk false = {} := by
  simp [Clash.mods, hk]

/-- **紫炎的霞城**：只限攻击的怪兽的（`Clash.role`），攻击对象没有变化 -/
theorem Clash.mods_role (k : Clash) (who side : Side) (m o : Monster) (atk weaker r : Bool) (hk : k.role = some r)
    (h : r ≠ atk) : k.mods who side m o atk weaker = {} := by
  cases r <;> cases atk <;> simp_all [Clash.mods]

/-- **异界空间-A地带**：另一只战斗的怪兽不满足条件（`Clash.foe`）的话没有变化 -/
theorem Clash.mods_foe (k : Clash) (who side : Side) (m o : Monster) (atk weaker : Bool) (g : MonsterFilter)
    (hk : k.foe = some g) (h : g.matches who side.other o = false) : k.mods who side m o atk weaker = {} := by
  simp [Clash.mods, hk, h]
/-! ## 封锁陷阱卡：人造人-念力震慑者、王宫的通告、漆黑的战士 狼人 -/

/-- **人造人-念力震慑者**：双方场上有表侧表示的人造人-念力震慑者（召唤的响应窗口里的除外：召唤还没有成功）的话 -/
theorem State.jinzoOn_of {s : State} {w : Side} {m : Monster} (hm : m ∈ (s.player w).monsters) (hu : m.faceUp = true)
    (hn : m.spec.noTraps = true) (hs : m.id ∉ s.summoningIds) : s.jinzoOn = true := by
  unfold State.jinzoOn
  rw [List.any_eq_true]
  exact ⟨w, by cases w <;> simp, List.any_eq_true.2 ⟨m, hm, by simp [hu, hn, hs]⟩⟩

/-- 场上有表侧表示的人造人-念力震慑者的话，双方都不能发动陷阱卡（`State.canActivate_trapLock`） -/
theorem State.trapLock_jinzo {s : State} (who : Side) (h : s.jinzoOn = true) : s.trapLock who = true := by
  simp [State.trapLock, h]

/-- **漆黑的战士 狼人、幻影之龙**：战斗阶段中，对方场上有表侧表示的这种怪兽的话，自己不能发动陷阱卡 -/
theorem State.trapLock_warwolf {s : State} {who : Side} {m : Monster} (hp : s.phase = .battle)
    (hm : m ∈ (s.player who.other).monsters) (hu : m.faceUp = true) (hw : m.spec.foeNoTrapsInBattle = true)
    (hs : m.id ∉ s.summoningIds) : s.trapLock who = true := by
  unfold State.trapLock
  rw [hp]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  exact Or.inr ⟨rfl, m, hm, by simp [hu, hw, hs]⟩

/-- 不是战斗阶段、场上没有人造人-念力震慑者、不在鹰眼召唤成功的连锁里的话，可以发动陷阱卡（漆黑的战士 狼人只在
战斗阶段封锁） -/
theorem State.trapLock_not_battle {s : State} {who : Side} (hp : s.phase ≠ .battle) (hj : s.jinzoOn = false)
    (hc : s.noTrapChain = false) : s.trapLock who = false := by
  simp [State.trapLock, hj, hp, hc]

/-- **封锁陷阱卡**：`State.trapLock` 的话，有优先权的一方不能发动陷阱卡（盖放的陷阱卡、从手卡发动的都不行） -/
theorem State.canActivate_trapLock {s : State} {fromHand : Bool} {i : Nat} {c : Card} {t : Option Target}
    {d : List Nat} (hk : c.kind.isTrap = true) (hl : s.trapLock s.priority = true) :
    s.canActivate fromHand i c t d = false := by
  have ht : s.timingOk s.priority fromHand c.kind = false := by
    cases h : c.kind with
    | trap => simp [State.timingOk, hl]
    | _ => simp [h, CardKind.isTrap] at hk
  simp [State.canActivate, ht]

/-- **人造人-念力震慑者**：场上的陷阱卡的效果全部无效（持续效果不适用：`State.mods`、`State.attackBlocked`、
`State.positionLocked`；离场时也按无效处理：`State.release`、`State.removeSpellTraps`） -/
theorem State.auraOff_jinzo {s : State} {c : SetCard} (hj : s.jinzoOn = true) (ht : c.card.kind.isTrap = true) :
    s.auraOff c = true := by
  simp [State.auraOff, State.trapsOff, hj, ht]

/-- 魔法卡的效果不会被这样无效 -/
theorem State.auraOff_spell {s : State} {c : SetCard} (ht : c.card.kind.isTrap = false) : s.auraOff c = false := by
  simp [State.auraOff, ht]

/-- **王宫的通告**：场上有表侧表示的王宫的通告的话，其他的陷阱卡的效果无效（它自己的不无效） -/
theorem State.auraOff_decree {s : State} {w : Side} {c d : SetCard} (hd : d ∈ (s.player w).spellTraps)
    (hu : d.faceUp = true) (hn : Aura.negateTraps ∈ d.card.kind.auras) (hne : d.id ≠ c.id)
    (ht : c.card.kind.isTrap = true) : s.auraOff c = true := by
  simp only [State.auraOff, State.trapsOff, ht, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  refine Or.inr ⟨w, by cases w <;> simp, d, hd, ?_⟩
  simp [hu, hn, hne]

/-- **结算时被无效**：陷阱卡的一环结算时，场上有人造人-念力震慑者、王宫的通告的话效果不处理
（发动没有被无效：永续陷阱留在场上，`State.settleOff`）；暗之咒缚这样的卡（`Card.keepsTarget`）除外 -/
theorem State.resolveBody_trapNegated (s : State) (neg : List Nat) (pos : Nat) (l : Link) (hg : s.gameOver = false)
    (hn : pos ∉ neg) (hm : s.monNegated l = false) (hx : s.trapNegated l = true) :
    s.resolveBody neg pos l = (s.settleOff l, neg) := by
  simp [State.resolveBody, hg, hn, hm, hx]

/-- 被无效的永续陷阱（活死人的呼声）留在场上（不连着怪兽），别的陷阱卡和平常一样送去墓地 -/
theorem State.settleOff_persistent (s : State) (l : Link) (c : Card) (hc : l.card = some c)
    (hp : c.kind.persistent = true) (hk : c.keepsTarget = false) :
    s.settleOff l = s.place l.who c l.src none := by
  simp [State.settleOff, hc, hp, hk]

theorem State.settleOff_once (s : State) (l : Link) (c : Card) (hc : l.card = some c)
    (hp : c.kind.persistent = false) : s.settleOff l = s.finishLink l := by
  simp [State.settleOff, hc, hp]

/-- 暗之咒缚的效果不会这样被无效：它照样连着对象（ygopro 的 `EFFECT_FLAG_CONTINUOUS_TARGET`），之后持续效果被无效 -/
theorem State.trapNegated_keepsTarget (s : State) (l : Link) (c : Card) (hc : l.card = some c)
    (hk : c.keepsTarget = true) : s.trapNegated l = false := by
  simp [State.trapNegated, hc, hk]

/-- 被这样无效的一环不停下来选卡 -/
theorem State.needsChoice_trapNegated (s : State) (neg : List Nat) (pos : Nat) (l : Link)
    (hx : s.trapNegated l = true) : s.needsChoice neg pos l = false := by
  simp [State.needsChoice, hx]

/-- **超重力网被无效**：场上有人造人-念力震慑者、表侧表示的魔法陷阱卡都是陷阱卡的话，没有怪兽被魔法与陷阱区的卡
禁止攻击（`State.auraBlocked`；还能攻击吗另外看怪兽自己的限制：`State.attackBlocked_jinzo`） -/
theorem State.auraBlocked_jinzo (s : State) (side : Side) (m : Monster) (hj : s.jinzoOn = true)
    (ht : ∀ w, ∀ c ∈ (s.player w).spellTraps, c.faceUp = true → c.card.kind.isTrap = true) :
    s.auraBlocked side m = false := by
  unfold State.auraBlocked
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨w, -, c, hc, ⟨⟨hf, ho⟩, -⟩, -⟩ := h
  rw [State.auraOff_jinzo hj (ht w c hc hf)] at ho
  exact absurd ho (by decide)

/-- 所以那时一只怪兽能不能宣言攻击只看怪兽的限制：过迟的兽人（`MonsterSpec.lateAttack`）、巨角猛犸
（`State.monsterBlocked`）、特殊召唤它的效果写着的「不能攻击」（`Monster.limit`），和发动过的奇异三叶草
（`Player.attackOnly`） -/
theorem State.attackBlocked_jinzo (s : State) (side : Side) (m : Monster) (hj : s.jinzoOn = true)
    (ht : ∀ w, ∀ c ∈ (s.player w).spellTraps, c.faceUp = true → c.card.kind.isTrap = true) :
    s.attackBlocked side m =
      ((m.spec.lateAttack && m.normalUp) || s.monsterBlocked side m ||
        (s.player side).attackOnly.any (· != m.id) || m.limit == .noAttack) := by
  simp [State.attackBlocked, State.auraBlocked_jinzo s side m hj ht]

/-- **六芒星之咒缚被无效**：场上有人造人-念力震慑者的话，陷阱卡束缚的怪兽可以改变表示形式 -/
theorem State.positionLocked_jinzo (s : State) (m : Monster) (hj : s.jinzoOn = true)
    (ht : ∀ w, ∀ c ∈ (s.player w).spellTraps, c.faceUp = true → c.card.kind.isTrap = true) :
    s.positionLocked m = false := by
  unfold State.positionLocked
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨w, -, c, hc, ⟨⟨⟨hf, ho⟩, -⟩, -⟩, -⟩ := h
  rw [State.auraOff_jinzo hj (ht w c hc hf)] at ho
  exact absurd ho (by decide)

/-- **被无效的陷阱卡不随怪兽离场**：效果被无效的陷阱卡（王宫的通告下的暗之咒缚，人造人-念力震慑者下的活死人的呼声）
连着的怪兽离场（被破坏、被除外）的话，那张卡留在场上（编号和卡不变，不再连着怪兽）。ygopro 在怪兽离场时看它是不是无效 -/
theorem State.removeMonsters_auraOff (s : State) (side side' : Side) (pred : Monster → Bool) (b g : Bool)
    (c : SetCard) (hc : c ∈ (s.player side').spellTraps) (ho : s.auraOff c = true) :
    ∃ c' ∈ ((s.removeMonsters side pred b g).player side').spellTraps, c'.id = c.id ∧ c'.card = c.card := by
  generalize hids : ((s.player side).monsters.filter pred).map Monster.id = ids
  refine ⟨SetCard.release ids (b || g) (s.auraOff c) c, ?_, by unfold SetCard.release; split <;> rfl,
    by unfold SetCard.release; split <;> rfl⟩
  have hkeep : SetCard.attachedTo ids (SetCard.release ids (b || g) (s.auraOff c) c) = false := by
    unfold SetCard.release
    split
    · rfl
    · rename_i hn
      simp only [ho, Bool.or_true, Bool.and_true, Bool.not_eq_true] at hn
      exact hn
  have hmem : SetCard.release ids (b || g) (s.auraOff c) c ∈ ((s.release ids (b || g)).player side').spellTraps := by
    unfold State.release
    cases side' <;> exact List.mem_map_of_mem (f := fun c => c.release ids (b || g) (s.auraOff c)) hc
  unfold State.removeMonsters
  rw [hids]
  cases b <;> cases g <;> cases side <;> cases side' <;>
    simp_all [State.detach, State.dropSpellTraps, State.dropMonsters, State.toGrave, State.addPending,
      State.modifyPlayer, State.player, Player.put, Player.bury, Side.other]

/-- **被无效的活死人的呼声离场**：效果被无效的话，它特殊召唤的怪兽不被破坏（双方的怪兽都不变）。
苏生之魂这样 `Bond.always` 的卡不是这样 -/
theorem State.bounceSpellTrap_auraOff (s : State) (side w : Side) (c : SetCard) (ho : s.auraOff c = true)
    (hl : c.card.bond.always = false) :
    ((s.bounceSpellTrap side c).player w).monsters = (s.player w).monsters := by
  unfold State.bounceSpellTrap
  have ht : c.takes (s.auraOff c) false = false := by simp [SetCard.takes, ho, hl]
  simp only [ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [State.dropBound_nil_monsters]
  cases side <;> cases w <;> rfl

/-- **解放、作为素材的怪兽连着被无效的陷阱卡**：判断无效用的是离场之前的局面（`off`），效果被无效的话
不送去墓地，留在场上、不再连着怪兽（人造人-念力震慑者自己被解放的时候也一样） -/
theorem State.releaseWith_off (s : State) (ids : List Nat) (b : Bool) (off : SetCard → Bool) (side : Side)
    (c : SetCard) (hc : c ∈ (s.player side).spellTraps) (ha : c.attachedTo ids = true) (ho : off c = true) :
    { c with attached := none } ∈ ((s.releaseWith ids b off).player side).spellTraps := by
  have h : c.release ids b (off c) = { c with attached := none } := by simp [SetCard.release, ha, ho]
  rw [← h]
  unfold State.releaseWith
  cases side <;> exact List.mem_map_of_mem (f := fun c => c.release ids b (off c)) hc

/-! ## 封锁特殊召唤（结界像、虚无魔人、虚无之统括者、曾被称为神的龟、正义盟军 D.D.阻隔虫） -/

/-- `State.maySpecial` 可以的话，发动过的卡的誓约也不禁止（`Player.maySpecial`） -/
theorem State.maySpecial_player {s : State} {who : Side} {c : Card} {how : SpHow}
    (h : s.maySpecial who c how = true) : (s.player who).maySpecial c how = true := by
  simp only [State.maySpecial, Bool.and_eq_true] at h
  exact h.1

/-- 能特殊召唤：发动过的卡的誓约不禁止，场上的怪兽的封锁（`State.spLocks`）也都不禁止 -/
theorem State.maySpecial_iff {s : State} {who : Side} {c : Card} {how : SpHow} :
    s.maySpecial who c how = true ↔
      (s.player who).maySpecial c how = true ∧ ∀ o ∈ s.spLocks who, o.forbids c how = false := by
  simp [State.maySpecial]

/-- 对 `who` 的封锁：某一方（`w`）场上表侧表示、不在召唤之际的怪兽的 `spLock`；「对方不能特殊召唤」的
（`spLockFoe`，虚无之统括者）只在 `who` 的对方场上才算 -/
theorem State.mem_spLocks {s : State} {who : Side} {o : Oath} :
    o ∈ s.spLocks who ↔ ∃ w, ∃ m ∈ (s.player w).monsters, m.faceUp = true ∧ s.summoningIds.contains m.id = false ∧
      (m.spec.spLockFoe = false ∨ w ≠ who) ∧ m.spec.spLock = some o := by
  simp only [State.spLocks, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨w, -, m, hm, h⟩
    refine ⟨w, m, hm, ?_⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
    · contradiction
  · rintro ⟨w, m, hm, hf, hs, hw, hl⟩
    refine ⟨w, by cases w <;> simp, m, hm, ?_⟩
    have hc : (m.faceUp && !s.summoningIds.contains m.id && (!m.spec.spLockFoe || w != who)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨hf, hs⟩, hw⟩
    simp only [hc, ↓reduceIte]
    exact hl

/-- **场上的封锁**：场上有表侧表示、不在召唤之际的封锁怪兽，它禁止的特殊召唤哪一种都不行（效果、融合、仪式、同调、
超量、连接、灵摆、召唤规则：都看 `State.maySpecial`）。虚无魔人禁止所有的（`Oath.forbids_of_none`） -/
theorem State.maySpecial_lock {s : State} {who w : Side} {m : Monster} {o : Oath} {c : Card} {how : SpHow}
    (hm : m ∈ (s.player w).monsters) (hf : m.faceUp = true) (hs : s.summoningIds.contains m.id = false)
    (hw : m.spec.spLockFoe = false ∨ w ≠ who) (hl : m.spec.spLock = some o) (ho : o.forbids c how = true) :
    s.maySpecial who c how = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := (State.maySpecial_iff.1 h).2 o (State.mem_spLocks.2 ⟨w, m, hm, hf, hs, hw, hl⟩)
  rw [ho] at this
  contradiction

/-- 没有封锁的话和以前一样，只看发动过的卡的誓约 -/
theorem State.maySpecial_noLocks {s : State} {who : Side} (h : s.spLocks who = []) (c : Card) (how : SpHow) :
    s.maySpecial who c how = (s.player who).maySpecial c how := by
  simp [State.maySpecial, h]

/-- **没有封锁**：场上表侧表示、不在召唤之际、对 `who` 起作用的怪兽都没有 `spLock` 的话没有封锁。里侧表示的、
召唤的响应窗口里的、效果被无效的（`MonsterSpec.strip_spLock`）、自己场上的虚无之统括者都不封锁 -/
theorem State.spLocks_eq_nil {s : State} {who : Side}
    (h : ∀ w, ∀ m ∈ (s.player w).monsters, m.faceUp = true → s.summoningIds.contains m.id = false →
      (m.spec.spLockFoe = false ∨ w ≠ who) → m.spec.spLock = none) : s.spLocks who = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro o ho
  obtain ⟨w, m, hm, hf, hs, hw, hl⟩ := State.mem_spLocks.1 ho
  rw [h w m hm hf hs hw] at hl
  contradiction

/-- 效果被无效的怪兽没有封锁 -/
theorem MonsterSpec.strip_spLock (spec : MonsterSpec) : spec.strip.spLock = none := rfl

/-- **结界像**（「双方不是暗属性怪兽不能特殊召唤」）：是那个属性的怪兽不被禁止，别的属性的被禁止，
哪种召唤方法都一样 -/
theorem Oath.forbids_attrs {a : Attribute} {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (how : SpHow) :
    ({ noSpecial := true, spExcept := some { attrs := [a] } } : Oath).forbids c how = (spec.attr != a) := by
  simp [Oath.forbids, CardFilter.matches, CardFilter.monsterOk, hk]
  cases spec.attr <;> cases a <;> decide

/-- **正义盟军 D.D.阻隔虫**（「双方不能把光属性怪兽特殊召唤」）：只禁止那个属性的怪兽 -/
theorem Oath.forbids_notAttrs {a : Attribute} {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (how : SpHow) :
    ({ noSpecial := true, spExcept := some { notAttrs := [a] } } : Oath).forbids c how = (spec.attr == a) := by
  simp [Oath.forbids, CardFilter.matches, CardFilter.monsterOk, hk]
  cases spec.attr <;> cases a <;> decide

/-- **后被称为龟的神**（「攻击力 1800 以下的怪兽不能特殊召唤」，`minAtk := some 1801`）：禁止攻击力比 `n` 低的；
攻击力写着「?」的不禁止（`CardFilter.orAny`） -/
theorem Oath.forbids_minAtk {n : Nat} {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (how : SpHow) :
    ({ noSpecial := true, spExcept := some { minAtk := some n, orAny := true } } : Oath).forbids c how =
      (!spec.anyAtk && decide (spec.atk < n)) := by
  cases ha : spec.anyAtk <;> simp [Oath.forbids, CardFilter.matches, CardFilter.monsterOk, hk, ha]
  by_cases h : n ≤ spec.atk <;> simp [h] <;> omega

/-- **曾被称为神的龟**（「攻击力 1800 以上的怪兽不能特殊召唤」，`maxAtk := some 1799`）：禁止攻击力比 `n` 高的；
攻击力写着「?」的不禁止 -/
theorem Oath.forbids_maxAtk {n : Nat} {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec)
    (how : SpHow) :
    ({ noSpecial := true, spExcept := some { maxAtk := some n, orAny := true } } : Oath).forbids c how =
      (!spec.anyAtk && decide (n < spec.atk)) := by
  cases ha : spec.anyAtk <;> simp [Oath.forbids, CardFilter.matches, CardFilter.monsterOk, hk, ha]
  by_cases h : spec.atk ≤ n <;> simp [h] <;> omega


/-! ## 召唤成功时陷阱卡不能发动（鹰眼）、攻击之后变成守备表示（长枪龙、哥布林突击部队） -/

/-- 鹰眼通常召唤成功之后这次连锁还没结束（`State.noTrapChain`）的话，双方都不能发动陷阱卡
（`State.canActivate_trapLock`） -/
theorem State.trapLock_noTrapChain {s : State} (who : Side) (h : s.noTrapChain = true) : s.trapLock who = true := by
  simp [State.trapLock, h]

/-- 通常召唤成功的怪兽有「这张卡召唤成功时，陷阱卡不能发动」（`MonsterSpec.sumNoTraps`）的话，召唤成功的窗口
打开时记下 `noTrapChain` -/
theorem State.summonSuccess_lock {s : State} {id : Nat} {m : Monster} (hm : s.me.monster? id = some m)
    (hk : m.spec.sumNoTraps = true) : (s.summonSuccess id).noTrapChain = true := by
  simp [State.summonSuccess, hm, hk]

/-- 没有这个效果的怪兽通常召唤成功时不记 -/
theorem State.summonSuccess_noLock {s : State} {id : Nat}
    (h : ∀ m, s.me.monster? id = some m → m.spec.sumNoTraps = false) : (s.summonSuccess id).noTrapChain = false := by
  cases hm : s.me.monster? id with
  | none => simp [State.summonSuccess, hm]
  | some m => simp [State.summonSuccess, hm, h m hm]

/-- 召唤成功的窗口照常打开，回合玩家先得到优先权 -/
theorem State.summonSuccess_window (s : State) (id : Nat) :
    (s.summonSuccess id).window = some (.summoned id false) ∧ (s.summonSuccess id).priority = .mine ∧
      (s.summonSuccess id).chain = s.chain := ⟨rfl, rfl, rfl⟩

/-- 效果被无效的怪兽没有这几个效果（`MonsterSpec.strip`） -/
theorem MonsterSpec.strip_sumNoTraps (m : MonsterSpec) :
    m.strip.sumNoTraps = false ∧ m.strip.defAfterAttack = false ∧ m.strip.defAtBattleEnd = false := ⟨rfl, rfl, rfl⟩

/-- **伤害步骤结束时变成守备表示**：攻击的怪兽 `m` 还在场上的话，伤害步骤结束时（`State.endDamageStep`）记下它
这回合进入过伤害步骤（`Monster.battled`）；它有「这张卡攻击的场合，伤害步骤结束时变成守备表示」
（`MonsterSpec.defAfterAttack`）而且是表侧攻击表示的话变成表侧守备表示，否则表示形式不变 -/
theorem State.endDamageStep_monster {s : State} {b : Attack} {m : Monster} (hm : s.me.monster? b.attacker = some m) :
    (s.endDamageStep b).me.monster? b.attacker = some { m with
      battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos } := by
  simp only [State.endDamageStep, State.updateMonster, State.modifyPlayer, Player.monster?] at hm ⊢
  have hid : m.id = b.attacker := by
    have := List.find?_some hm
    simpa using this
  rw [List.find?_map]
  have hp : ((fun x : Monster => x.id == b.attacker) ∘ fun x : Monster => if x.id == b.attacker then
      { x with battled := true, pos := if x.spec.defAfterAttack && x.pos == .attack then .defense else x.pos }
      else x) = fun x => x.id == b.attacker := by
    funext x
    by_cases h : x.id = b.attacker <;> simp [h]
  rw [hp, hm]
  simp [hid]

/-- 伤害步骤结束时攻击结束（`battle := none`），基本分不变 -/
theorem State.endDamageStep_battle (s : State) (b : Attack) :
    (s.endDamageStep b).battle = none ∧ (s.endDamageStep b).me.lp = s.me.lp ∧ (s.endDamageStep b).opp.lp = s.opp.lp ∧
      (s.endDamageStep b).opp = s.opp := ⟨rfl, rfl, rfl, rfl⟩

/-- **战斗阶段结束时变成守备表示**：进入主要阶段 2 时（`State.endBattlePhase`），这回合进入过伤害步骤的
（`Monster.battled`）有「这张卡攻击的场合，战斗阶段结束时变成守备表示」（`MonsterSpec.defAtBattleEnd`）的
表侧攻击表示的怪兽变成表侧守备表示，其他的怪兽不变 -/
theorem State.endBattlePhase_monsters (s : State) :
    s.endBattlePhase.me.monsters = s.me.monsters.map fun m =>
      if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then { m with pos := .defense } else m := rfl

theorem State.endBattlePhase_phase (s : State) :
    s.endBattlePhase.phase = .main2 ∧ s.endBattlePhase.opp = s.opp ∧ s.endBattlePhase.me.lp = s.me.lp :=
  ⟨rfl, rfl, rfl⟩

/-- 战斗阶段里 `.toMain2`：战斗阶段结束（`State.endBattlePhase`） -/
theorem State.turnAction_toMain2 {s : State} (h : s.phase = .battle) :
    s.turnAction .toMain2 = some s.endBattlePhase := by
  simp [State.turnAction, h]

/-! ## 从卡组最上面送去墓地（针虫的巢窟、针虫、吸血者、光之援军） -/

/-- 把卡组最上面 `n` 张送去墓地（`Player.mill`）：卡组去掉最上面的 `n` 张，那几张按顺序放在墓地的最后；
手卡、场上的卡、基本分不变 -/
theorem Player.mill_spec (p : Player) (n : Nat) :
    (p.mill n).deck = p.deck.drop n ∧ (p.mill n).grave = p.grave ++ p.deck.take n ∧
      (p.mill n).hand = p.hand ∧ (p.mill n).monsters = p.monsters ∧ (p.mill n).spellTraps = p.spellTraps ∧
      (p.mill n).lp = p.lp := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 卡组不够的话送到没有为止：卡组空了，全部在墓地里 -/
theorem Player.mill_all (p : Player) {n : Nat} (h : p.deck.length ≤ n) :
    (p.mill n).deck = [] ∧ (p.mill n).grave = p.grave ++ p.deck := by
  simp [Player.mill, List.drop_eq_nil_of_le h, List.take_of_length_le h]

/-- 卡组和墓地合起来的张数不变：送去墓地的正好是卡组少了的那几张 -/
theorem Player.mill_count (p : Player) (n : Nat) :
    (p.mill n).deck.length + (p.mill n).grave.length = p.deck.length + p.grave.length := by
  simp only [Player.mill, List.length_drop, List.length_append, List.length_take]
  omega

/-- **结算**：发动的一方的卡组最上面 `mine` 张、对方卡组最上面 `opp` 张送去墓地（`Player.mill`），对象不看；
连锁、战斗这些都不变 -/
theorem State.resolve_mill (s : State) (who : Side) (mine opp : Nat) (need : Bool) (r : Option Ref) :
    (s.resolve who (.mill mine opp need) r).player who = (s.player who).mill mine ∧
      (s.resolve who (.mill mine opp need) r).player who.other = (s.player who.other).mill opp ∧
      (s.resolve who (.mill mine opp need) r).chain = s.chain ∧
      (s.resolve who (.mill mine opp need) r).battle = s.battle := by
  cases who <;> simp [State.resolve, State.modifyPlayer, State.player, Side.other]

/-- **发动条件**：`need` 为真时（针虫的巢窟）双方卡组都要有那么多张 -/
theorem State.refFor_mill (s : State) (who : Side) (mine opp : Nat) (need : Bool) :
    s.refFor who (.mill mine opp need) none =
      if !need || (decide (mine ≤ (s.player who).deck.length) && decide (opp ≤ (s.player who.other).deck.length))
      then some none else none := rfl

/-- 诱发效果（针虫、吸血者：ygopro 的 `chk==0` 直接返回真）卡组不够也能发动 -/
theorem State.refFor_mill_free (s : State) (who : Side) (mine opp : Nat) :
    s.refFor who (.mill mine opp false) none = some none := rfl

/-- 针虫的巢窟：自己卡组不到 `mine` 张的话不能发动（ygopro 的 `IsPlayerCanDiscardDeck(tp,5)`） -/
theorem State.refFor_mill_short {s : State} {who : Side} {mine : Nat} (opp : Nat)
    (h : (s.player who).deck.length < mine) : s.refFor who (.mill mine opp true) none = none := by
  have : ¬ mine ≤ (s.player who).deck.length := by omega
  simp [State.refFor, this]

/-- 不取对象，诱发效果和魔法陷阱的效果一样（卡组不够也能发动），结算时预算不增加（`State.mill_core`） -/
theorem TrigEffect.mill_safe (mine opp : Nat) (need : Bool) :
    (TrigEffect.mill mine opp).safe = true ∧ (TrigEffect.mill mine opp).toEffect = .mill mine opp false ∧
      (Effect.mill mine opp need).safe = true ∧ (Effect.mill mine opp need).targeted = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **送去墓地的代价**（光之援军）：发动时自己卡组至少有 `n` 张卡（不用选卡）；发动之后，卡组最上面的 `n` 张已经
送去墓地，接在墓地的最后 -/
theorem State.activateFrom_mill {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n : Nat}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .mill n) (hm : c.isMonster = false)
    (h : s.activateFrom fromHand i t d = some x) :
    d = [] ∧ n ≤ (s.player s.priority).deck.length ∧
      (x.player s.priority).deck = (s.player s.priority).deck.drop n ∧
      (x.player s.priority).grave = (s.player s.priority).grave ++ (s.player s.priority).deck.take n := by
  have hx := State.activateFrom_payFor hs (by simp [hc, Cost.tributes]) h
  simp only [State.activateFrom, hs] at h
  have hok := State.activateCard_cost h
  rw [hc] at hok
  simp only [Cost.ok, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Player.leave_deck] at hok
  rw [hx]
  simp [Player.payFor, hc, Cost.pay, Player.mill, Player.leave_deck, Player.leave_grave_spell _ _ _ hm, hok.1, hok.2,
    Player.lockName, Player.swear, Player.swearOath]

/-- 自己卡组不到 `n` 张的话不能发动 -/
theorem State.no_mill_no_activate {s : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} {c : Card} {src : Option Nat} {n : Nat}
    (hs : s.source fromHand i = some (c, src)) (hc : c.kind.cost = .mill n) (hm : c.isMonster = false)
    (hd : (s.player s.priority).deck.length < n) : s.activateFrom fromHand i t d = none := by
  cases h : s.activateFrom fromHand i t d with
  | none => rfl
  | some x =>
    have := (State.activateFrom_mill hs hc hm h).2.1
    omega

/-- 光之援军：检索的发动条件（卡组里有可以加入手卡的卡）按**支付代价之前**的局面判断（`State.targetState` 就是
原来的局面，和 ygopro 一样先检查 `chk==0` 再支付代价），所以作为代价送去墓地的卡也算；结算时它已经不在卡组里的话
什么都不加入手卡 -/
theorem State.targetState_mill {s : State} {fromHand : Bool} {i : Nat} {c : Card} {d : List Nat} {n : Nat}
    {f : CardFilter} {lock g : Bool} (hc : c.kind.cost = .mill n) (he : c.kind.effect? = some (.search f lock g)) :
    s.targetState fromHand i c d = s := by
  simp [State.targetState, hc, Cost.tributes, he, Effect.costFirst]

/-! ## 任意数量特殊召唤（鬣狗、突击枪犬、英雄小子、首领龟、D少年组、巨型病毒、迅捷鼯鼠） -/

/-- **发动条件**：可以不特殊召唤的（巨型病毒、迅捷鼯鼠：强制发动，ygopro 的 `chk==0` 直接返回真）总能发动；
别的要怪兽区有空位、卡组（手卡）里有能特殊召唤的那种卡（`State.swarmAny`） -/
theorem State.refFor_swarm (s : State) (who : Side) (w : Swarm) :
    s.refFor who (.swarm w) none = if w.opt || s.swarmAny who w then some none else none := rfl

/-- **结算时选卡**：选的编号从小到大、每张都能特殊召唤、只数不超过空位（`State.swarmOk`）；至少要选 1 张，
只有可以不特殊召唤的（`Swarm.opt`）在现在能特殊召唤的时候（ygopro 这时问「是否特殊召唤」）可以一张都不选 -/
theorem State.choiceRef_swarm (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) :
    (s.choiceRef who (.swarm w) (some (.many ps))).isSome = true ↔
      s.swarmOk who w ps = true ∧ (ps ≠ [] ∨ (w.opt = true ∧ s.swarmAny who w = true)) := by
  simp only [State.choiceRef]
  cases ps <;> split <;> rename_i h <;> simp_all

/-- 不能不特殊召唤的（鬣狗这样「可以……特殊召唤」的诱发效果：发动了就要选）不能一张都不选 -/
theorem State.choiceRef_swarm_nil (s : State) (who : Side) (w : Swarm) (h : w.opt = false) :
    s.choiceRef who (.swarm w) (some (.many [])) = none := by
  simp [State.choiceRef, h]

/-- 选出的卡：在 `idxs` 里的编号的那几张 -/
theorem mem_pickIdxs {α : Type} {idxs : List Nat} {x : α} : ∀ {l : List α} {b : Nat},
    x ∈ pickIdxs idxs l b → ∃ j ∈ idxs, b ≤ j ∧ l[j - b]? = some x
  | [], _, h => by simp [pickIdxs] at h
  | y :: ys, b, h => by
    simp only [pickIdxs] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨b, hb, Nat.le_refl _, by simp⟩
      · obtain ⟨j, hj, hle, hget⟩ := mem_pickIdxs h
        refine ⟨j, hj, by omega, ?_⟩
        have : j - b = (j - (b + 1)) + 1 := by omega
        rw [this]; simpa using hget
    · obtain ⟨j, hj, hle, hget⟩ := mem_pickIdxs h
      refine ⟨j, hj, by omega, ?_⟩
      have : j - b = (j - (b + 1)) + 1 := by omega
      rw [this]; simpa using hget

/-- 能特殊召唤的卡都是怪兽卡，所以一张变成一只 -/
theorem swarmMonsters_length_eq (w : Swarm) (id : Nat) (cds : List (Card × Bool))
    (h : ∀ x ∈ cds, x.1.canSpecial = true) : (swarmMonsters w id cds).length = cds.length := by
  induction cds generalizing id with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨c, d⟩ := x
    have hc := h (c, d) (by simp)
    have hr : ∀ x ∈ rest, x.1.canSpecial = true := fun x hx => h x (by simp [hx])
    simp only [swarmMonsters]
    split
    · simp only [List.length_cons, ih (id + 1) hr]
    · rename_i hk
      cases hck : c.kind with
      | monster spec => exact absurd hck (hk spec)
      | _ => simp [Card.canSpecial, hck] at hc

/-- **选了几张就特殊召唤几只**：合法的选法（`State.swarmOk`）选的都是能特殊召唤的怪兽卡，按选的顺序上场
（D少年组受到的伤害是 1000 × 这个只数） -/
theorem State.swarmOk_count {s : State} {who : Side} {w : Swarm} {ps : List (Nat × Bool)}
    (h : s.swarmOk who w ps = true) :
    (swarmMonsters w s.nextId ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd))).length =
      ps.length := by
  simp only [State.swarmOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hinc, hall⟩, -⟩ := h
  have hpick : ∀ x ∈ ps, ∃ c, (w.src (s.player who))[x.1]? = some c ∧ c.canSpecial = true := by
    intro x hx
    have := hall x hx
    simp only [State.swarmPick] at this
    split at this
    · rename_i c hc
      simp only [Bool.and_eq_true] at this
      exact ⟨c, hc, this.1.1.2⟩
    · contradiction
  have hlen : (pickIdxs (ps.map Prod.fst) (w.src (s.player who))).length = ps.length := by
    rw [length_pickIdxs _ _ 0 hinc, List.length_map]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    obtain ⟨c, hc, -⟩ := hpick x hx
    have := (List.getElem?_eq_some_iff.1 hc).1
    omega
  rw [swarmMonsters_length_eq, List.length_zip, hlen, List.length_map, Nat.min_self]
  intro x hx
  have hc := (List.of_mem_zip hx).1
  obtain ⟨j, hj, -, hget⟩ := mem_pickIdxs hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
  obtain ⟨c, hc', hs⟩ := hpick y hy
  simp only [Nat.sub_zero] at hget
  rw [hc'] at hget
  cases hget
  exact hs

/-- **结算**：先给与对方伤害、回复自己的基本分（巨型病毒、迅捷鼯鼠），然后选法还合法的话特殊召唤
（`State.swarmIn`），自己受到特殊召唤的只数 × `hurt` 的伤害（D少年组）；没有选（`none`）的话只有前面那部分 -/
theorem State.resolve_swarm (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) :
    s.resolve who (.swarm w) (some (.many ps)) =
      let t := (s.modifyPlayer who.other (·.damage (s.takes who.other w.burn))).modifyPlayer who (·.heal w.heal)
      if t.swarmOk who w ps then
        (t.swarmIn who w ps).modifyPlayer who (·.damage (t.takes who (w.hurt * ps.length) true))
      else t := rfl

theorem State.resolve_swarm_none (s : State) (who : Side) (w : Swarm) :
    s.resolve who (.swarm w) none =
      (s.modifyPlayer who.other (·.damage (s.takes who.other w.burn))).modifyPlayer who (·.heal w.heal) := rfl

/-- **特殊召唤之后**：选的卡离开卡组（手卡），变成的怪兽按顺序放在怪兽区最后，编号接着 `nextId`；
对方不变，基本分不变 -/
theorem State.swarmIn_player (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) :
    ((s.swarmIn who w ps).player who).monsters = (s.player who).monsters ++
        swarmMonsters w s.nextId ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd)) ∧
      w.src ((s.swarmIn who w ps).player who) = dropIdxs (ps.map Prod.fst) (w.src (s.player who)) ∧
      ((s.swarmIn who w ps).player who).lp = (s.player who).lp ∧
      (s.swarmIn who w ps).player who.other = s.player who.other := by
  unfold State.swarmIn Swarm.src
  cases w.fromHand <;> cases who <;> simp [State.modifyPlayer, State.player, State.addPending, Side.other]

/-- 从卡组特殊召唤的手卡不变，从手卡特殊召唤的卡组不变 -/
theorem State.swarmIn_other_src (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) :
    (w.fromHand = false → ((s.swarmIn who w ps).player who).hand = (s.player who).hand) ∧
      (w.fromHand = true → ((s.swarmIn who w ps).player who).deck = (s.player who).deck) := by
  unfold State.swarmIn
  constructor <;> intro h <;> cases who <;> simp [h, State.modifyPlayer, State.player, State.addPending]

/-- 特殊召唤的怪兽：这回合召唤过（不能再通常召唤那样的不算），在主要怪兽区；`pos := some .faceDown`（迅捷鼯鼠）的是
里侧守备表示，别的是表侧表示（所以「特殊召唤成功时」的效果诱发，见 `State.swarmIn`） -/
theorem swarmMonsters_spec (w : Swarm) (id : Nat) (cds : List (Card × Bool)) :
    ∀ m ∈ swarmMonsters w id cds, m.summoned = true ∧ m.zone = .main ∧
      (w.pos = some .faceDown → m.pos = .faceDown) ∧ (w.pos ≠ some .faceDown → m.faceUp = true) := by
  induction cds generalizing id with
  | nil => simp [swarmMonsters]
  | cons x rest ih =>
    obtain ⟨c, d⟩ := x
    intro m hm
    simp only [swarmMonsters] at hm
    split at hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · refine ⟨rfl, rfl, fun h => by simp [Swarm.posOf, h], fun h => ?_⟩
        have : (w.pos == some .faceDown) = false := by simpa using h
        rw [Monster.doze_faceUp]
        simp only [Monster.faceUp, Swarm.posOf, this]
        cases d <;> decide
      · exact ih (id + 1) m hm
    · exact ih id m hm

/-- 「可以……特殊召唤」的诱发效果也是「安全」的效果，特殊召唤怪兽 -/
theorem TrigEffect.swarm_safe (w : Swarm) :
    (TrigEffect.swarm w).safe = true ∧ (TrigEffect.swarm w).toEffect = .swarm w ∧ (Effect.swarm w).safe = true ∧
      (Effect.swarm w).spSummons = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 场上的这张卡被破坏送去墓地时 -/

/-- **什么时候诱发**（`TrigWhen.destroyed`）：从场上送去墓地时看原因（`Gone`）。「被破坏」（`e` 为假：水精鳞-深渊琳德）
被战斗破坏、被卡的效果破坏、被规则破坏都诱发，被解放、作为素材、不破坏地送去墓地不诱发；「被卡的效果破坏」
（`e` 为真：杀人马铃薯、暗海救生圈、XX-剑士 加尔塞姆）只在被卡的效果破坏时诱发 -/
theorem TrigWhen.destroyed_firesOn (e f : Bool) (g : Gone) :
    (TrigWhen.destroyed e f).firesOn (.toGrave g) =
      (if e then g == .effect else g != .released && g != .material && g != .sent) := rfl

/-- 不是从场上送去墓地、不是召唤被无效的时候（召唤、反转、战斗破坏对方怪兽、给与伤害……）不诱发 -/
theorem TrigWhen.destroyed_firesOn_other (e f : Bool) (ev : TrigEvent) (hev : ev.isToGrave = false)
    (hn : ev ≠ .negated) : (TrigWhen.destroyed e f).firesOn ev = false := by
  cases ev <;> simp_all [TrigEvent.isToGrave, TrigWhen.firesOn]

/-- **离场的原因**（`Monster.gone`）：没有被破坏（`destroyed` 为假）的话就是给出的原因 `why`：解放（没有给出时）、作为素材、送去墓地；
被破坏的话，记着 `Monster.byBattle` 的是被战斗破坏，记着 `Monster.byRule` 的是被规则破坏，都没有的是被卡的效果破坏 -/
theorem Monster.gone_spec (m : Monster) :
    m.gone false = .released ∧ (∀ why, m.gone false why = why) ∧ (m.byBattle = true → m.gone true = .battle) ∧
      (m.byBattle = false → m.byRule = true → m.gone true = .rule) ∧
      (m.byBattle = false → m.byRule = false → m.gone true = .effect) := by
  refine ⟨rfl, fun _ => rfl, fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> simp [Monster.gone, *]

/-- **被规则破坏**：得到控制权的怪兽放不下的话记下 `byRule` 再破坏（`State.handOver_full`），
它离场的原因是被规则破坏（ygopro 的 `REASON_RULE`），不是被卡的效果破坏 -/
theorem Monster.gone_byRule (m : Monster) :
    ({ m with byRule := true } : Monster).gone true = if m.byBattle then .battle else .rule := by
  cases m.byBattle <;> simp [Monster.gone]

/-- **诱发的话**：原因对得上（`TrigWhen.destroyed_firesOn`）、不是灵摆怪兽
（灵摆怪兽离场时加入额外卡组）的话诱发，由持有者在墓地里发动（不记着场上的怪兽），不算通常召唤成功时诱发的 -/
theorem Monster.fires_destroyed (m : Monster) (side : Side) (t : TrigAbility) (e f : Bool) (g : Gone)
    (ht : m.spec.trigger = some t) (hw : t.when = .destroyed e f) (hs : m.spec.scale = none)
    (hg : (if e then g == .effect else g != .released && g != .material && g != .sent) = true) :
    m.fires side (.toGrave g) =
      [{ who := if m.foreign then side.other else side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := none, onSummon := false, cond := t.cond }] := by
  simp [Monster.fires, ht, hw, hs, TrigWhen.firesOn, hg, TrigEvent.isToGrave]

/-- **原因对不上的话不诱发**：被解放、作为素材、不破坏地送去墓地（马骨的对价、即神佛）；「被卡的效果破坏」的效果被战斗破坏、被规则破坏 -/
theorem Monster.fires_destroyed_no (m : Monster) (side : Side) (t : TrigAbility) (e f : Bool) (g : Gone)
    (ht : m.spec.trigger = some t) (hw : t.when = .destroyed e f)
    (hg : (if e then g == .effect else g != .released && g != .material && g != .sent) = false) :
    m.fires side (.toGrave g) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn, hg]

/-- **被卡的效果破坏**：效果破坏场上的怪兽（`State.dropMonsters`，不是除外）的话，被破坏的每只怪兽按离场的原因
（`Monster.gone true`：没有记着战斗、规则的话是被卡的效果破坏）诱发的效果都排进待处理的队列 -/
theorem State.dropMonsters_fires (s : State) (side : Side) (pred : Monster → Bool) {m : Monster} {p : Pend}
    (hm : m ∈ (s.player side).monsters) (hpred : pred m = true) (hp : p ∈ m.fires side (.toGrave (m.gone true))) :
    p ∈ (s.dropMonsters side pred false).pending := by
  simp only [State.dropMonsters, State.toGrave, State.addPending, Bool.false_eq_true, ↓reduceIte, mem_segoc,
    List.mem_append, List.mem_flatMap, List.mem_filter]
  right
  refine ⟨m, ⟨?_, hpred⟩, hp⟩
  cases side <;> simpa [State.modifyPlayer, State.player] using hm

/-! ## 这张卡被破坏送去墓地时（不限场上）：召唤被无效 -/

/-- **召唤被无效、被破坏送去墓地**（`TrigEvent.negated`）：不看位置的「这张卡被破坏送去墓地时」（`f` 为假：小角龙、
死之花、薰风松鼠、重装机甲 装甲车龙）诱发，「场上的这张卡」（`f` 为真：杀人马铃薯、水精鳞-深渊琳德）不诱发。
召唤无效的都是卡的效果，「被卡的效果破坏」（`e` 为真）也诱发 -/
theorem TrigWhen.destroyed_firesOn_negated (e f : Bool) : (TrigWhen.destroyed e f).firesOn .negated = !f := rfl

/-- **召唤被无效时只有不看位置的「被破坏送去墓地时」诱发**：「从场上送去墓地时」「被战斗破坏送去墓地时」
「召唤成功时」……都不诱发 -/
theorem TrigWhen.firesOn_negated (w : TrigWhen) : w.firesOn .negated = true ↔ ∃ e, w = .destroyed e false := by
  cases w <;> simp [TrigWhen.firesOn]

/-- **召唤被无效时诱发的效果**：时点是不看位置的「被破坏送去墓地时」的话诱发，
由持有者在墓地里发动（不记着怪兽），不算通常召唤成功时诱发的。和从场上送去墓地时不同，灵摆怪兽也诱发（召唤被无效的
灵摆怪兽送去墓地，不加入额外卡组） -/
theorem Monster.fires_negated_eq (m : Monster) (side : Side) (t : TrigAbility) (e : Bool)
    (ht : m.spec.trigger = some t) (hw : t.when = .destroyed e false) :
    m.fires side .negated =
      [{ who := if m.foreign then side.other else side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := none, onSummon := false, cond := t.cond }] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn, TrigEvent.isToGrave]

/-- **别的怪兽召唤被无效时什么都不诱发**：没有诱发效果，或者诱发的时点不是不看位置的「被破坏送去墓地时」 -/
theorem Monster.fires_negated_nil (m : Monster) (side : Side)
    (h : ∀ t, m.spec.trigger = some t → ∀ e, t.when ≠ .destroyed e false) : m.fires side .negated = [] := by
  unfold Monster.fires
  split
  · rename_i t ht
    have hf : t.when.firesOn .negated = false := by
      cases hw : t.when.firesOn .negated
      · rfl
      · obtain ⟨e, he⟩ := (TrigWhen.firesOn_negated _).1 hw
        exact absurd he (h t ht e)
    simp [hf]
  · rfl

/-- **召唤被无效、被破坏的怪兽的「这张卡被破坏送去墓地时」**：神之宣告、升天之角笛无效的通常召唤、特殊召唤的怪兽
（不是反转召唤）诱发的效果排进待处理的队列 -/
theorem State.negateSummon_fires {s : State} {who : Side} {ids : List Nat} {f : MonsterFilter} {m : Monster}
    {p : Pend} (hm : m ∈ s.me.monsters) (hit : (ids.contains m.id && f.matches who .mine m) = true)
    (hp : p ∈ m.fires .mine .negated) : p ∈ (s.negateSummon who ids false f .destroy).pending :=
  (State.negateSummon_pending s who ids f .destroy p (Monster.fires_spellFx hp)).2 (Or.inr ⟨rfl, m, hm, hit, hp⟩)

/-- **除外、回到手卡的话什么都不诱发**：混沌落穴除外的、反冲弹回手卡的怪兽没有被破坏 -/
theorem State.negateSummon_pending_of_ne (s : State) (who : Side) (ids : List Nat) (f : MonsterFilter) (fate : Fate)
    (hf : fate ≠ .destroy) (p : Pend) (hp : p.spellFx = false) :
    p ∈ (s.negateSummon who ids false f fate).pending ↔ p ∈ s.pending := by
  rw [State.negateSummon_pending _ _ _ _ _ _ hp]
  simp [hf]

/-! ## 战斗破坏对方怪兽时：按被破坏的怪兽的数值给与伤害、回复基本分 -/

/-- **给与被破坏的怪兽的数值的伤害**（元素英雄 火焰翼侠、炎狱龙人、强劲战士、KA-2 死亡钳）：诱发时按被破坏的怪兽算好，
变成给与对方这个数值的伤害 -/
theorem TrigEffect.withFoe_damage (foe : Monster) (st : FoeStat) :
    (TrigEffect.foe st false).withFoe foe = .damage (st.of foe) 0 := rfl

/-- **回复被破坏的怪兽的数值的基本分**（守护天使 贞德、王家骑士、元素英雄 蒸汽医治者） -/
theorem TrigEffect.withFoe_gain (foe : Monster) (st : FoeStat) :
    (TrigEffect.foe st true).withFoe foe = .gainLP (st.of foe) := rfl

/-- 别的效果不按被破坏的怪兽改变（死魔袋獾的检索、长毛兽化石的 500 伤害） -/
theorem TrigEffect.withFoe_other (foe : Monster) (e : TrigEffect) (h : ∀ st g, e ≠ .foe st g) :
    e.withFoe foe = e := by
  cases e <;> first | rfl | exact absurd rfl (h _ _)

/-- 按被破坏的怪兽算好的效果只改变效果：发动的一方、卡名、是不是选发效果……都不变 -/
theorem Pend.withFoe_eq (foe : Monster) (p : Pend) :
    p.withFoe foe = { p with effect := p.effect.withFoe foe } := rfl

/-- **用的是卡上写的数值**：被破坏的怪兽已经不在场上，突进、弱体化之假面这样到回合结束的攻击力、守备力的变化，
表示形式都不算（ygopro 的 `GetBaseAttack`；墓地里的卡的 `GetAttack`、`GetDefense`、`GetLevel` 也是这样） -/
theorem FoeStat.of_temp (st : FoeStat) (m : Monster) (a b c d : Nat) (p : Position) :
    st.of { m with atkBonus := a, atkLoss := b, defBonus := c, defLoss := d, pos := p } = st.of m := by
  cases st <;> rfl

/-- 原本攻击力的一半：小数舍去（ygopro 的 `math.floor(atk/2)`） -/
theorem FoeStat.of_half (m : Monster) : (FoeStat.atk true).of m = m.spec.atk / 2 := rfl

/-- **按等级算的伤害**（炎狱龙人、KA-2 死亡钳）：超量、连接怪兽没有等级（`level` 是 0），伤害是 0 -/
theorem FoeStat.of_level_zero (n : Nat) (m : Monster) (h : m.spec.level = 0) : (FoeStat.level n).of m = 0 := by
  simp [FoeStat.of, h]

/-- **战斗破坏对方怪兽时诱发的效果**：攻击的怪兽 `a` 战斗破坏了攻击表示的 `d`、自己还在场上的话（见 `State.fight_destroys`），
它的「给与被破坏的怪兽的攻击力的伤害」的效果按 `d` 算好排进待处理的队列 -/
theorem State.fight_destroys_foe (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hlt : s.atkOf .opp d < s.battleAtk b a) (hk : s.battleKills .opp d.id (s.battleAtk b a) = true)
    (ha : s.me.monster? a.id = some a) (hw : a.fires .mine (.battleDamage false) = []) {p : Pend}
    (hp : p ∈ a.fires .mine (.destroysByBattle d.goesToGrave)) : p.withFoe d ∈ (s.fight b a d).pending := by
  rw [State.fight_destroys s b a d hpos hlt hk ha hw, mem_segoc]
  exact List.mem_append_right _ (List.mem_map_of_mem hp)

/-! ## 被对方的攻击破坏时、墓地里卡名不同的怪兽、连击 -/

/-- **「对方怪兽的攻击让这张卡被战斗破坏时」**（魔装战士 火鸟、朱雀召唤士）：模型里只有回合玩家（自己）攻击，
所以条件就是发动的一方是对方（这张卡的持有者不是回合玩家）；自己的怪兽攻击、被反击破坏的话不成立 -/
theorem State.trigCond_attacked (s : State) (who : Side) : s.trigCond who .attacked = true ↔ who = .opp := by
  cases who <;> simp [State.trigCond]

/-- **「自己墓地有 `n` 种以上卡名不同的……」**（熔岩焚烧者、熔岩风神翼龙）：数的是自己墓地里满足条件的卡的卡名有几种，
同名的卡只算 1 种 -/
theorem State.procCond_grave (s : State) (f : CardFilter) (n : Nat) :
    s.procCond (.grave f n) = true ↔ n ≤ ((s.me.grave.filter (f.matches ·.lying)).map (·.name)).eraseDups.length := by
  simp [State.procCond]

/-- **「连击」怪兽这回合能攻击几次**（连击战士、连击大师）：记下了 2 环以上的连锁的话 2 次，没有的话 1 次 -/
theorem Monster.maxAttacks_combo (m : Monster) (hc : m.spec.combo = true) :
    m.maxAttacks = if m.comboed then 2 else 1 := by
  cases h : m.comboed <;> simp [Monster.maxAttacks, MonsterSpec.maxAttacks, hc, h]

/-- 不是「连击」怪兽的话和以前一样：攻击两次的怪兽 2 次，别的 1 次 -/
theorem Monster.maxAttacks_not_combo (m : Monster) (hc : m.spec.combo = false) :
    m.maxAttacks = m.spec.maxAttacks := by
  simp [Monster.maxAttacks, hc]

/-- **效果无效的话只能攻击 1 次**：「连击」怪兽记下了连锁也一样（ygopro 里 `EFFECT_EXTRA_ATTACK` 被无效） -/
theorem Monster.negate_maxAttacks (m : Monster) : m.negate.maxAttacks = 1 := by
  simp [Monster.negate, Monster.maxAttacks, MonsterSpec.maxAttacks, MonsterSpec.strip]

/-- 变成里侧表示的话记下的连锁消失（ygopro 的 `RESET_TURN_SET`） -/
theorem Monster.turnSet_comboed (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.comboed = false := by
  simp [Monster.turnSet, hf, hc]

/-- 不是自己的主要阶段 1，或者连锁不到 2 环的话什么也不记 -/
theorem State.markCombo_of_not (s : State) (h : s.phase ≠ .main1 ∨ s.chain.length < 2) : s.markCombo = s := by
  unfold State.markCombo
  rcases h with h | h
  · simp [h]
  · simp [show ¬ 2 ≤ s.chain.length by omega]

/-- **2 环以上的连锁开始结算时记下「连击」怪兽**：自己的主要阶段 1、不在召唤之际的窗口里的话，自己场上表侧表示的
「连击」怪兽都记下，别的怪兽、对方的场上不变 -/
theorem State.markCombo_eq_map (s : State) (hp : s.phase = .main1) (hc : 2 ≤ s.chain.length)
    (hw : ∀ ids k l f, s.window ≠ some (.summoning ids k l f)) :
    s.markCombo.me.monsters = s.me.monsters.map (fun m =>
      if m.spec.combo && m.faceUp then { m with comboed := true } else m) ∧ s.markCombo.opp = s.opp := by
  unfold State.markCombo
  simp only [hp, hc, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
  refine ⟨?_, rfl⟩
  show List.map _ s.me.monsters = _
  apply List.map_congr_left
  intro m _
  rcases hwin : s.window with _ | e
  · by_cases h : (m.spec.combo && m.faceUp) = true <;> simp [h]
  · cases e
    case summoning ids k l f => exact absurd hwin (hw ids k l f)
    all_goals by_cases h : (m.spec.combo && m.faceUp) = true <;> simp [h]

/-- 宣言攻击的怪兽这回合的攻击次数还没用完（`State.maxAttacks`：被给了攻击 2 次的话 2 次） -/
theorem State.attack_lt {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    ∃ a, s.me.monsters[i]? = some a ∧ a.attacks < s.maxAttacks a := by
  unfold State.attack at h
  split at h
  · split at h
    · rename_i a ha
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hok
        exact ⟨a, ha, hok.1.2⟩
      · contradiction
    · contradiction
  · contradiction

/-- **没有记下 2 环以上的连锁的「连击」怪兽只能攻击 1 次**（别的卡没有给它攻击 2 次的话：`State.maxAttacks_of`） -/
theorem State.attack_combo_once (s : State) (i : Nat) (t : Option Nat) (a : Monster)
    (ha : s.me.monsters[i]? = some a) (hc : a.spec.combo = true) (hm : a.comboed = false) (h1 : 1 ≤ a.attacks)
    (ht : (a.twice || s.auraTwice a || a.spec.twiceWith.any s.environment) = false) :
    s.attack i t = none := by
  cases h : s.attack i t with
  | none => rfl
  | some x =>
    obtain ⟨b, hb, hlt⟩ := State.attack_lt h
    rw [ha] at hb
    cases hb
    simp only [State.maxAttacks, ht, Bool.false_eq_true, ↓reduceIte, Monster.maxAttacks_combo a hc, hm] at hlt
    simp at hlt
    omega

/-! ## 不能选择为攻击对象 -/

/-- **不能选择为攻击对象的怪兽不能被攻击**：对方场上的怪兽 `d` 被那一方场上的怪兽的「对方不能选择……作为攻击对象」
（`MonsterSpec.screen`，`State.screened`）保护着的话，以它为攻击对象的宣言不合法（攻击怪兽不受那张卡的影响的话不算，
`State.deaf`） -/
theorem State.attack_screened (s : State) (i j : Nat) (d : Monster) (hd : s.opp.monsters[j]? = some d)
    (h : ∀ a, s.me.monsters[i]? = some a → s.screened .opp d (s.deaf .mine a) = true) : s.attack i (some j) = none := by
  unfold State.attack
  split
  · split
    · rename_i a ha
      split
      · simp [hd, h a ha]
      · rfl
    · rfl
  · rfl

/-- **被保护的怪兽也算场上的怪兽**：对方场上的怪兽都不能被选择为攻击对象、攻击的怪兽又不能直接攻击的话
（`State.canDirect`：对方场上有怪兽时就看这只怪兽的效果），它不能宣言攻击（ygopro 的 `field::get_attack_target`：
这些怪兽还是算在 `mcount` 里） -/
theorem State.attack_all_screened (s : State) (i : Nat) (t : Option Nat) (a : Monster)
    (ha : s.me.monsters[i]? = some a) (hd : s.canDirect a = false)
    (hall : ∀ a, s.me.monsters[i]? = some a → ∀ d ∈ s.opp.monsters, s.screened .opp d (s.deaf .mine a) = true) :
    s.attack i t = none := by
  cases t with
  | none => simp [State.attack, ha, hd]
  | some j =>
    cases hj : s.opp.monsters[j]? with
    | none => simp [State.attack, hj, ha]
    | some d => exact State.attack_screened s i j d hj fun a ha => hall a ha d (List.mem_of_getElem? hj)

/-- 「对方不能选择这张卡以外的满足 `f` 的怪兽作为攻击对象」（`Screen.others`）：表侧表示的 `c` 保护同一方场上满足 `f`
的其他怪兽（攻击怪兽不受 `c` 的影响的话除外：`z`） -/
theorem State.screened_of_others (s : State) (side : Side) (c m : Monster) (f : MonsterFilter)
    (hc : c ∈ (s.player side).monsters) (hu : c.faceUp = true) (hs : c.spec.screen = some (.others f))
    (hne : c.id ≠ m.id) (hf : f.matches side side m = true) {z : List Nat} (hz : c.id ∉ z) :
    s.screened side m z = true := by
  simp only [State.screened, List.any_eq_true]
  exact ⟨c, hc, by simp [Monster.screens, hu, hs, hne, hf, hz]⟩

/-- `Screen.others` 不保护它自己 -/
theorem Monster.screens_others_self (c : Monster) (who : Side) (ms : List Monster) (f : MonsterFilter)
    (hs : c.spec.screen = some (.others f)) : c.screens who ms c = false := by
  simp [Monster.screens, hs]

/-- 「自己场上有这张卡以外的满足 `f` 的怪兽存在的场合，对方不能选择这张卡作为攻击对象」（`Screen.self`）：
那一方场上有满足 `f` 的其他怪兽 `x` 的话，表侧表示的 `c` 不能被选择为攻击对象（这是 `c` 自己的性质，攻击怪兽不受影响也
一样） -/
theorem State.screened_of_self (s : State) (side : Side) (c x : Monster) (f : MonsterFilter)
    (hc : c ∈ (s.player side).monsters) (hx : x ∈ (s.player side).monsters) (hu : c.faceUp = true)
    (hs : c.spec.screen = some (.self f)) (hne : x.id ≠ c.id) (hf : f.matches side side x = true) :
    ∀ z, s.screened side c z = true := by
  intro z
  simp only [State.screened, List.any_eq_true]
  refine ⟨c, hc, ?_⟩
  simp only [Monster.screens, hu, hs, Bool.true_and, beq_self_eq_true, Bool.true_or, Bool.and_true, List.any_eq_true,
    Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨x, hx, hne, hf⟩

/-- `Screen.self` 只保护它自己 -/
theorem Monster.screens_self_other (c m : Monster) (who : Side) (ms : List Monster) (f : MonsterFilter)
    (hs : c.spec.screen = some (.self f)) (hne : c.id ≠ m.id) : c.screens who ms m = false := by
  simp [Monster.screens, hs, hne]

/-- 里侧表示的怪兽的「不能选择为攻击对象」不适用 -/
theorem Monster.screens_faceDown (c m : Monster) (who : Side) (ms : List Monster) (h : c.faceUp = false) :
    c.screens who ms m = false := by
  simp [Monster.screens, h]

/-- **效果无效的怪兽不保护怪兽**：`Monster.negate` 去掉了 `screen`（禁忌的圣杯） -/
theorem Monster.screens_negate (c m : Monster) (who : Side) (ms : List Monster) :
    c.negate.screens who ms m = false := by
  simp [Monster.screens, Monster.negate, MonsterSpec.strip]

/-! ## 有条件的直接攻击 -/

/-- 对方场上没有怪兽的话，不是「不能直接攻击」的怪兽都能直接攻击 -/
theorem State.canDirect_of_empty (s : State) (a : Monster) (hl : a.limit ≠ .noDirect) (hb : a.directBarred = false)
    (h : s.opp.monsters = []) : s.canDirect a = true := by
  simp [State.canDirect, h, hl, hb]

/-- **「……的场合，这张卡可以直接攻击」**：条件满足的话能直接攻击，对方场上有怪兽也可以 -/
theorem State.canDirect_of_cond (s : State) (a : Monster) (c : DirectCond) (hl : a.limit ≠ .noDirect)
    (hb : a.directBarred = false) (hc : a.spec.directIf = some c) (h : s.directCond a c = true) :
    s.canDirect a = true := by
  simp [State.canDirect, hc, h, hl, hb]

/-- 装备卡的「可以直接攻击」只看装备的是哪只怪兽（编号）、它受不受这张装备卡的影响（`State.deaf`），怪兽的效果被无效也
不变 -/
theorem State.auraDirect_negate (s : State) (a : Monster) (hz : s.deaf .mine a.negate = s.deaf .mine a) :
    s.auraDirect a.negate = s.auraDirect a := by
  simp only [State.auraDirect, hz]
  rfl

/-- 对方场上有怪兽、`a` 又没有「这张卡可以直接攻击」、也没有装备着可以直接攻击的卡、这回合别的卡也没有让它可以直接攻击
（`Monster.direct`）的话，能不能直接攻击只看条件 -/
theorem State.canDirect_eq_cond (s : State) (a : Monster) (hl : a.limit ≠ .noDirect) (hb : a.directBarred = false)
    (hne : s.opp.monsters ≠ []) (hd : a.spec.directAttack = false) (hq : s.auraDirect a = false)
    (hu : a.direct = false) :
    s.canDirect a = a.spec.directIf.any (s.directCond a) := by
  cases h : s.opp.monsters with
  | nil => exact absurd h hne
  | cons _ _ => simp [State.canDirect, h, hd, hq, hl, hb, hu]

/-- **效果无效的怪兽**：对方场上有怪兽的话不能直接攻击（`Monster.negate` 去掉了 `directAttack` 和 `directIf`；
装备着可以直接攻击的卡的话还能，见 `State.canDirect_negate_aura`；别的卡的效果给的 `Monster.direct` 也还能） -/
theorem State.canDirect_negate (s : State) (a : Monster) (hne : s.opp.monsters ≠ [])
    (hq : s.auraDirect a.negate = false) (hu : a.direct = false) : s.canDirect a.negate = false := by
  cases h : s.opp.monsters with
  | nil => exact absurd h hne
  | cons _ _ =>
    simp only [State.canDirect, hq, h]
    simp [Monster.negate, MonsterSpec.strip, hu]

/-- **宣言攻击**：不能直接攻击的怪兽不能宣言直接攻击 -/
theorem State.attack_direct_none (s : State) (i : Nat) (a : Monster) (ha : s.me.monsters[i]? = some a)
    (hd : s.canDirect a = false) : s.attack i none = none := by
  simp [State.attack, ha, hd]

/-- **攻击中止**：直接攻击的话，战斗步骤结束时还要能直接攻击（对方场上出现了怪兽、条件不满足了的话这次攻击结束；
ygopro 的 `confirm_attack_target` 也重新算 `direct_attackable`） -/
theorem State.attackValid_direct (s : State) (b : Attack) (a : Monster) (ha : s.me.monster? b.attacker = some a)
    (ht : b.target = none) (hs : b.stopped = false) :
    s.attackValid b = (a.pos == .attack && s.canDirect a) := by
  simp [State.attackValid, ha, ht, hs]

/-- 暗影杀手：对方场上的怪兽都是守备表示（里侧守备表示也算）就满足 -/
theorem State.directCond_foeDefense (s : State) (a : Monster) :
    s.directCond a (.foeDefense false) = s.opp.monsters.all fun m => m.pos != .attack := by
  simp [State.directCond]

/-- 火箭弹跳手、暗黑恐兽（「对方场上只有守备表示的怪兽」）、钢钻龙：对方的魔法与陷阱区有卡的话不满足 -/
theorem State.directCond_spellTraps (s : State) (a : Monster) (n : Nat) (h : s.opp.spellTraps ≠ []) :
    s.directCond a (.foeDefense true) = false ∧ s.directCond a (.foeStrong n) = false := by
  cases hs : s.opp.spellTraps with
  | nil => exact absurd hs h
  | cons _ _ => simp [State.directCond, hs]

/-- 钢钻龙、电子化芭蕾裙：对方场上有里侧表示的怪兽的话不满足 -/
theorem State.directCond_faceDown (s : State) (a m : Monster) (n : Nat) (hm : m ∈ s.opp.monsters)
    (hd : m.faceUp = false) : s.directCond a (.foeStrong n) = false ∧ s.directCond a .foeHigher = false := by
  constructor
  · cases h : s.directCond a (.foeStrong n) with
    | false => rfl
    | true =>
      simp only [State.directCond, Bool.and_eq_true, List.all_eq_true] at h
      simpa [hd] using h.2 m hm
  · cases h : s.directCond a .foeHigher with
    | false => rfl
    | true =>
      simp only [State.directCond, List.all_eq_true] at h
      simpa [hd] using h m hm

/-- 电子化芭蕾裙：对方场上有攻击力不比这张卡高的怪兽的话不满足 -/
theorem State.directCond_foeHigher (s : State) (a m : Monster) (hm : m ∈ s.opp.monsters)
    (hle : s.atkOf .opp m ≤ s.atkOf .mine a) : s.directCond a .foeHigher = false := by
  cases h : s.directCond a .foeHigher with
  | false => rfl
  | true =>
    simp only [State.directCond, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd (h m hm).2 (Nat.not_lt.mpr hle)

/-- 冰结界的水影：自己场上有表侧表示的超量怪兽、连接怪兽（没有等级）或者 `n` 星以上的怪兽的话不满足 -/
theorem State.directCond_ownLevel (s : State) (a m : Monster) (n : Nat) (hm : m ∈ s.me.monsters)
    (hu : m.faceUp = true) (hl : m.spec.hasLevel = false ∨ n < m.level) :
    s.directCond a (.ownLevel n) = false := by
  cases h : s.directCond a (.ownLevel n) with
  | false => rfl
  | true =>
    simp only [State.directCond, List.all_eq_true] at h
    have := h m hm
    rcases hl with hl | hl
    · simp [hu, hl] at this
    · simp only [hu, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
      exact absurd this.2 (Nat.not_le.mpr hl)

/-- 永火弓手：自己没有手卡就满足 -/
theorem State.directCond_noHand (s : State) (a : Monster) : s.directCond a .noHand = s.me.hand.isEmpty := rfl

/-- 元素英雄 水手侠：自己的魔法与陷阱区有盖放的、不是场地魔法的卡才满足 -/
theorem State.directCond_ownSet (s : State) (a : Monster) :
    s.directCond a .ownSet = true ↔ ∃ c ∈ s.me.spellTraps, c.faceUp = false ∧ c.card.kind.isField = false := by
  simp [State.directCond]

/-! ## 攻击的限制 -/

/-- **古代的机械巨人**：`who` 一方的对方场上表侧表示的、有「这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡
不能发动」的怪兽是最后宣言攻击的怪兽的话，`who` 不能发动魔法·陷阱卡 -/
theorem State.stLock_iff (s : State) (who : Side) :
    s.stLock who = true ↔ ∃ m ∈ (s.player who.other).monsters,
      m.faceUp = true ∧ m.spec.noSTOnAttack = true ∧ s.lastAttacker = some m.id := by
  simp [State.stLock, and_assoc]

/-- 这时魔法卡（从手卡、魔法与陷阱区）都不能发动 -/
theorem State.stLock_spell (s : State) (who : Side) (fromHand : Bool) (t : SpellType) (e : Effect) (c : Cost)
    (au : List Aura) (h : s.stLock who = true) : s.timingOk who fromHand (.spell t e c au) = false := by
  simp [State.timingOk, h]

/-- 陷阱卡也不能发动 -/
theorem State.stLock_trap (s : State) (who : Side) (fromHand : Bool) (k : CardKind) (hk : k.isTrap = true)
    (h : s.stLock who = true) : s.timingOk who fromHand k = false := by
  cases k <;> simp_all [CardKind.isTrap, State.timingOk]

/-- 怪兽的效果（手坑）不受限制：`State.lastAttacker` 是什么都一样（时点要看这次伤害计算的伤害（`Trigger.hurt`）的
手坑没有；那要算一遍伤害计算，这里不展开） -/
theorem State.timingOk_monster_lastAttacker (s : State) (who : Side) (fromHand : Bool) (spec : MonsterSpec)
    (x : Option Nat) (h : ∀ n e, spec.handTrap ≠ some (.hurt n, e)) :
    { s with lastAttacker := x }.timingOk who fromHand (.monster spec) =
      s.timingOk who fromHand (.monster spec) := by
  simp only [State.timingOk]
  cases hs : spec.handTrap with
  | none => rfl
  | some p =>
    obtain ⟨tr, e⟩ := p
    cases tr <;> first | rfl | exact absurd hs (h _ _)

/-- 战斗阶段以外（还没有宣言过攻击、战斗阶段结束了）没有这个限制 -/
theorem State.stLock_none (s : State) (who : Side) (h : s.lastAttacker = none) : s.stLock who = false := by
  simp [State.stLock, h]

/-- 效果被无效的古代的机械巨人没有这个限制（`MonsterSpec.strip` 去掉了 `noSTOnAttack`） -/
theorem Monster.negate_noSTOnAttack (m : Monster) : m.negate.spec.noSTOnAttack = false := rfl

/-- **宣言攻击**：记下最后宣言攻击的怪兽（ygopro 的 `core.attacker`），之后到下一次攻击宣言或者战斗阶段结束都是它 -/
theorem State.attack_lastAttacker {s s' : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some s') :
    ∃ a, s.me.monsters[i]? = some a ∧ s'.lastAttacker = some a.id := by
  unfold State.attack at h
  split at h
  · cases ha : s.me.monsters[i]? with
    | none => simp [ha] at h
    | some a =>
      rw [ha] at h
      simp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨a, rfl, rfl⟩
        · contradiction
      · contradiction
  · contradiction

/-- 战斗阶段结束时清空 -/
theorem State.endBattlePhase_lastAttacker (s : State) : s.endBattlePhase.lastAttacker = none := rfl

/-- **过迟的兽人**：这回合通常召唤成功的话不能宣言攻击 -/
theorem State.attackBlocked_late (s : State) (side : Side) (m : Monster) (hl : m.spec.lateAttack = true)
    (hn : m.normalUp = true) : s.attackBlocked side m = true := by
  simp [State.attackBlocked, hl, hn]

/-- 盖放、特殊召唤的（没有通常召唤），或者效果被无效了的话，只看别的卡的限制 -/
theorem State.attackBlocked_not_late (s : State) (side : Side) (m : Monster)
    (h : m.spec.lateAttack = false ∨ m.normalUp = false) :
    s.attackBlocked side m =
      (s.auraBlocked side m || s.monsterBlocked side m || (s.player side).attackOnly.any (· != m.id) ||
        m.limit == .noAttack) := by
  rcases h with h | h <;> simp [State.attackBlocked, h]

/-- 效果被无效的怪兽没有 `lateAttack`（`MonsterSpec.strip`） -/
theorem Monster.negate_lateAttack (m : Monster) : m.negate.spec.lateAttack = false := rfl

/-- **巨角猛犸**：场上表侧表示的怪兽的「……的怪兽不能攻击」条件满足的话不能宣言攻击（不受那只怪兽的影响的除外） -/
theorem State.monsterBlocked_of (s : State) (side who : Side) (m c : Monster) (f : MonsterFilter)
    (hc : c ∈ (s.player who).monsters) (hu : c.faceUp = true) (hf : c.spec.lockAttack = some f)
    (hm : f.matches who side m = true) (hr : f.fresh = false ∨ m.fresh = true) (hz : c.id ∉ s.deaf side m) :
    s.monsterBlocked side m = true := by
  simp only [State.monsterBlocked, List.any_eq_true]
  refine ⟨who, by cases who <;> simp, c, hc, ?_⟩
  rcases hr with hr | hr <;> simp [hu, hf, hm, hr, hz]

/-- 「这回合召唤的」限制（巨角猛犸）只对这回合召唤、盖放、反转召唤、特殊召唤的怪兽（`Monster.fresh`）：
场上的怪兽的限制都是这种的话，别的怪兽不受限制 -/
theorem State.monsterBlocked_not_fresh (s : State) (side : Side) (m : Monster) (hm : m.fresh = false)
    (hl : ∀ who, ∀ c ∈ (s.player who).monsters, ∀ f, c.spec.lockAttack = some f → f.fresh = true) :
    s.monsterBlocked side m = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [State.monsterBlocked, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨w, -, c, hc, ⟨-, h⟩, -⟩ := h
  cases hf : c.spec.lockAttack with
  | none => simp [hf] at h
  | some f => simp [hf, hl w c hc f hf, hm] at h

/-- 怨灵的湿地带也一样：魔法与陷阱区的「不能宣言攻击」都只限这回合召唤的怪兽（不是装备卡）、没有束缚的卡、没有魔钟洞的话，
别的怪兽不受限制 -/
theorem State.auraBlocked_not_fresh (s : State) (side : Side) (m : Monster) (hm : m.fresh = false)
    (ha : ∀ who, ∀ c ∈ (s.player who).spellTraps, ∀ x ∈ c.card.kind.auras,
      (∀ f, x = .noAttack f → f.fresh = true ∧ c.attached = none) ∧ (∀ k, x ≠ .bind k) ∧ x ≠ .moreNoAttack) :
    s.auraBlocked side m = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [State.auraBlocked, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨w, -, c, hc, ⟨-, x, hx, h⟩, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := ha w c hc x hx
  cases x with
  | noAttack f => simp [(h1 f rfl).1, (h1 f rfl).2, hm] at h
  | bind k => exact absurd rfl (h2 k)
  | moreNoAttack => exact absurd rfl h3
  | calm => simp at h
  | stats => simp at h
  | negateTraps => simp at h
  | direct => simp at h
  | battleProof => simp at h
  | per => simp at h
  | ward => simp at h
  | twice => simp at h
  | clash => simp at h
  | flux => simp at h
  | exempt => simp at h
  | oneTribute => simp at h
  | gag => simp at h

/-- **反转召唤**算「这回合召唤的」；手动从守备表示变成攻击表示的不算 -/
theorem Monster.flipped_fresh (m : Monster) (h : m.pos = .faceDown) : m.flipped.fresh = true := by
  simp [Monster.flipped, Monster.fresh, h]

theorem Monster.flipped_flipUp (m : Monster) (h : m.pos ≠ .faceDown) : m.flipped.flipUp = m.flipUp := by
  simp [Monster.flipped, h]

/-! ## 装备魔法：不能攻击、直接攻击、不会被战斗破坏、按张数上升 -/

/-- **麻痹药、诅咒之面具**：表侧表示的装备卡的「不能攻击」（`Aura.noAttack`）让装备的怪兽不能宣言攻击
（装备卡在哪一方都一样） -/
theorem State.auraBlocked_attached (s : State) (side who : Side) (m : Monster) (c : SetCard) (f : MonsterFilter)
    (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : c.attached = some m.id) (hf : Aura.noAttack f ∈ c.card.kind.auras) (hz : c.id ∉ s.deaf side m) :
    s.auraBlocked side m = true := by
  simp only [State.auraBlocked, List.any_eq_true]
  refine ⟨who, by cases who <;> simp, c, hc, ?_⟩
  simp only [hu, ho, Bool.not_false, Bool.true_and, Bool.and_eq_true, List.any_eq_true]
  exact ⟨⟨_, hf, by simp [ha]⟩, by simpa using hz⟩

/-- 装备卡的「不能攻击」只对装备的怪兽：魔法与陷阱区的「不能宣言攻击」都是装备着别的怪兽的装备卡、
也没有束缚 `m` 的卡、没有魔钟洞的话，`m` 不受限制 -/
theorem State.auraBlocked_other (s : State) (side : Side) (m : Monster)
    (ha : ∀ who, ∀ c ∈ (s.player who).spellTraps, ∀ x ∈ c.card.kind.auras,
      (∀ f, x = .noAttack f → ∃ id, c.attached = some id ∧ id ≠ m.id) ∧ (∀ k, x = .bind k → c.attached ≠ some m.id) ∧
        x ≠ .moreNoAttack) :
    s.auraBlocked side m = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [State.auraBlocked, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨w, -, c, hc, ⟨-, x, hx, h⟩, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := ha w c hc x hx
  cases x with
  | moreNoAttack => exact absurd rfl h3
  | noAttack f =>
    obtain ⟨id, hid, hne⟩ := h1 f rfl
    simp [hid, hne] at h
  | bind k => exact h2 k rfl (by simpa using h)
  | calm => simp at h
  | stats => simp at h
  | negateTraps => simp at h
  | direct => simp at h
  | battleProof => simp at h
  | per => simp at h
  | ward => simp at h
  | twice => simp at h
  | clash => simp at h
  | flux => simp at h
  | exempt => simp at h
  | oneTribute => simp at h
  | gag => simp at h

/-- 「不能攻击」的装备卡装备着的怪兽不能宣言攻击（`State.attackBlocked`） -/
theorem State.attackBlocked_attached (s : State) (side who : Side) (m : Monster) (c : SetCard) (f : MonsterFilter)
    (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : c.attached = some m.id) (hf : Aura.noAttack f ∈ c.card.kind.auras) (hz : c.id ∉ s.deaf side m) :
    s.attackBlocked side m = true := by
  simp [State.attackBlocked, State.auraBlocked_attached s side who m c f hc hu ho ha hf hz]

/-- **流星弓-烈焰、光学迷彩铠甲**：自己的魔法与陷阱区的表侧表示的装备卡有「可以直接攻击」的话，装备的怪兽算 -/
theorem State.auraDirect_of (s : State) (a : Monster) (c : SetCard) (hc : c ∈ s.me.spellTraps)
    (hu : c.faceUp = true) (ho : s.auraOff c = false) (ha : c.attached = some a.id)
    (hd : Aura.direct ∈ c.card.kind.auras) (hz : c.id ∉ s.deaf .mine a) : s.auraDirect a = true := by
  simp only [State.auraDirect, List.any_eq_true]
  exact ⟨c, hc, by simp [hu, ho, ha, hd, hz]⟩

/-- 对方的装备卡不算：自己的魔法与陷阱区没有装备着 `a` 的卡的话，`a` 不会因为装备卡能直接攻击
（ygopro 的条件：装备的怪兽的控制者是装备卡的控制者） -/
theorem State.auraDirect_none (s : State) (a : Monster) (h : ∀ c ∈ s.me.spellTraps, c.attached ≠ some a.id) :
    s.auraDirect a = false := by
  rw [Bool.eq_false_iff]
  intro hd
  simp only [State.auraDirect, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨c, hc, ⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩ := hd
  exact h c hc ha

/-- 装备着「可以直接攻击」的卡的怪兽，对方场上有怪兽也能直接攻击 -/
theorem State.canDirect_of_aura (s : State) (a : Monster) (hl : a.limit ≠ .noDirect) (hb : a.directBarred = false)
    (h : s.auraDirect a = true) : s.canDirect a = true := by
  simp [State.canDirect, h, hl, hb]

/-- 效果被无效的怪兽，装备着「可以直接攻击」的卡的话还能直接攻击（这是装备卡的效果） -/
theorem State.canDirect_negate_aura (s : State) (a : Monster) (hl : a.limit ≠ .noDirect)
    (h : s.auraDirect a.negate = true) : s.canDirect a.negate = true :=
  State.canDirect_of_aura s a.negate hl rfl h

/-- **雾化**：双方的魔法与陷阱区的表侧表示的装备卡有「不会被战斗破坏」的话，装备的怪兽算 -/
theorem State.auraShield_of (s : State) (side who : Side) (m : Monster) (c : SetCard)
    (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : c.attached = some m.id) (hp : Aura.battleProof ∈ c.card.kind.auras) (hz : c.id ∉ s.deaf side m) :
    s.auraShield side m = true := by
  simp only [State.auraShield, List.any_eq_true]
  exact ⟨who, by cases who <;> simp, c, hc, by simp [hu, ho, ha, hp, hz]⟩

/-- 装备着「不会被战斗破坏」的卡的怪兽不会被战斗破坏，不用掉「每回合 n 次」的次数 -/
theorem State.battleGuard_auraShield (s : State) (side : Side) (m : Monster) (foe : Nat)
    (h : s.auraShield side m = true) : s.battleGuard side m foe = some false := by
  simp [State.battleGuard, State.shielded, h]

/-- 「每有 1 张……」的装备卡（上升的）：攻击力加上「这张卡的控制者看来的张数 × `n`」，`dfn` 的话守备力也是 -/
theorem Aura.perMods_up (s : State) (who : Side) (m : Monster) (p : StatPer) (hd : p.down = false) :
    (Aura.per p).perMods s who m =
      { atkUp := p.n * s.perCount who m p, defUp := if p.dfn then p.n * s.perCount who m p else 0 } := by
  simp [Aura.perMods, hd]

/-- 场上的怪兽都满足什么条件都没有的 `CardFilter` -/
theorem Monster.seen_matches (x : Monster) : ({} : CardFilter).matches x.seen = true := by
  have h1 : ∀ c : Card, c.isMonster = true → ({} : CardFilter).matches c = true := by
    intro c hc
    unfold CardFilter.matches
    cases hk : c.kind with
    | monster spec => simp [CardFilter.monsterOk]
    | spell _ _ _ _ => simp [Card.isMonster, hk] at hc
    | trap _ _ _ _ _ => simp [Card.isMonster, hk] at hc
  have h2 : (if x.asleep && x.faceUp then x.toCard.lying else x.toCard).isMonster = true := by
    split
    · cases hg : x.orig.gemini <;> simp [Card.lying, Monster.toCard, Card.isMonster, hg]
    · rfl
  unfold Monster.seen
  dsimp only
  split
  · exact h1 _ h2
  · refine h1 _ ?_
    generalize (if x.asleep && x.faceUp then x.toCard.lying else x.toCard) = c at h2
    cases hk : c.kind <;> simp_all [Card.atLevel, Card.isMonster]

/-- **团结之力**：数这张卡的控制者场上的表侧表示怪兽 -/
theorem State.perCount_myField (s : State) (who : Side) (m : Monster) (n : Nat) :
    s.perCount who m { f := {}, n, myField := true, dfn := true } =
      (s.player who).monsters.countP (·.faceUp) := by
  simp only [State.perCount, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Bool.or_false, Bool.false_and,
    Bool.not_false, Bool.and_true]
  apply List.countP_congr
  intro x _
  simp [Monster.seen_matches x]

/-- **魔导师之力**：数这张卡的控制者的魔法与陷阱区的全部的卡（盖放的、场地区域的、灵摆区域的也数：ygopro 的
`LOCATION_ONFIELD` 的 `TYPE_SPELL+TYPE_TRAP`），和连锁上那一方发动的卡 -/
theorem State.perCount_mySpellTraps_all (s : State) (who : Side) (m : Monster) (n : Nat) :
    s.perCount who m { f := { sort := .any }, n, mySpellTraps := true, dfn := true, faceDown := true } =
      (s.player who).spellTraps.length + (s.chainCards who).length := by
  simp only [State.perCount, ite_true, ite_false, Bool.false_eq_true, Nat.zero_add, Nat.add_zero, Bool.or_true,
    Bool.true_and, Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_and]
  rw [List.countP_eq_length.mpr fun c _ => CardFilter.any_matches c.card,
    List.countP_eq_length.mpr fun c _ => CardFilter.any_matches c]

/-- **麻痹药**：「机械族以外」（`MonsterFilter.notRaces`）：机械族的怪兽不满足 -/
theorem MonsterFilter.matches_notRaces {f : MonsterFilter} {who side : Side} {m : Monster}
    (h : m.spec.race ∈ f.notRaces) : f.matches who side m = false := by
  simp [MonsterFilter.matches, h]

/-- **电子护盾**：只限这些卡名（`MonsterFilter.names`）：别的卡名的怪兽不满足 -/
theorem MonsterFilter.matches_names {f : MonsterFilter} {who side : Side} {m : Monster}
    (hn : f.names ≠ []) (h : m.name ∉ f.names) : f.matches who side m = false := by
  simp [MonsterFilter.matches, hn, h]

/-- **「守备表示的怪兽」「攻击表示的怪兽」**（盾碎、白衣忍者、电子化体操员：`MonsterFilter.defense`）：
别的表示形式的怪兽不满足 -/
theorem MonsterFilter.matches_defense {f : MonsterFilter} {who side : Side} {m : Monster} {d : Bool}
    (hf : f.defense = some d) (h : (m.pos != .attack) = !d) : f.matches who side m = false := by
  cases d <;> simp_all [MonsterFilter.matches]

/-- **「融合怪兽」「仪式怪兽」「超量怪兽」**（融合体驱除装置、仪式降临封印之书、银河风暴：`MonsterFilter.type`）：
别的怪兽不满足 -/
theorem MonsterFilter.matches_type {f : MonsterFilter} {who side : Side} {m : Monster} {k : MonType}
    (hf : f.type = some k) (h : m.isType k = false) : f.matches who side m = false := by
  simp [MonsterFilter.matches, hf, h]

/-- **「没有超量素材的」**（银河风暴：`MonsterFilter.noMats`）：有超量素材的怪兽不满足 -/
theorem MonsterFilter.matches_noMats {f : MonsterFilter} {who side : Side} {m : Monster}
    (hf : f.noMats = true) (h : m.xyzMats ≠ []) : f.matches who side m = false := by
  simp [MonsterFilter.matches, hf, h]

/-- 没有表示形式、怪兽的种类的条件的话结算时不再看对象（雷击、地割这些以前的卡不变） -/
theorem MonsterFilter.stillOk_plain {f : MonsterFilter} (m : Monster) (hd : f.defense = none) (ht : f.type = none) :
    f.stillOk m = true := by
  simp [MonsterFilter.stillOk, hd, ht]

/-! ## 以墓地的复数的卡为对象除外（魂之解放、掘墓的食尸鬼、夜尽巫师、正义盟军 周期解读虫、魔弹-舞动之针） -/

/-- `Player.gravesOk` 的每个编号都是墓地里满足条件的卡 -/
theorem Player.gravesOk_spec {p : Player} {f : CardFilter} {is : List Nat} (h : p.gravesOk f is = true) :
    strictlyIncreasing is = true ∧ ∀ i ∈ is, ∃ c, p.grave[i]? = some c ∧ f.matches c.lying = true := by
  simp only [Player.gravesOk, Bool.and_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := List.all_eq_true.1 h.2 i hi
  cases hc : p.grave[i]? with
  | none => simp [hc] at this
  | some c => exact ⟨c, rfl, by simpa [hc] using this⟩

/-- **对象合法**（`Effect.banishGraves`）：合计 1 张到 `n` 张，编号从小到大（同一张卡不能选两次，只是顺序不同的选法只有
一种），都是墓地里满足条件的卡；连锁上记住每张卡的位置和卡本身 -/
theorem State.refFor_banishGraves_spec {s : State} {who : Side} {f : CardFilter} {n : Nat} {both : Bool}
    {is js : List Nat} {r : Option Ref} (h : s.refFor who (.banishGraves f n both) (some (.graves is js)) = some r) :
    r = some (.graves (s.me.graveRefs is) (s.opp.graveRefs js)) ∧ 0 < is.length + js.length ∧
      is.length + js.length ≤ n ∧ strictlyIncreasing is = true ∧ strictlyIncreasing js = true ∧
      (∀ i ∈ is, ∃ c, s.me.grave[i]? = some c ∧ f.matches c.lying = true) ∧
      (∀ j ∈ js, ∃ c, s.opp.grave[j]? = some c ∧ f.matches c.lying = true) := by
  cases who <;> simp only [State.refFor] at h
  all_goals
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hc
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, h3, h4, (Player.gravesOk_spec h1).1, (Player.gravesOk_spec h2).1, (Player.gravesOk_spec h1).2,
        (Player.gravesOk_spec h2).2⟩
    · contradiction

/-- **「对方墓地的」**（掘墓的食尸鬼、夜尽巫师、周期解读虫）：自己墓地的卡一张也不能选 -/
theorem State.refFor_banishGraves_own {s : State} {who : Side} {f : CardFilter} {n : Nat} {is js : List Nat}
    {r : Option Ref} (h : s.refFor who (.banishGraves f n false) (some (.graves is js)) = some r) :
    (match who with | .mine => is | .opp => js) = [] := by
  cases who <;> simp only [State.refFor] at h
  all_goals
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.false_or, List.isEmpty_iff] at hc
      exact hc.2
    · contradiction

/-- **没有对象就不能发动**：对方墓地（「双方的墓地」的话两边的墓地）里没有满足条件的卡的话，选什么都不行 -/
theorem State.refFor_banishGraves_none (s : State) (who : Side) (f : CardFilter) (n : Nat) (both : Bool)
    (h : ∀ side, side = who.other ∨ both = true → ∀ c ∈ (s.player side).grave, f.matches c.lying = false)
    (t : Option Target) : s.refFor who (.banishGraves f n both) t = none := by
  cases t with
  | none => simp [State.refFor]
  | some t =>
    cases t with
    | graves is js =>
      cases hr : s.refFor who (.banishGraves f n both) (some (.graves is js)) with
      | none => rfl
      | some r =>
        obtain ⟨-, hpos, -, -, -, h1, h2⟩ := State.refFor_banishGraves_spec hr
        have none_of : ∀ (side : Side) (l : List Nat), side = who.other ∨ both = true →
            (∀ i ∈ l, ∃ c, (s.player side).grave[i]? = some c ∧ f.matches c.lying = true) → l = [] := by
          intro side l hs hl
          cases l with
          | nil => rfl
          | cons i l =>
            obtain ⟨c, hc, hm⟩ := hl i List.mem_cons_self
            have := h side hs c (List.mem_of_getElem? hc)
            simp [hm] at this
        have hboth : is = [] ∧ js = [] := by
          cases hb : both with
          | true => exact ⟨none_of .mine is (Or.inr hb) h1, none_of .opp js (Or.inr hb) h2⟩
          | false =>
            subst hb
            have ho := State.refFor_banishGraves_own hr
            cases who with
            | mine => exact ⟨ho, none_of .opp js (Or.inl rfl) h2⟩
            | opp => exact ⟨none_of .mine is (Or.inl rfl) h1, ho⟩
        simp [hboth.1, hboth.2] at hpos
    | _ => simp [State.refFor]

/-- 另一方的墓地离开的卡不改变位置（记在最后面的时候） -/
theorem graveIdx_append_other (side : Side) (gs : List Nat) : ∀ (log : List (Side × List Nat)) (i : Nat),
    graveIdx side (log ++ [(side.other, gs)]) i = graveIdx side log i
  | [], i => by cases side <;> simp [graveIdx, Side.other]
  | (s, hs) :: log, i => by
    simp only [List.cons_append, graveIdx]
    split
    · congr 1
      funext j
      exact graveIdx_append_other side gs log j
    · exact graveIdx_append_other side gs log i

/-- 一起除外（`State.exile`）的那一方：还在墓地里的对象离开墓地、除外，别的不变 -/
theorem State.exile_player (s : State) (side : Side) (xs : List (Nat × Card)) :
    (s.exile side xs).player side =
      { s.player side with
        grave := dropIdxs (s.stillIn side xs) (s.player side).grave,
        banished := (s.player side).banished ++ pickIdxs (s.stillIn side xs) (s.player side).grave } := by
  cases side <;> rfl

/-- 一方墓地的卡除外（`State.exile`）之后，以另一方墓地的卡为对象的位置不变 -/
theorem State.stillIn_exile_mine (s : State) (xs ys : List (Nat × Card)) :
    (s.exile .mine xs).stillIn .opp ys = s.stillIn .opp ys := by
  have hg : ∀ i, graveIdx .opp (s.exile .mine xs).graveOut i = graveIdx .opp s.graveOut i := fun i =>
    graveIdx_append_other .opp _ s.graveOut i
  simp only [State.stillIn, hg]
  rfl

/-- **结算**（`Effect.banishGraves`）：每一方的墓地里还在的对象（`State.stillIn`）一起离开墓地、除外（放在最后，
按原来的顺序），别的卡不变 -/
theorem State.resolve_banishGraves (s : State) (who : Side) (f : CardFilter) (n : Nat) (both : Bool)
    (xs ys : List (Nat × Card)) :
    let t := s.resolve who (.banishGraves f n both) (some (.graves xs ys))
    t.me = { s.me with grave := dropIdxs (s.stillIn .mine xs) s.me.grave,
                       banished := s.me.banished ++ pickIdxs (s.stillIn .mine xs) s.me.grave } ∧
      t.opp = { s.opp with grave := dropIdxs (s.stillIn .opp ys) s.opp.grave,
                           banished := s.opp.banished ++ pickIdxs (s.stillIn .opp ys) s.opp.grave } := by
  refine ⟨rfl, ?_⟩
  have h := State.exile_player (s.exile .mine xs) .opp ys
  rw [State.stillIn_exile_mine] at h
  exact h

/-- **一张也不会多、不会少**：结算之后每一方的墓地和除外的卡合计张数不变 -/
theorem State.resolve_banishGraves_count (s : State) (who side : Side) (f : CardFilter) (n : Nat) (both : Bool)
    (xs ys : List (Nat × Card)) :
    let t := s.resolve who (.banishGraves f n both) (some (.graves xs ys))
    (t.player side).grave.length + (t.player side).banished.length =
      (s.player side).grave.length + (s.player side).banished.length := by
  obtain ⟨h1, h2⟩ := State.resolve_banishGraves s who f n both xs ys
  intro t
  cases side with
  | mine =>
    have := length_pickIdxs_add_dropIdxs (s.stillIn .mine xs) s.me.grave 0
    simp only [State.player, t, h1, List.length_append]
    omega
  | opp =>
    have := length_pickIdxs_add_dropIdxs (s.stillIn .opp ys) s.opp.grave 0
    simp only [State.player, t, h2, List.length_append]
    omega

/-- **对象都不在了**：结算时对象都已经离开了墓地的话，双方什么都不变 -/
theorem State.resolve_banishGraves_gone (s : State) (who : Side) (f : CardFilter) (n : Nat) (both : Bool)
    (xs ys : List (Nat × Card)) (hx : s.stillIn .mine xs = []) (hy : s.stillIn .opp ys = []) :
    let t := s.resolve who (.banishGraves f n both) (some (.graves xs ys))
    t.me = s.me ∧ t.opp = s.opp := by
  obtain ⟨h1, h2⟩ := State.resolve_banishGraves s who f n both xs ys
  simp only [h1, h2, hx, hy, pickIdxs_nil, dropIdxs_nil, List.append_nil, and_self]

/-- **连锁上还没有卡离开墓地**（`graveOut = []`）的话，发动时选的卡都还在，都除外 -/
theorem State.stillIn_fresh {s : State} {side : Side} (h0 : s.graveOut = []) :
    ∀ {is : List Nat}, (∀ i ∈ is, ∃ c, (s.player side).grave[i]? = some c) →
      s.stillIn side ((s.player side).graveRefs is) = is
  | [], _ => rfl
  | i :: is, h => by
    obtain ⟨c, hc⟩ := h i List.mem_cons_self
    have ih := State.stillIn_fresh h0 (is := is) fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [State.stillIn, Player.graveRefs, h0, graveIdx_nil] at ih ⊢
    rw [List.filterMap_cons_some (b := (i, c)) (by simp [hc]), List.filterMap_cons_some (b := i) (by simp [hc]), ih]

/-- **对着死者苏生连锁周期解读虫、魔弹-舞动之针**：以墓地的怪兽为对象的特殊召唤（死者苏生、活死人的呼声）的对象
在先结算的 `Effect.banishGraves` 的对象里的话，它已经除外了，特殊召唤什么都不做（连锁开始时还没有卡离开墓地） -/
theorem State.reborn_after_banishGraves (s : State) (who who' side : Side) (g : CardFilter) (n : Nat) (both : Bool)
    (own : Bool) (f : CardFilter) (dfn neg : Bool) (i : Nat) (c : Card) (z : Zone) (xs ys : List (Nat × Card))
    (h0 : s.graveOut = []) (hc : (s.player side).grave[i]? = some c)
    (hm : (i, c) ∈ (match side with | .mine => xs | .opp => ys)) :
    let t := s.resolve who (.banishGraves g n both) (some (.graves xs ys))
    t.resolve who' (.reborn own f dfn neg) (some (.grave side i c z)) = t := by
  intro t
  have hin : ∀ {zs : List (Nat × Card)}, (i, c) ∈ zs → i ∈ s.stillIn side zs := fun hm =>
    List.mem_filterMap.2 ⟨(i, c), hm, by simp [h0, graveIdx_nil, hc]⟩
  have hout : t.graveOut = [(.mine, s.stillIn .mine xs), (.opp, s.stillIn .opp ys)] := by
    have : t.graveOut = (s.graveOut ++ [(.mine, s.stillIn .mine xs)]) ++
        [(.opp, (s.exile .mine xs).stillIn .opp ys)] := rfl
    rw [this, h0, State.stillIn_exile_mine]
    rfl
  have hgone : graveIdx side t.graveOut i = none := by
    rw [hout]
    cases side <;> simp [graveIdx, shiftIdx, hin hm]
  simp [State.resolve, hgone]

/-! ## 攻击 2 次 -/

/-- **效果给的「可以攻击 2 次」**（奇异三叶草、灰翼龙：`Monster.twice`）：这回合能攻击 2 次 -/
theorem State.maxAttacks_twice (s : State) (m : Monster) (h : m.twice = true) : s.maxAttacks m = 2 := by
  simp [State.maxAttacks, h]

/-- **闪光之双剑-雷震**：装备着「可以攻击 2 次」的表侧表示的装备卡（装备卡在哪一方都一样；效果被无效的陷阱卡的不算）
的话能攻击 2 次 -/
theorem State.maxAttacks_aura (s : State) (who : Side) (m : Monster) (c : SetCard)
    (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : c.attached = some m.id) (hf : Aura.twice ∈ c.card.kind.auras) (hz : c.id ∉ s.deaf .mine m) :
    s.maxAttacks m = 2 := by
  have : s.auraTwice m = true := by
    simp only [State.auraTwice, List.any_eq_true]
    refine ⟨who, by cases who <;> simp, c, hc, ?_⟩
    simp [hu, ho, ha, hf, hz]
  simp [State.maxAttacks, this]

/-- **人鱼骑士**：双方的魔法与陷阱区（场地区域）里有表侧表示的「海」的话能攻击 2 次（ygopro 的 `Duel.IsEnvironment`：
「海」的效果被无效也算） -/
theorem State.maxAttacks_environment (s : State) (who : Side) (m : Monster) (n : String) (c : SetCard)
    (hw : m.spec.twiceWith = some n) (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true)
    (hn : c.card.name = n) : s.maxAttacks m = 2 := by
  have : s.environment n = true := by
    simp only [State.environment, List.any_eq_true]
    exact ⟨who, by cases who <;> simp, c, hc, by simp [hu, hn]⟩
  simp [State.maxAttacks, hw, this]

/-- 都没有的话和以前一样（`Monster.maxAttacks`：攻击两次的怪兽、记下了连锁的「连击」怪兽 2 次，别的 1 次）。
有几个也只是 2 次，不叠加（`State.maxAttacks_le`） -/
theorem State.maxAttacks_of (s : State) (m : Monster)
    (h : (m.twice || s.auraTwice m || m.spec.twiceWith.any s.environment) = false) :
    s.maxAttacks m = m.maxAttacks := by
  simp only [State.maxAttacks, h, Bool.false_eq_true, ↓reduceIte]

/-- **只能以还不能攻击 2 次的怪兽为对象**（ygopro：`not c:IsHasEffect(EFFECT_EXTRA_ATTACK)`） -/
theorem State.refFor_pump_twice_already (s : State) (who side : Side) (p : Pump) (i : Nat) (m : Monster)
    (ht : p.twice = true) (ha : p.anyTime = false) (hm : (s.player side).monsters[i]? = some m)
    (h2 : s.maxAttacks m = 2) : s.refFor who (.pump p) (some (.monster side i)) = none := by
  simp [State.refFor, hm, ht, ha, h2]

/-- **只能在还能进入战斗阶段时发动**（ygopro 的 `Duel.IsAbleToEnterBP`）：主要阶段 2、先攻的第 1 回合、
发动过「不能进行战斗阶段」的卡的回合不能发动 -/
theorem State.refFor_pump_twice_noBP (s : State) (who : Side) (p : Pump) (t : Option Target)
    (ht : p.twice = true) (ha : p.anyTime = false) (hb : s.canEnterBP = false) : s.refFor who (.pump p) t = none := by
  rcases t with _ | ⟨side, i⟩ | _ | _ | _ | _ | _ | _ <;> simp only [State.refFor]
  split <;> simp [ht, ha, hb]

/-- **结算**：对象还在场上的话这回合可以攻击 2 次（`Monster.twice`；奇异三叶草的脚本只看 `IsRelateToEffect`，
变成里侧表示的对象也是；幻奏的幻像的对象变成里侧表示的话没有，`Pump.anyTime`） -/
theorem State.resolve_pump_twice (s : State) (who side : Side) (p : Pump) (id : Nat) (ht : p.twice = true)
    (ha : p.anyTime = false) :
    ∀ m ∈ ((s.resolve who (.pump p) (some (.monster id))).player side).monsters, m.id = id → m.twice = true := by
  intro m hm hid
  cases who <;> cases side <;>
    simp only [State.resolve, State.updateMonster, State.modifyPlayer, State.player, List.mem_map] at hm <;>
    obtain ⟨a, -, rfl⟩ := hm <;> by_cases h1 : a.id = id <;> by_cases h2 : a.faceUp = true <;>
    cases hu : p.up <;> cases hn : p.negate <;> cases hi : p.immune <;>
      simp_all [Monster.negateIf, Monster.negate, Monster.exempted]

/-- **奇异三叶草**：结算之后发动的一方记下对象（对象在结算时不在了也记下：ygopro 的誓约在发动时登记，
发动被无效的话才去掉） -/
theorem State.resolve_pump_solo (s : State) (who : Side) (p : Pump) (id : Nat) (hs : p.solo = true) :
    id ∈ ((s.resolve who (.pump p) (some (.monster id))).player who).attackOnly := by
  cases who <;> simp [State.resolve, State.updateMonster, State.modifyPlayer, State.player, hs]

/-- 记下的对象以外的怪兽这回合不能宣言攻击（`State.attackBlocked`） -/
theorem State.attackBlocked_only (s : State) (side : Side) (m : Monster) (id : Nat)
    (h : id ∈ (s.player side).attackOnly) (hne : m.id ≠ id) : s.attackBlocked side m = true := by
  simp only [State.attackBlocked, Bool.or_eq_true, List.any_eq_true, bne_iff_ne]
  exact Or.inl (Or.inr ⟨id, h, fun e => hne e.symm⟩)

/-- **灰翼龙**：「这张卡可以攻击 2 次」的起动效果记着的是发动的怪兽自己（`IgnEffect.selfRef`，不是对象），
加入连锁的这一环的效果是 `Effect.twice` -/
theorem State.ignite_twice_ref {s x : State} {i : Nat} {ts : List Nat} {tg : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (he : g.effect = .trig .twice) (h : s.ignite i ts tg = some x) :
    ∃ l rest, x.chain = l :: rest ∧ l.effect = .twice ∧ l.ref = some (.monster m.id) ∧ l.mon = some m.id := by
  unfold State.ignite at h
  rw [hm] at h
  simp only [hg] at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, _, rfl, by simp [he, IgnEffect.eval, TrigEffect.toEffect], by simp [IgnEffect.selfRef, he], rfl⟩
      · contradiction
    · contradiction
  · contradiction

/-- 已经能攻击 2 次的话不能发动（ygopro：`GetEffectCount(EFFECT_EXTRA_ATTACK)==0`），不能进入战斗阶段的话
也不能发动（`Duel.IsAbleToEnterBP`） -/
theorem State.ignite_twice_none {s : State} {i : Nat} {ts : List Nat} {tg : Option Target} {m : Monster}
    {g : IgnAbility} (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (he : g.effect = .trig .twice) (h : s.canEnterBP = false ∨ s.maxAttacks m = 2) :
    s.ignite i ts tg = none := by
  rcases h with h | h <;> simp [State.ignite, hm, hg, he, State.selfOk, h]

/-- 结算时它还表侧表示在场上的话这回合可以攻击 2 次 -/
theorem State.resolve_twice (s : State) (who side : Side) (id : Nat) :
    ∀ m ∈ ((s.resolve who .twice (some (.monster id))).player side).monsters, m.id = id → m.faceUp = true →
      m.twice = true := by
  intro m hm hid hf
  cases side <;>
    simp only [State.resolve, State.updateMonster, State.modifyPlayer, State.player, List.mem_map] at hm <;>
    obtain ⟨a, -, rfl⟩ := hm <;> by_cases h1 : a.id = id <;> by_cases h2 : a.faceUp = true <;> simp_all

/-- 变成里侧表示的话消失（ygopro 的 `RESETS_STANDARD` 里有 `RESET_TURN_SET`） -/
theorem Monster.turnSet_twice (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.twice = false := by
  simp [Monster.turnSet, hf, hc]

/-- 这只怪兽的效果被无效也不消失（效果是别的卡给的；灰翼龙的是 `EFFECT_FLAG_CANNOT_DISABLE`） -/
theorem Monster.negate_twice (m : Monster) : m.negate.twice = m.twice := rfl

/-! ## 攻击宣言时的陷阱：闪光防护罩、业炎防护罩、分断之壁、波塞冬之浪 -/

/-- **业炎防护罩 -火焰之力-**：破坏对方的攻击表示怪兽，自己受到它们原本攻击力合计一半的伤害，然后自己 LP 还剩的话
对方也受到同样的伤害（ygopro：`Duel.GetLP(tp)>0 and dam>0`；合计是 0 的话双方都不受伤害；自己受到的伤害变成 0 的话
对方也没有伤害，`State.takes`） -/
theorem State.resolve_blazing_lp (s : State) (who : Side) (b : Bool) (n : Nat) (r : Option Ref) :
    let u := s.removeMonsters who.other (·.pos == .attack) b
    let dam := u.takes who ((((s.player who.other).monsters.filter (·.pos == .attack)).map (·.spec.atk)).sum / 2) true
    ((s.resolve who (.massRemoval true b n true) r).player who).lp = (s.player who).lp - dam ∧
      ((s.resolve who (.massRemoval true b n true) r).player who.other).lp =
        (s.player who.other).lp - if dam < (s.player who).lp then u.takes who.other dam else 0 := by
  intro u dam
  have hf : (fun (m : Monster) => (m.pos == .attack) == true) = (·.pos == .attack) := by
    funext m; simp
  have ht : ∀ d k, (u.missTiming.modifyPlayer who (·.damage d)).takes who.other k = u.takes who.other k := by
    intro d k; cases who <;> rfl
  have key : s.resolve who (.massRemoval true b n true) r =
      if dam != 0 then
        let v := u.missTiming.modifyPlayer who (·.damage dam)
        if (v.player who).lp != 0 then v.modifyPlayer who.other (·.damage (v.takes who.other dam)) else v
      else u := by
    rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;>
      simp only [State.resolve, killer_none, State.breaks_none, Bool.true_and, hf] <;> rfl
  have hm : ∀ side, (u.player side).lp = (s.player side).lp :=
    fun side => State.removeMonsters_lp s who.other side (·.pos == .attack) b _
  have hne : who.other ≠ who := by cases who <;> decide
  have hne' : who ≠ who.other := fun h => hne h.symm
  have hmt : ∀ (t : State) side, t.missTiming.player side = t.player side := fun t side => by cases side <;> rfl
  rw [key]
  dsimp only
  rw [ht]
  by_cases hd : dam = 0
  · have h0 : u.takes who.other 0 = 0 := by simp [State.takes]
    simp only [hd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hm, Nat.sub_zero, h0, ite_self, and_self]
  · have hd' : (dam != 0) = true := by simpa using hd
    simp only [hd', ↓reduceIte, State.player_modifyPlayer, hmt]
    by_cases hl : dam < (s.player who).lp
    · have : ((s.player who).lp - dam != 0) = true := by simp; omega
      simp [this, hl, Player.damage, hm, hmt, State.player_modifyPlayer, hne, hne']
    · have : ((s.player who).lp - dam != 0) = false := by simp; omega
      simp [this, hl, Player.damage, hm, hmt, State.player_modifyPlayer, hne]

/-- **分断之壁**要对方场上（攻击宣言的一方）有表侧表示（`ap` 为真时：攻击表示）的怪兽才能发动 -/
theorem State.refFor_weaken (s : State) (who : Side) (n : Nat) (ap : Bool) (per : Option Tally) :
    (s.refFor who (.weaken n ap per) none).isSome =
      (s.player who.other).monsters.any (fun m => m.faceUp && (!ap || m.pos == .attack)) := by
  simp only [State.refFor]
  cases (s.player who.other).monsters.any (fun m => m.faceUp && (!ap || m.pos == .attack)) <;> rfl

/-- **分断之壁的结算**：结算时对方场上的表侧表示（攻击表示）怪兽攻击力下降 `n` × 结算时的张数，别的都不变 -/
theorem State.resolve_weaken (s : State) (who : Side) (n : Nat) (ap : Bool) (per : Option Tally) (r : Option Ref) :
    s.resolve who (.weaken n ap per) r =
      s.updateMonsters who.other (fun m => m.faceUp && (!ap || m.pos == .attack))
        fun m => { m with atkLoss := m.atkLoss + n * (per.map (s.tally who)).getD 1 } := by
  rw [← State.reach_none s who.other fun m => m.faceUp && (!ap || m.pos == .attack)]
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- **波塞冬之浪的结算**：还是那只怪兽在攻击、现在能进行攻击的话攻击无效，对方受到 `n` × 结算时的张数的伤害 -/
theorem State.resolve_negateAttack_tally (s : State) (who : Side) (n : Nat) (t : Tally) (b : Attack)
    (hb : s.battle = some b) {m : Monster} (hm : (s.player who.other).monster? b.attacker = some m)
    (ha : s.attackable who.other m = true) :
    s.resolve who (.negateAttack false (.tally n t)) (some (.monster b.attacker)) =
      ({ s with battle := none } : State).modifyPlayer who.other
        (·.damage (s.takes who.other (n * s.tally who t))) := by
  simp only [State.resolve, hb, hm, Option.isSome_some, ↓reduceIte, Option.any_some, ha, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true]
  rfl

/-- **攻击的怪兽不在场上了、或者现在不能进行攻击**（被月之书变成里侧表示……，`State.attackable`）：「攻击无效，……」的效果什么都
不做：战斗阶段不结束，也不回复、不给与伤害（ygopro 的 `Duel.NegateAttack` 返回 `false`） -/
theorem State.resolve_negateAttack_gone (s : State) (who : Side) (e : Bool) (r : Reward) (aim : Bool) (id : Nat)
    (hm : ∀ side, ((s.player side).monster? id).any (s.attackable side) = false) :
    s.resolve who (.negateAttack e r aim) (some (.monster id)) = s := by
  simp only [State.resolve, hm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- 新的效果结算时都不会让局面「变大」 -/
theorem Effect.safe_round82 (ap b : Bool) (n k : Nat) (burn : Bool) (per : Option Tally) (t : Tally) (e : Bool) :
    (Effect.massRemoval ap b n burn).safe = true ∧ (Effect.weaken k ap per).safe = true ∧
      (Effect.negateAttack e (.tally k t)).safe = true := ⟨rfl, rfl, rfl⟩

/-! ### 战斗破坏之后的窗口

伤害计算之后有怪兽被战斗破坏、有一方盖放着能响应的陷阱卡的话打开这个窗口（`State.afterChain`、`State.lostReady`；
ygopro 的 `EVENT_BATTLE_DESTROYED`）。打开它用的是这次攻击留着的预算（`State.afterBattle_budget`）。 -/

/-- **自己场上的怪兽被战斗破坏时**（英雄标记、命运标记、子机猎手、黑翼雷电、小道里的牲祭）：只在战斗破坏之后的
窗口里，这次被战斗破坏的怪兽里有自己的、满足 `f` 的（`grave` 为真时还要送去了墓地：ygopro 的
`IsLocation(LOCATION_GRAVE)`） -/
theorem State.triggerOk_battleDestroyed (s : State) (who : Side) (f : CardFilter) (grave : Bool) :
    s.triggerOk who (.battleDestroyed f grave) = true ↔
      ∃ lost, s.window = some (.battleDestroyed lost) ∧
        ∃ l ∈ lost, l.side = who ∧ (grave = true → l.grave = true) ∧ f.matches l.card = true := by
  have key : ∀ l : Lost, ((!grave || l.grave) = true) ↔ (grave = true → l.grave = true) := by
    intro l; cases grave <;> cases l.grave <;> simp
  cases hw : s.window with
  | none => simp [State.triggerOk, State.lostNow, hw]
  | some e =>
    cases e <;> simp only [State.triggerOk, State.lostNow, hw, reduceCtorEq, false_and, exists_false,
      Bool.false_eq_true, Option.some.injEq, Event.battleDestroyed.injEq, exists_eq_left', List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, key, and_assoc]

/-- 战斗破坏之后的窗口里，「没有条件」的时点（速攻魔法、大部分陷阱卡）不满足：伤害步骤里不能发动 -/
theorem State.triggerOk_free_lost {s : State} {lost : List Lost} (h : s.window = some (.battleDestroyed lost))
    (who : Side) : s.triggerOk who .free = false := by
  simp [State.triggerOk, State.lostNow, h]

/-- 衍生物被战斗破坏不算送去了墓地：英雄标记、子机猎手、黑翼雷电不能发动，小道里的牲祭（不看墓地）可以 -/
theorem Lost.when_token (k : Bool) (side : Side) (m : Monster) (h : m.token = true) :
    ∀ l ∈ Lost.when k side m, l.grave = false := by
  intro l hl
  cases k <;> simp_all [Lost.when, Monster.goesToGrave]

/-- **子机猎手的结算**：回复战斗破坏之后的窗口记着的、自己被战斗破坏送去墓地的怪兽卡上的数值（原本攻击力：
ygopro 的 `GetBaseAttack`，发动时就定下了，结算时窗口还记着同一只） -/
theorem State.resolve_lost (s : State) (who : Side) (st : FoeStat) (r : Option Ref) :
    s.resolve who (.lost st true) r = s.modifyPlayer who (·.heal (s.lostValue who st)) := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- 不在战斗破坏之后的窗口里的话，没有可以看的怪兽，数值是 0 -/
theorem State.lostValue_none {s : State} (h : s.lostNow = none) (who : Side) (st : FoeStat) :
    s.lostValue who st = 0 := by
  simp [State.lostValue, h]

/-- 新的效果结算时不会让局面「变大」 -/
theorem Effect.safe_round83 (st : FoeStat) (g : Bool) : (Effect.lost st g).safe = true := rfl

/-! ### 伤害计算时的陷阱（护卫防壁、体力增强剂 超级Z、半反击）

都在伤害计算时的窗口（`Event.damageCalc`；ygopro 的 `EVENT_PRE_DAMAGE_CALCULATE`）里发动。 -/

/-- **体力增强剂 超级Z「受到 2000 以上的战斗伤害的伤害计算时」**：只在伤害计算时的窗口里，自己要受到 `n` 以上的
战斗伤害（哪一方的回合都可以） -/
theorem State.triggerOk_hurt (s : State) (who : Side) (n : Nat) :
    s.triggerOk who (.hurt n) = true ↔ s.window = some .damageCalc ∧ s.hurtAtLeast who n = true := by
  simp [State.triggerOk]

/-- 没有进行中的战斗的话不能发动 -/
theorem State.hurtAtLeast_noBattle {s : State} (h : s.battle = none) (who : Side) (n : Nat) :
    s.hurtAtLeast who n = false := by
  simp [State.hurtAtLeast, h]

/-- 伤害够不够 `n`：先给自己加上 `n` 基本分再算这次伤害计算，基本分少了多少（基本分不够扣的话，
直接算出来的只是剩下的基本分） -/
theorem State.hurtAtLeast_of {s : State} {b : Attack} (h : s.battle = some b) (who : Side) (n : Nat) :
    s.hurtAtLeast who n = true ↔
      n ≤ (s.player who).lp + n -
        (((s.modifyPlayer who fun p => { p with lp := p.lp + n, noHurts := [] }).damageCalc b).player who).lp := by
  simp [State.hurtAtLeast, h, State.player_modifyPlayer]

/-- **护卫防壁**：和栗子球一样（`State.refFor_noBattleDamage`），自己不会受到这次战斗的伤害的话不能发动 -/
theorem State.refFor_shieldDraw {s : State} {who : Side} (h : s.takesBattleDamage who = false) (n : Nat)
    (t : Option Target) : s.refFor who (.shieldDraw n) t = none := by
  cases t <;> simp [State.refFor, h]

/-- 卡组不够抽的话不能发动（ygopro：`Duel.IsPlayerCanDraw(tp,1)`） -/
theorem State.refFor_shieldDraw_deck {s : State} {who : Side} {n : Nat} (h : (s.player who).deck.length < n)
    (t : Option Target) : s.refFor who (.shieldDraw n) t = none := by
  have : ¬ n ≤ (s.player who).deck.length := by omega
  cases t <;> simp [State.refFor, this]

/-- **护卫防壁的结算**：这次战斗被攻击的一方不受战斗伤害（`Attack.noDamage`，`State.damageCalc_no_damage`），
之后自己抽 `n` 张 -/
theorem State.resolve_shieldDraw (s : State) (who : Side) (n : Nat) {b : Attack} (hb : s.battle = some b)
    (r : Option Ref) :
    s.resolve who (.shieldDraw n) r =
      ({ s with battle := some { b with noDamage := true } } : State).modifyPlayer who (·.draw n) := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> simp only [State.resolve, hb]

/-- **半反击「以被攻击的自己的怪兽为对象」**：对方的怪兽不能作为对象 -/
theorem State.refFor_pump_attacked_side (s : State) (who side : Side) (p : Pump) (i : Nat)
    (ha : p.attacked = true) (hs : side ≠ who) : s.refFor who (.pump p) (some (.monster side i)) = none := by
  simp only [State.refFor]
  split
  · simp [ha, hs]
  · rfl

/-- 不是这次被攻击的怪兽（包括没有进行中的战斗、直接攻击）不能作为对象 -/
theorem State.refFor_pump_attacked (s : State) (who side : Side) (p : Pump) (i : Nat) (m : Monster)
    (hm : (s.player side).monsters[i]? = some m) (ha : p.attacked = true)
    (h : ∀ b, s.battle = some b → b.target ≠ some m.id) :
    s.refFor who (.pump p) (some (.monster side i)) = none := by
  simp only [State.refFor, hm]
  cases hb : s.battle with
  | none => simp [ha]
  | some b => simp [ha, h b hb]

/-- **半反击的结算**：上升的数值是 `n` 加上攻击怪兽的原本攻击力的一半（小数进位：ygopro 的 `math.ceil(atk/2)`） -/
theorem State.pumpBy_half (s : State) (who : Side) (p : Pump) {b : Attack} {a : Monster} (hb : s.battle = some b)
    (ha : (s.player who.other).monster? b.attacker = some a) (hh : p.half = true) :
    s.pumpBy who p = p.n + (s.origAtkOf who.other a + 1) / 2 := by
  simp [State.pumpBy, State.halfAttack, hb, ha, hh]

/-- 其他的攻击力·守备力变化：数值就是 `n` -/
theorem State.pumpBy_of (s : State) (who : Side) (p : Pump) (h : p.half = false) : s.pumpBy who p = p.n := by
  simp [State.pumpBy, h]

/-- 新的效果结算时不会让局面「变大」 -/
theorem Effect.safe_round84 (n : Nat) (p : Pump) :
    (Effect.shieldDraw n).safe = true ∧ (Effect.pump p).safe = true := ⟨rfl, rfl⟩

/-! ## 墓地发动的效果的规则 -/

/-- 支付代价不会让除外的卡回来 -/
theorem Cost.pay_banished (c : Cost) (d : List Nat) (p : Player) : ∀ x ∈ p.banished, x ∈ (c.pay d p).banished := by
  intro x hx
  cases c <;> simp [Cost.pay, Player.damage, Player.mill, hx]

/-- **发动墓地的效果**：墓地的第 `i` 张卡 `c` 有墓地的效果 `g`；「这张卡送去墓地的回合不能发动」的话 `c` 是一开始就在墓地的卡，
只在自己的回合的话现在是自己的回合，「1 回合 1 次」的话这回合还没用过（用了之后记下），这张卡名没有被限制，
主要阶段发动的只能在自己的主要阶段、开放状态下发动；用掉一次还能发动的次数，`c` 除外了；
连锁上加了一环：没有发动的卡，是发动的一方的，魔法·陷阱卡的效果记成 `spellFx` -/
theorem State.activateGrave_facts {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) :
    ∃ c g, (s.player s.priority).grave[i]? = some c ∧ c.graveAbility = some g ∧
      (g.notFresh = true → c.old = true) ∧ (g.myTurn = true → s.priority = .mine) ∧
      (g.once = true → (s.priority, c.name, Ability.grave) ∉ s.used ∧ (s.priority, c.name, Ability.grave) ∈ x.used) ∧
      c.name ∉ (s.player s.priority).locked ∧
      (g.trigger = .main → s.priority = .mine ∧ s.isOpen = true ∧ s.isMain = true) ∧
      0 < (s.player s.priority).effectsLeft ∧
      (x.player s.priority).effectsLeft = (s.player s.priority).effectsLeft - 1 ∧
      c ∈ (x.player s.priority).banished ∧
      ∃ l ls, x.chain = l :: ls ∧ l.card = none ∧ l.who = s.priority ∧ l.spellFx = !c.isMonster ∧
        l.effect = g.effect := by
  unfold State.activateGrave at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i c hc
    split at h
    · contradiction
    · rename_i g hg
      split at h
      · rename_i hok
        simp only [State.graveOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3, -⟩, -⟩, ⟨h5, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9, -⟩, -⟩, -⟩ := hok
        split at h
        · contradiction
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            refine ⟨c, g, hc, hg, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, _, _, rfl, rfl, rfl, rfl, rfl⟩
            · exact fun hn => h6.resolve_left (by simp [hn])
            · exact fun hn => h5.resolve_left (by simp [hn])
            · intro ho
              simp only [ho, Bool.true_and, List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h7
              exact ⟨fun hm => h7 _ hm rfl, by simp [ho]⟩
            · simpa using h8
            · intro hm
              rw [hm] at h3
              simpa [State.triggerOk, and_assoc] using h3
            · change ((s.gravePaid i c g d).player s.priority).effectsLeft = _
              simp only [State.gravePaid, State.player_modifyPlayer, ↓reduceIte, Cost.pay_effectsLeft]
              rfl
            · change c ∈ ((s.gravePaid i c g d).player s.priority).banished
              simp only [State.gravePaid, State.player_modifyPlayer, ↓reduceIte]
              exact Cost.pay_banished _ _ _ _ (by simp [Player.fromGrave])
          · contradiction
      · contradiction

/-- **墓地发动的魔法·陷阱卡的效果不是怪兽的效果**：发动墓地的效果之后，「怪兽的效果发动时」的卡能发动，
当且仅当除外的那张卡是怪兽（`opp` 的话是对方发动的） -/
theorem State.activateGrave_monsterEffect {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) (w : Side) (opp : Bool) :
    x.triggerOk w (.monsterEffect opp) = true ↔
      (∃ c, (s.player s.priority).grave[i]? = some c ∧ c.isMonster = true) ∧ (opp = true → s.priority ≠ w) := by
  obtain ⟨c, g, hc, -, -, -, -, -, -, -, -, -, l, ls, hch, hcard, hwho, hsf, -⟩ := State.activateGrave_facts h
  rw [State.triggerOk_monsterEffect]
  constructor
  · rintro ⟨l', ls', hch', -, hsf', hw⟩
    rw [hch] at hch'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hch'
    refine ⟨⟨c, hc, by simpa using hsf.symm.trans hsf'⟩, fun ho => hwho ▸ hw ho⟩
  · rintro ⟨⟨c', hc', hm⟩, hw⟩
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    exact ⟨l, ls, hch, hcard, by simp [hsf, hm], fun ho => hwho ▸ hw ho⟩

/-! ## 魔法·陷阱卡离场时诱发的效果：黑项链、风魔手里剑、魔术咒文书、古代的机械战车、大日素材 -/

/-- **离场时诱发**：有离场时诱发的效果（`Card.leaveAbility`）的魔法·陷阱卡离场，「被破坏的场合」的是被破坏的、
「表侧表示的这张卡」的是表侧表示的话，诱发那个效果，由离场的卡的一方发动，记着 `spellFx`（是魔法·陷阱卡的效果） -/
theorem Card.leaveFires_of {c : Card} {f : LeaveFx} {who : Side} {u d : Bool} (h : c.leaveAbility = some f)
    (hd : f.destroyed = true → d = true) (hu : f.faceUp = true → u = true) :
    c.leaveFires who u d = [{ who, name := c.name, effect := f.effect, optional := f.optional, spellFx := true }] := by
  unfold Card.leaveFires
  rw [h]
  cases hfd : f.destroyed <;> cases hfu : f.faceUp <;> simp_all

/-- **「被破坏的场合」**：不是被破坏而离场（发动的卡结算完送去墓地、被新的场地魔法替换）的话不诱发 -/
theorem Card.leaveFires_notDestroyed {c : Card} {f : LeaveFx} {who : Side} {u : Bool} (h : c.leaveAbility = some f)
    (hd : f.destroyed = true) : c.leaveFires who u false = [] := by
  unfold Card.leaveFires
  rw [h]
  simp [hd]

/-- **「表侧表示的这张卡」**：里侧表示的卡离场的话不诱发 -/
theorem Card.leaveFires_faceDown {c : Card} {f : LeaveFx} {who : Side} {d : Bool} (h : c.leaveAbility = some f)
    (hu : f.faceUp = true) : c.leaveFires who false d = [] := by
  unfold Card.leaveFires
  rw [h]
  simp [hu]

/-- **只有魔法·陷阱卡**：怪兽卡（灵摆区的灵摆怪兽卡也是）离场不诱发 `LeaveFx`；
离场时诱发的效果和这张卡发动时的效果都不会让局面「变大」（`Effect.safe`，`Card.leaveAbility_safe`） -/
theorem Card.leaveFires_monster {c : Card} {who : Side} {u d : Bool} (h : c.isMonster = true) :
    c.leaveFires who u d = [] := by
  have : c.leaveAbility = none := by
    cases hl : c.leaveAbility with
    | none => rfl
    | some f =>
      have := (Card.leaveAbility_kind (c := c) (by simp [hl])).1
      rw [h] at this
      contradiction
  unfold Card.leaveFires
  rw [this]

/-- **魔法与陷阱区的卡被破坏送去墓地**：离场的卡诱发的效果都排进待处理的队列 -/
theorem State.dropSpellTraps_fires {s : State} {side : Side} {pred : SetCard → Bool} {d : Bool} {x : SetCard}
    {p : Pend} (hx : x ∈ (s.player side).spellTraps) (hpx : pred x = true)
    (hp : p ∈ x.card.leaveFires side x.faceUp d) : p ∈ (s.dropSpellTraps side pred false d).pending := by
  unfold State.dropSpellTraps
  simp only [State.addPending, Bool.false_eq_true, ↓reduceIte, mem_segoc, List.mem_append, List.mem_flatMap,
    List.mem_filter]
  exact Or.inr ⟨x, ⟨hx, hpx⟩, hp⟩

/-- **除外的话不诱发**：魔法与陷阱区的卡被除外，不诱发离场时的效果（待处理的效果还是原来那些） -/
theorem State.dropSpellTraps_banish_pending (s : State) (side : Side) (pred : SetCard → Bool) (d : Bool) (p : Pend) :
    p ∈ (s.dropSpellTraps side pred true d).pending ↔ p ∈ s.pending := by
  cases side <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, mem_segoc]

/-- 魔法与陷阱区的卡离场：离场诱发的（`spellFx` 的）效果以外，待处理的效果不变 -/
theorem State.dropSpellTraps_pending (s : State) (side : Side) (pred : SetCard → Bool) (b d : Bool) (p : Pend)
    (hp : p.spellFx = false) : p ∈ (s.dropSpellTraps side pred b d).pending ↔ p ∈ s.pending := by
  cases side <;> cases b <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, mem_segoc,
    Card.not_mem_leaveFires hp]

/-- **发动的卡结算完送去墓地**：表侧表示、不是被破坏的，诱发「从场上送去墓地时」的效果
（结算中的卡算在场上；ygopro 里整个连锁结算完才送去墓地、诱发，见 `Basic.lean` 的「简化」） -/
theorem State.finishLink_pending (s : State) (l : Link) (c : Card) (h : l.card = some c) :
    (s.finishLink l).pending = segoc (s.pending ++ c.leaveFires l.who true false) := by
  unfold State.finishLink
  rw [h]
  simp [State.addPending, State.modifyPlayer_pending]

/-- **不处理效果就离开连锁的卡**：决斗已经结束的话照样诱发「从场上送去墓地时」的效果；发动被无效（`negated`）的卡
不当作在场上的卡，不诱发（ygopro：`STATUS_ACTIVATE_DISABLED` 的卡 `previous.location` 是 0） -/
theorem State.skipLink_pending (s : State) (negated : Bool) (l : Link) (c : Card) (h : l.card = some c) :
    (s.skipLink negated l).pending = segoc (s.pending ++ if negated then [] else c.leaveFires l.who true false) := by
  unfold State.skipLink
  rw [h]
  simp [State.addPending, State.modifyPlayer_pending]

/-- **发动被无效的卡离场时的效果不诱发**：待处理的效果还是原来那些 -/
theorem State.skipLink_negated_pending (s : State) (l : Link) (c : Card) (h : l.card = some c) :
    (s.skipLink true l).pending = segoc s.pending := by
  simp [State.skipLink_pending s true l c h]

/-- **魔法·陷阱卡离场时诱发的效果不是怪兽的效果**：它组成的一环记着 `spellFx`，
「怪兽的效果发动时」的卡（天罚、神之通告）不能对它发动 -/
theorem State.spellFx_not_monsterEffect {s : State} {w : Side} {opp : Bool} {l : Link} {ls : List Link}
    (hch : s.chain = l :: ls) (hsf : l.spellFx = true) : s.triggerOk w (.monsterEffect opp) = false := by
  cases hk : s.triggerOk w (.monsterEffect opp)
  · rfl
  · obtain ⟨l', ls', hch', -, hsf', -⟩ := (State.triggerOk_monsterEffect s w opp).1 hk
    rw [hch] at hch'
    obtain ⟨rfl, -⟩ := List.cons.inj hch'
    rw [hsf] at hsf'
    contradiction


/-! ## 以除外的怪兽为对象特殊召唤（奇迹之光临、化石岩之解放、暗次元之解放、异次元复活） -/

/-- **除外状态和墓地分开**：以除外的怪兽为对象的卡（`Effect.reborn` 的 `pile` 是 `.banished`）不能以墓地的怪兽为对象；
死者苏生这类以墓地的怪兽为对象的卡也不能以除外的怪兽为对象 -/
theorem State.refFor_reborn_ban_grave (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) (z : Zone) :
    s.refFor who (.reborn own f dfn neg .banished) (some (.grave side i z)) = none ∧
      s.refFor who (.reborn own f dfn neg) (some (.banished side i z)) = none := by
  constructor <;> simp [State.refFor]

/-- **以满足条件的除外的怪兽为对象**：奇迹之光临只能选天使族、化石岩之解放只能选岩石族、暗次元之解放只能选
暗属性的怪兽（`CardFilter.matches`）；不能特殊召唤的怪兽不能作为对象 -/
theorem State.refFor_reborn_ban_filter (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) (z : Zone) {c : Card} (hc : (s.player side).banished[i]? = some c)
    (hf : f.matches c = false ∨ c.canSpecial = false) :
    s.refFor who (.reborn own f dfn neg .banished) (some (.banished side i z)) = none := by
  rcases hf with hf | hf <;> simp [State.refFor, hc, hf]

/-- 「除外的 1 只自己怪兽」（`own` 为真）不能以对方除外的怪兽为对象 -/
theorem State.refFor_reborn_ban_own (s : State) (who : Side) (f : CardFilter) (dfn neg : Bool) (i : Nat)
    (z : Zone) :
    s.refFor who (.reborn true f dfn neg .banished) (some (.banished who.other i z)) = none := by
  cases hc : (s.player who.other).banished[i]? <;> cases who <;> simp_all [State.refFor, Side.other]

/-- **从除外状态特殊召唤**：对象还在除外状态（连锁上先结算的环让除外状态前面的卡离开了的话，现在是第 `j` 张，
`State.banOut`）、能特殊召唤的话，离开除外状态，在自己场上表侧攻击表示特殊召唤；记下离开除外状态的位置 -/
theorem State.resolve_reborn_ban (s : State) (who side : Side) (own : Bool) (f : CardFilter) (i j : Nat)
    (c : Card) (z : Zone) {spec : MonsterSpec} (hj : graveIdx side s.banOut i = some j)
    (hc : (s.player side).banished[j]? = some c) (hk : c.kind = .monster spec)
    (hok : (placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
      s.maySpecial who c .effect) = true) :
    ((s.resolve who (.reborn own f false false .banished) (some (.banished side i c z))).player who).monsters =
      (s.player who).monsters ++
        [Monster.doze { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
                        foreign := side != who, zone := z }] ∧
    ((s.resolve who (.reborn own f false false .banished) (some (.banished side i c z))).player side).banished =
      (s.player side).banished.eraseIdx j ∧
    (s.resolve who (.reborn own f false false .banished) (some (.banished side i c z))).banOut =
      s.banOut ++ [(side, [j])] := by
  simp only [Bool.and_eq_true] at hok
  simp only [State.resolve, Monster.wake_false, hj, hc, hk, beq_self_eq_true, hok.1, hok.2, Bool.and_self, ↓reduceIte]
  cases who <;> cases side <;> exact ⟨rfl, rfl, rfl⟩

/-- **对象不在了**：结算时对象已经离开了除外状态（`graveIdx` 是 `none`），什么都不做 -/
theorem State.resolve_reborn_ban_gone (s : State) (who side : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (i : Nat) (c : Card) (z : Zone) (hj : graveIdx side s.banOut i = none) :
    s.resolve who (.reborn own f dfn neg .banished) (some (.banished side i c z)) = s := by
  simp [State.resolve, hj]

/-! ## 以墓地或除外状态的怪兽为对象特殊召唤（紧急物体显形、超越天翔） -/

/-- **两处都可以**（`Pile.both`）：以墓地的怪兽为对象时和死者苏生这类以墓地为对象的卡一样，以除外的怪兽为对象时
和奇迹之光临这类以除外状态为对象的卡一样 -/
theorem State.refFor_reborn_both (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (side : Side) (i : Nat) (z : Zone) :
    s.refFor who (.reborn own f dfn neg .both) (some (.grave side i z)) =
      s.refFor who (.reborn own f dfn neg) (some (.grave side i z)) ∧
    s.refFor who (.reborn own f dfn neg .both) (some (.banished side i z)) =
      s.refFor who (.reborn own f dfn neg .banished) (some (.banished side i z)) := ⟨rfl, rfl⟩

/-- **结算和 `pile` 无关**：只看对象在墓地还是除外状态（`Ref.grave`、`Ref.banished`） -/
theorem State.resolve_reborn_pile (s : State) (who : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool) (p : Pile)
    (r : Option Ref) :
    s.resolve who (.reborn own f dfn neg p) r = s.resolve who (.reborn own f dfn neg) r := by
  cases p <;> cases r with
  | none => rfl
  | some r => cases r <;> rfl

/-! ## 以除外的怪兽为对象加入手卡（牙龙转生、救援光、混沌之种） -/

/-- **只能以自己除外状态里满足条件的卡为对象**：`recover f .banished` 的对象是自己除外状态里满足 `f` 的一张卡 -/
theorem State.refFor_recover_ban {s : State} {who side : Side} {f : CardFilter} {i : Nat} {z : Zone}
    {r : Option Ref} (h : s.refFor who (.recover f .banished) (some (.banished side i z)) = some r) :
    side = who ∧ ∃ c, (s.player side).banished[i]? = some c ∧ f.matches c = true ∧
      r = some (.banished side i c z) := by
  simp only [State.refFor] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      exact ⟨hok.1.1, c, hc, hok.1.2, h.symm⟩
    · contradiction
  · contradiction

/-- **除外状态和墓地分开**：以除外的卡为对象加入手卡的卡不能以墓地的卡为对象，魔法石采掘这类以墓地为对象的卡
也不能以除外的卡为对象 -/
theorem State.refFor_recover_ban_grave (s : State) (who : Side) (f : CardFilter) (side : Side) (i : Nat) (z : Zone) :
    s.refFor who (.recover f .banished) (some (.grave side i z)) = none ∧
      s.refFor who (.recover f) (some (.banished side i z)) = none := by
  constructor <;> simp [State.refFor]

/-- **先看除外状态**：先支付代价、再选对象的效果，支付代价之前除外状态里就要有满足条件的卡 -/
theorem State.costFirstOk_recover_ban (s : State) (who : Side) (f : CardFilter) :
    s.costFirstOk who (.recover f .banished) = (s.player who).banished.any f.matches := rfl

/-- **结算**：对象还在除外状态（连锁上先结算的环让除外状态前面的卡离开了的话，现在是第 `j` 张，`State.banOut`）的话，
离开除外状态加入手卡（放在最后，`Card.reset`）；记下离开除外状态的位置 -/
theorem State.resolve_recover_ban (s : State) (who : Side) (f : CardFilter) (p : Pile) (i j : Nat) (c : Card)
    (z : Zone) (hj : graveIdx who s.banOut i = some j) (hc : (s.player who).banished[j]? = some c)
    (hm : f.matches c = true) :
    let t := s.resolve who (.recover f p) (some (.banished who i c z))
    (t.player who).banished = (s.player who).banished.eraseIdx j ∧
      (t.player who).hand = (s.player who).hand ++ [c.reset] ∧ (t.player who).deck = (s.player who).deck ∧
      t.banOut = s.banOut ++ [(who, [j])] := by
  simp only [State.resolve, hj, hc, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases who <;> simp [State.modifyPlayer, State.player, State.noteBan]

/-! ## 特殊召唤的怪兽的攻击限制 -/

/-- **「不能攻击」**（简易融合、沉默的死者、限定解除）：这样特殊召唤的怪兽不能宣言攻击 -/
theorem State.attackBlocked_noAttack (s : State) (side : Side) (m : Monster) (h : m.limit = .noAttack) :
    s.attackBlocked side m = true := by
  simp [State.attackBlocked, h]

/-- **「不能直接攻击」**（电子革命、铠龙-武装龙-）：这样特殊召唤的怪兽，对方场上没有怪兽也不能直接攻击，写着「可以直接攻击」、
装备着可以直接攻击的卡也不行 -/
theorem State.canDirect_noDirect (s : State) (a : Monster) (h : a.limit = .noDirect) : s.canDirect a = false := by
  simp [State.canDirect, h]

/-- 「不能直接攻击」的怪兽可以攻击怪兽：别的限制都没有的话能宣言攻击 -/
theorem State.attackBlocked_noDirect (s : State) (side : Side) (m : Monster) (h : m.limit = .noDirect) :
    s.attackBlocked side m = s.attackBlocked side { m with limit := .free } := by
  simp only [State.attackBlocked, h]
  rfl

/-- 这是让它特殊召唤的卡的效果，不是怪兽自己的：怪兽的效果无效了（禁忌的圣杯）还在 -/
theorem Monster.negate_limit (m : Monster) : m.negate.limit = m.limit := rfl

/-- 变成里侧表示的话限制就没有了（ygopro 的 `RESET_TURN_SET`） -/
theorem Monster.turnSet_limit (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.limit = .free := by
  simp [Monster.turnSet, hf, hc]

/-- **特殊召唤的怪兽带着限制**：从墓地特殊召唤（沉默的死者）的怪兽的限制是效果写的那个 -/
theorem State.resolve_reborn_limit (s : State) (who side : Side) (own : Bool) (f : CardFilter) (dfn neg : Bool)
    (p : Pile) (lim : AtkLimit) (i j : Nat) (c : Card) (z : Zone) {spec : MonsterSpec}
    (hj : graveIdx side s.graveOut i = some j) (hc : (s.player side).grave[j]? = some c) (hk : c.kind = .monster spec)
    (hok : (placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
      s.maySpecial who c .effect) = true) :
    ((s.resolve who (.reborn own f dfn neg p lim) (some (.grave side i c z))).player who).monsters =
      (s.player who).monsters ++
        [Monster.negateIf neg <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, foreign := side != who,
            zone := z, pos := if dfn then .defense else .attack, limit := lim }] := by
  simp only [Bool.and_eq_true] at hok
  simp only [State.resolve, Monster.wake_false, hj, hc, hk, beq_self_eq_true, hok.1, hok.2, Bool.and_self, ↓reduceIte]
  cases who <;> cases side <;> rfl

/-! ## 不用素材从额外卡组特殊召唤（简易融合、电子革命） -/

/-- **选得到的只有满足条件的融合怪兽**：额外卡组第 `i` 张是满足 `f` 的融合怪兽，放得下，这回合能这样特殊召唤；
不当作融合召唤的话不是「必须融合召唤」的怪兽 -/
theorem State.callOk_spec {s : State} {who : Side} {f : CardFilter} {fus : Bool} {i : Nat} {z : Zone}
    (h : s.callOk who f fus i z = true) :
    ∃ c spec, (s.player who).extra[i]? = some c ∧ c.kind = .monster spec ∧ spec.isType .fusion = true ∧
      f.matches c = true ∧ (fus = true ∨ spec.noSpecial = false) ∧ s.maySpecial who c (callHow fus) = true ∧
      placeOk who (s.player who).monsters (s.player who.other).monsters false true z = true := by
  unfold State.callOk at h
  split at h
  · rename_i c hc
    split at h
    · rename_i spec hk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨c, spec, hc, hk, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2, h.1.2⟩
    · contradiction
  · contradiction

/-- **没有能这样特殊召唤的怪兽的话不能发动**：选得到哪张都不行的话，这张卡不能发动（ygopro 的 `chk==0`） -/
theorem State.refFor_fromExtra (s : State) (who : Side) (f : CardFilter) (fus : Bool) (lim : AtkLimit)
    (h : ∀ i z, s.callOk who f fus i z = false) : s.refFor who (.fromExtra f fus lim) none = none := by
  have hc : s.canChoose who (.fromExtra f fus lim) = false := by
    unfold State.canChoose
    rw [List.any_eq_false]
    intro t _
    unfold State.choiceRef
    split <;> simp_all
  simp [State.refFor, hc]

/-- **不用素材**：选了素材的选法不合法 -/
theorem State.choiceRef_fromExtra (s : State) (who : Side) (f : CardFilter) (fus : Bool) (lim : AtkLimit) (i : Nat)
    (hs fs : List Nat) (d : Bool) (z : Zone) (h : hs ≠ [] ∨ fs ≠ []) :
    s.choiceRef who (.fromExtra f fus lim) (some (.fusion i hs fs d z)) = none := by
  cases hs <;> cases fs <;> simp_all [State.choiceRef]

/-- **结算**：选的融合怪兽离开额外卡组，放在自己场上最后，手卡、场上的别的怪兽都不变；攻击限制是效果写的那个，
召唤方法是融合召唤（`fus`）或者 `SpHow.extra` -/
theorem State.resolve_fromExtra (s : State) (who : Side) (f : CardFilter) (fus : Bool) (lim : AtkLimit) (i : Nat)
    (d : Bool) (z : Zone) {c : Card} {spec : MonsterSpec} (hc : (s.player who).extra[i]? = some c)
    (hk : c.kind = .monster spec) (hok : s.callOk who f fus i z = true) :
    let m : Monster := { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, zone := z,
                         pos := if d then .defense else .attack, limit := lim, improper := !fus }
    let p := (s.resolve who (.fromExtra f fus lim) (some (.fusion i [] [] d z))).player who
    p.extra = (s.player who).extra.eraseIdx i ∧ p.hand = (s.player who).hand ∧
      p.monsters = (s.player who).monsters ++ [m] ∧
      p.specials = (s.player who).specials ++ [⟨m.toCard, callHow fus⟩] := by
  simp only [State.resolve, hok, hc, hk, ↓reduceIte]
  cases who <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **正规召唤**：当作融合召唤的（简易融合）离场之后还能用死者苏生特殊召唤，不当作的（电子革命）不行 -/
theorem Monster.toCard_improper (m : Monster) (h : m.improper = true)
    (hx : (m.orig.ritual || m.orig.extra.isSome || m.orig.nomi) = true) : m.toCard.canSpecial = false := by
  simp only [Monster.toCard, Card.canSpecial, h, hx, Bool.not_true, Bool.or_self, Bool.and_false, Bool.false_and]

/-- 不当作融合召唤的也是从额外卡组特殊召唤：「不能从额外卡组特殊召唤」的誓约（`Oath.spExtra`）也管它 -/
theorem callHow_fromExtra (fus : Bool) : (callHow fus).fromExtra = true := by cases fus <;> rfl

/-! ## 无视召唤条件特殊召唤仪式怪兽（限定解除） -/

/-- 没写「无视召唤条件」的效果只能选能用效果特殊召唤的怪兽 -/
theorem Card.canCall_false (c : Card) : c.canCall false = c.canSpecial := by
  simp [Card.canCall]

/-- **限定解除、仪水镜的幻影术**：手卡里没有正规召唤过的仪式怪兽也能选，除非是「必须仪式召唤」的 -/
theorem Card.canCall_ritual {c : Card} {spec : MonsterSpec} (hk : c.kind = .monster spec) (hr : spec.ritual = true) :
    c.canCall true = !spec.noSpecial := by
  cases hn : spec.noSpecial <;> simp [Card.canCall, Card.canSpecial, hk, hr, hn]

/-! ## 召唤·反转时的效果（灵魂怪兽：龙宫之姬、凤凰、荒魂、沙尘之恶灵） -/

/-- **「召唤·反转时」**（`TrigWhen.summonedOrFlip`）：通常召唤成功时、反转召唤成功时、被攻击或者被效果翻开时诱发，
别的时候（特殊召唤成功时也）不诱发（ygopro：`EVENT_SUMMON_SUCCESS` 和 `EVENT_FLIP`） -/
theorem TrigWhen.summonedOrFlip_firesOn (ev : TrigEvent) :
    TrigWhen.summonedOrFlip.firesOn ev = true ↔ ev.isNormal = true ∨ ev = .flipSummon ∨ ev = .flip := by
  cases ev <;> simp [TrigWhen.firesOn]

/-- 「召唤·反转时」的效果每次只诱发一个，效果就是写的那个；特殊召唤成功时不诱发 -/
theorem Monster.fires_summonedOrFlip (m : Monster) (side : Side) (t : TrigAbility) (ht : m.spec.trigger = some t)
    (hw : t.when = .summonedOrFlip) (how : SpHow) (ts : List Card) :
    (m.fires side (.normalSummon ts)).map Pend.effect = [t.effect] ∧
      (m.fires side .flipSummon).map Pend.effect = [t.effect] ∧
      (m.fires side .flip).map Pend.effect = [t.effect] ∧ m.fires side (.specialSummon how) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Monster.fires, ht, hw, TrigWhen.firesOn, TrigEvent.isToGrave]

/-! ## 破坏这张卡以外的怪兽（沙尘之恶灵、雷霆终结龙） -/

/-- **不破坏自己**：「破坏这张卡以外的怪兽」（`MonsterFilter.others`）结算时，发动效果的怪兽（这一环记着的编号）还在
场上的话留在场上 -/
theorem State.resolve_destroyOthers_self (s : State) (who side : Side) (mine opp : Bool) (f : MonsterFilter)
    (hf : f.others = true) {m : Monster} (hm : m ∈ (s.player side).monsters) :
    m ∈ ((s.resolve who (TrigEffect.destroyMonsters mine opp f).toEffect (some (.monster m.id))).player
      side).monsters := by
  rw [State.resolve_trig_destroyMonsters_keep]
  simp [List.mem_filter, hm, MonsterFilter.hits, hf]

/-- **别的都破坏**：结算之后，范围内的一方场上满足条件的怪兽只可能是发动效果的那只（编号 `id`） -/
theorem State.resolve_destroyOthers_rest (s : State) (who side : Side) (mine opp : Bool) (f : MonsterFilter) (id : Nat)
    (hs : (side = who ∧ mine = true) ∨ (side = who.other ∧ opp = true)) {m : Monster}
    (hm : m ∈ ((s.resolve who (TrigEffect.destroyMonsters mine opp f).toEffect (some (.monster id))).player
      side).monsters) (hf : f.matches who side m = true) : m.id = id := by
  have h := List.all_eq_true.1 (State.resolve_trig_destroyMonsters s who side mine opp f (some (.monster id)) hs) m hm
  simp only [MonsterFilter.hits, hf, Bool.true_and, Bool.not_not, Bool.and_eq_true, beq_iff_eq, Option.some.injEq,
    Ref.monster.injEq] at h
  exact h.2.symm

/-- 诱发效果这一环记着的就是诱发效果的怪兽 -/
theorem TrigEffect.selfRef_others (mine opp : Bool) (f : MonsterFilter) (hf : f.others = true) (id : Nat)
    (r : Option Ref) : (TrigEffect.destroyMonsters mine opp f).selfRef (some id) r = some (.monster id) := by
  simp [TrigEffect.selfRef, TrigEffect.aboutSelf, hf]

/-- **雷霆终结龙**：没有别的怪兽的话起动效果不能发动 -/
theorem State.ignite_destroyOthers_none (s : State) (i : Nat) (ts : List Nat) (t : Option Target) (m : Monster)
    (g : IgnAbility) (mine opp : Bool) (f : MonsterFilter) (hm : s.me.monsters[i]? = some m)
    (hg : m.spec.ignition = some g) (he : g.effect = .trig (.destroyMonsters mine opp f)) (hf : f.others = true)
    (h1 : ∀ x ∈ s.me.monsters, x.id = m.id) (h2 : s.opp.monsters = []) : s.ignite i ts t = none := by
  have : s.selfOk m g.effect = false := by
    simp only [State.selfOk, he, hf, h2, List.any_nil, Bool.and_false, Bool.or_false, Bool.not_true, Bool.false_or,
      Bool.and_eq_false_imp]
    intro _
    rw [List.any_eq_false]
    intro x hx
    simp [h1 x hx]
  simp [State.ignite, hm, hg, this]

/-! ## 抽到手卡变成 N 张（八俣大蛇） -/

/-- **抽卡直到手卡变成 `n` 张**：结算时少几张抽几张；已经有 `n` 张以上的话什么也不做，对方不变 -/
theorem State.resolve_drawTo (s : State) (who : Side) (n : Nat) (need : Bool) (r : Option Ref) :
    (s.resolve who (.drawTo n need) r).player who = (s.player who).draw (n - (s.player who).hand.length) ∧
      (s.resolve who (.drawTo n need) r).player who.other = s.player who.other := by
  simp only [State.resolve]
  cases who <;> exact ⟨rfl, rfl⟩

/-- 卡组够的话，结算之后手卡正好是 `n` 张（本来就更多的话不变） -/
theorem State.resolve_drawTo_hand (s : State) (who : Side) (n : Nat) (need : Bool) (r : Option Ref)
    (hd : n - (s.player who).hand.length ≤ (s.player who).deck.length) :
    ((s.resolve who (.drawTo n need) r).player who).hand.length = max n (s.player who).hand.length := by
  rw [(State.resolve_drawTo s who n need r).1]
  simp only [Player.draw, List.length_append, List.length_take]
  omega

/-- **八俣大蛇**（必发）总能发动；选发的写法要手卡不足 `n` 张、卡组有要抽的张数才能发动 -/
theorem State.refFor_drawTo (s : State) (who : Side) (n : Nat) (need : Bool) :
    (s.refFor who (.drawTo n need) none).isSome =
      (!need || ((s.player who).hand.length < n &&
        n - (s.player who).hand.length ≤ (s.player who).deck.length)) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **削命的宝札**不算在自己的手卡里：看手卡还差几张时，这张卡已经离开手卡。除了它以外还有 2 张手卡的话也能发动（抽 1 张） -/
theorem Effect.costFirst_drawTo (n : Nat) (need : Bool) : (Effect.drawTo n need).costFirst = true := rfl

/-! ## 按给与的战斗伤害回复（不死之炎鸟、吸血树熊） -/

/-- 诱发时就按给与的战斗伤害算好（ygopro 的 `ev`），之后和「回复 `n`」一样 -/
theorem TrigEffect.withHurt_hurtGain (n : Nat) : TrigEffect.hurtGain.withHurt n = .gainLP n := rfl

/-- 别的效果不受影响 -/
theorem TrigEffect.withHurt_other (n : Nat) (e : TrigEffect) (h : e ≠ .hurtGain) : e.withHurt n = e := by
  cases e <;> first | rfl | exact absurd rfl h

/-- **不死之炎鸟**：给与对方 `n` 点战斗伤害的话，诱发的效果是回复 `n` -/
theorem State.dealing_hurtGain (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat) (m : Monster) (t : TrigAbility)
    (hm : (s.player side).monster? id = some m) (hp : s.pending = [])
    (ht : m.spec.trigger = some t) (hw : t.when.firesOn (.battleDamage d) = true) (he : t.effect = .hurtGain) :
    (s.dealing side id d n).pending.map Pend.effect = [.gainLP n] := by
  have hf : m.fires side (.battleDamage d) =
      [{ who := side, name := m.name, effect := .hurtGain, optional := t.optional, once := t.once,
         canMiss := t.canMiss, mon := some m.id, onSummon := false, cond := t.cond }] := by
    simp [Monster.fires, ht, hw, he, TrigEvent.isToGrave]
  rw [State.dealing_fires s side id d n m hm (by simp [hf]), hp, hf]
  simp only [List.nil_append, List.map_cons, List.map_nil, Pend.withHurt, TrigEffect.withHurt]
  cases side <;> cases t.optional <;> rfl

/-- **吸血树熊**（`TrigWhen.clashDamage`）：直接攻击给与的战斗伤害不诱发 -/
theorem Monster.fires_clashDamage_direct (m : Monster) (side : Side) (t : TrigAbility)
    (ht : m.spec.trigger = some t) (hw : t.when = .clashDamage) : m.fires side (.battleDamage true) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn]

/-! ## 改变战斗伤害、只能直接攻击（雷帝神、光子法阵师、因幡之白兔） -/

/-- **直接攻击的伤害**：攻击的怪兽给与的战斗伤害（`Monster.deals`；雷帝神是攻击力的一半） -/
theorem State.damageCalc_direct_lp (s : State) (b : Attack) (a : Monster) (ha : s.me.monster? b.attacker = some a)
    (ht : b.target = none) (hb : b.noDamage = false) (hn : s.opp.battleSafe = false) :
    (s.damageCalc b).opp.lp = s.opp.lp - s.soaks .opp (a.deals (s.battleAtk b a)) := by
  simp [State.damageCalc, ha, ht, State.hurtBy_opp_lp', State.hurt_opp_lp, hb, hn]

/-- 效果无效了的话战斗伤害照原来的算 -/
theorem Monster.deals_negate (m : Monster) (n : Nat) : m.negate.deals n = n := by
  simp [Monster.deals, Monster.negate, MonsterSpec.strip]

/-- **因幡之白兔**：不能选择怪兽作为攻击对象 -/
theorem State.attack_onlyDirect (s : State) (i j : Nat) (a : Monster) (ha : s.me.monsters[i]? = some a)
    (h : a.spec.onlyDirect = true) : s.attack i (some j) = none := by
  unfold State.attack
  simp only [ha, h, Bool.true_or, ↓reduceIte]
  cases s.opp.monsters[j]? <;> simp

/-! ## 只影响之后的回合的效果（八汰乌、伟大天狗、火之迦具土、磨破罗魏） -/

/-- 「跳过对方下次的抽卡阶段」这样的效果结算时，这一个回合里什么也不改变；总能发动 -/
theorem State.resolve_later (s : State) (who : Side) (r : Option Ref) :
    s.resolve who TrigEffect.later.toEffect r = s ∧ s.refFor who TrigEffect.later.toEffect none = some none := by
  constructor
  · cases r <;> rfl
  · rfl

/-- 「灵魂怪兽」的条件只看卡的种类（荒魂的检索、大和神的除外） -/
theorem SpecCond.ok_spirit (spec : MonsterSpec) : SpecCond.spirit.ok spec = spec.spirit := rfl

/-! ## 看召唤方法的诱发、攻击力变化（`TrigWhen.summonedBy`、`Effect.grow`、`Effect.raise`） -/

/-- **「这张卡同调（融合、仪式、超量、连接）召唤成功时」**：只有这种方法的特殊召唤诱发 -/
theorem TrigWhen.summonedBy_firesOn (how : SpHow) (ev : TrigEvent) :
    TrigWhen.firesOn (.summonedBy how) ev = true ↔ ev = .specialSummon how := by
  cases ev with
  | specialSummon h => simp only [TrigWhen.firesOn, beq_iff_eq, TrigEvent.specialSummon.injEq]; exact eq_comm
  | _ => simp [TrigWhen.firesOn]

/-- 别的方法特殊召唤成功的话，这样的效果不诱发 -/
theorem Monster.fires_summonedBy (m : Monster) (side : Side) (t : TrigAbility) (how how' : SpHow)
    (ht : m.spec.trigger = some t) (hw : t.when = .summonedBy how) (hne : how' ≠ how) :
    m.fires side (.specialSummon how') = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn, hne.symm]

/-- **「这张卡的攻击力上升」**：连锁上的这一环记着发动效果的怪兽自己，不看对象 -/
theorem TrigEffect.selfRef_grow (g : Grow) (mon : Option Nat) (r : Option Ref) :
    (TrigEffect.grow g).selfRef mon r = mon.map .monster := rfl

/-- 攻击力正好上升 `k` -/
theorem Monster.grown_atk (m : Monster) (g : Grow) (k : Nat) (h : g.up = true) :
    (m.grown g k).atkBonus = m.atkBonus + k ∧ (m.grown g k).atkLoss = m.atkLoss := by
  simp [Monster.grown, h]

/-- 「这张卡的攻击力下降」正好下降 `k` -/
theorem Monster.grown_atk_down (m : Monster) (g : Grow) (k : Nat) (h : g.up = false) :
    (m.grown g k).atkLoss = m.atkLoss + k ∧ (m.grown g k).atkBonus = m.atkBonus := by
  simp [Monster.grown, h]

/-- 守备力只在效果写着守备力的时候变化 -/
theorem Monster.grown_dfn (m : Monster) (g : Grow) (k : Nat) (h : g.dfn = false) :
    (m.grown g k).defBonus = m.defBonus ∧ (m.grown g k).defLoss = m.defLoss := by
  cases hu : g.up <;> simp [Monster.grown, h, hu]

/-- **效果无效的话，这张卡自己的效果给的攻击力变化消失**：和从来没有上升过（下降过）再无效一样
（ygopro 的 `RESET_DISABLE`） -/
theorem Monster.negate_grown (m : Monster) (g : Grow) (k : Nat) (h : g.mat = false) :
    (m.grown g k).negate = m.negate := by
  cases hu : g.up <;>
    simp only [Monster.grown, Monster.negate, Monster.orig, hu, h, Nat.add_sub_add_right, ↓reduceIte,
      Bool.false_eq_true]

/-- **别的卡给的攻击力变化，效果无效了还在**（没有自己的效果给的变化的怪兽） -/
theorem Monster.negate_raised (m : Monster) (r : Raise) (k : Nat) (h : m.own = {}) :
    (m.raised r k).negate = m.negate.raised r k := by
  cases hu : r.up <;> simp [Monster.raised, Monster.negate, Monster.orig, h, hu]

/-- 「……怪兽全部攻击力上升」：攻击力正好上升 `k` -/
theorem Monster.raised_atk (m : Monster) (r : Raise) (k : Nat) (h : r.up = true) :
    (m.raised r k).atkBonus = m.atkBonus + k ∧ (m.raised r k).atkLoss = m.atkLoss := by
  simp [Monster.raised, h]

/-- **「这张卡的攻击力上升」只改变发动效果的怪兽**：编号不同的怪兽都不变 -/
theorem State.resolve_grow_other (s : State) (who side : Side) (g : Grow) (id : Nat) (m : Monster)
    (hm : m ∈ (s.player side).monsters) (hne : m.id ≠ id) :
    m ∈ ((s.resolve who (.grow g) (some (.monster id))).player side).monsters := by
  cases side <;>
    · simp only [State.resolve, State.updateMonster, State.modifyPlayer, State.player] at hm ⊢
      exact List.mem_map.mpr ⟨m, hm, by simp [hne]⟩

/-- 结算时发动效果的怪兽已经不在场上（那一环记着的是空的）的话，什么也不改变 -/
theorem State.resolve_grow_gone (s : State) (who : Side) (g : Grow) : s.resolve who (.grow g) none = s := rfl

/-- 不看攻击力、效果能不能无效的话（`Raise.minAtk` 是 0，`Raise.live` 为假），满足 `Raise.f` 的怪兽都变化 -/
theorem State.raiseHits_of (s : State) (who side : Side) (q : Raise) (h : q.minAtk = 0) (hl : q.live = false) :
    s.raiseHits who q side = q.f.matches who side := by
  funext m
  simp [State.raiseHits, h, hl]

/-- **冥王结界波**：效果已经无效的怪兽、没有效果的怪兽不算（场上只有这样的怪兽的话不能发动） -/
theorem State.raiseHits_dead (s : State) (who side : Side) (q : Raise) (m : Monster) (hl : q.live = true)
    (h : m.base.isSome ∨ m.spec.normal = true ∨ m.spec.plain = true) : s.raiseHits who q side m = false := by
  rcases h with h | h | h
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    simp [State.raiseHits, hl, Monster.live, hb]
  · simp [State.raiseHits, hl, Monster.live, h]
  · simp [State.raiseHits, hl, Monster.live, h]

/-- **黑魔导幻像**：「攻击力 2000 以上的」看的是现在的攻击力 -/
theorem State.raiseHits_weak (s : State) (who side : Side) (q : Raise) (m : Monster) (h : s.atkOf side m < q.minAtk) :
    s.raiseHits who q side m = false := by
  simp [State.raiseHits, Nat.not_le.2 h]

/-- **「……怪兽全部攻击力上升」**：自己场上满足条件的怪兽都变化，别的都不变；数值是变化之前算好的（`State.raiseBy`） -/
theorem State.resolve_raise_monsters (s : State) (who : Side) (q : Raise) (hm : q.mine = true) (ho : q.opp = false)
    (r : Option Ref) :
    ((s.resolve who (.raise q) r).player who).monsters =
        (s.player who).monsters.map
          (fun m => if s.raiseHits who q who m then Monster.raisedBy who q (s.raiseBy who q) m else m) ∧
      (s.resolve who (.raise q) r).player who.other = s.player who.other := by
  cases who <;> simp [State.resolve, hm, ho, State.updateMonsters, State.modifyPlayer, State.player, Side.other]

/-- **魔法卡「……怪兽全部攻击力上升」**：场上没有满足条件的怪兽的话不能发动 -/
theorem State.refFor_raise_none (s : State) (who : Side) (q : Raise) (hn : q.need = true)
    (h1 : ∀ m ∈ (s.player who).monsters, s.raiseHits who q who m = false)
    (h2 : ∀ m ∈ (s.player who.other).monsters, s.raiseHits who q who.other m = false) (t : Option Target) :
    s.refFor who (.raise q) t = none := by
  have a1 : (s.player who).monsters.any (s.raiseHits who q who) = false := by
    simpa [List.any_eq_false] using h1
  have a2 : (s.player who.other).monsters.any (s.raiseHits who q who.other) = false := by
    simpa [List.any_eq_false] using h2
  rcases t with _ | t
  · simp [State.refFor, State.raiseOk, hn, a1, a2]
  · cases t <;> rfl

/-- **怪兽的必发效果「……怪兽全部攻击力上升」**：没有满足条件的怪兽也发动 -/
theorem State.refFor_raise_forced (s : State) (who : Side) (q : Raise) (hn : q.need = false) :
    s.refFor who (.raise q) none = some none := by
  simp [State.refFor, State.raiseOk, hn]

/-- **「把这张卡以外的……解放」**：不能解放发动效果的怪兽自己 -/
theorem State.ignTributesOk_others (s : State) (i n : Nat) (f : MonsterFilter) (ts : List Nat)
    (hf : f.others = true) (h : s.ignTributesOk i (.tribute n f) ts = true) : i ∉ ts := by
  simp only [State.ignTributesOk, hf, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h.2

/-! ## 不能直接攻击的怪兽（`MonsterSpec.noDirect`） -/

/-- **「这张卡不能直接攻击」**：对方场上没有怪兽、装备着可以直接攻击的卡也不能直接攻击 -/
theorem State.canDirect_barred (s : State) (a : Monster) (h : a.directBarred = true) : s.canDirect a = false := by
  simp [State.canDirect, h]

/-- **No.17 海恶龙**：有超量素材的时候没有这个限制 -/
theorem Monster.directBarred_mats (m : Monster) (h : m.spec.noDirect = some .bare) :
    m.directBarred = m.xyzMats.isEmpty := by
  simp [Monster.directBarred, h]

/-- 效果无效的怪兽没有这个限制 -/
theorem Monster.directBarred_negate (m : Monster) : m.negate.directBarred = false := rfl

/-! ## 攻击力·守备力变成某个数值（`Effect.setStat`，`Monster.fatk`、`Monster.batk`） -/

/-- 「攻击力变成……」之后，上升下降都从变成的数值算起，之前直到回合结束的上升（突进）和下降都清零 -/
theorem Monster.fixAtk_start (m : Monster) (x : Fix) :
    (m.fixAtk x).startAtk = x.n ∧ (m.fixAtk x).atkBonus = 0 ∧ (m.fixAtk x).atkLoss = 0 := ⟨rfl, rfl, rfl⟩

/-- **后变成的数值代替先变成的** -/
theorem Monster.fixAtk_fixAtk (m : Monster) (x y : Fix) : (m.fixAtk x).fixAtk y = m.fixAtk y := rfl

/-- **先上升、后变成**：之前的上升（下降）不再算 -/
theorem Monster.fixAtk_raised (m : Monster) (r : Raise) (k : Nat) (x : Fix) (hd : r.dfn = false) :
    (m.raised r k).fixAtk x = m.fixAtk x := by
  cases hu : r.up <;> simp [Monster.raised, Monster.fixAtk, hd, hu]

/-- **先变成、后上升**：之后的上升照样加上去 -/
theorem Monster.raised_fixAtk (m : Monster) (r : Raise) (k : Nat) (x : Fix) (hu : r.up = true) :
    ((m.fixAtk x).raised r k).startAtk = x.n ∧ ((m.fixAtk x).raised r k).atkBonus = k := by
  simp [Monster.raised, Monster.fixAtk, Monster.startAtk, hu]

/-- **效果无效的话，自己的效果给自己变成的攻击力消失**（英豪冠军 断钢剑王；ygopro 的 `effect::is_available`） -/
theorem Monster.negate_fixAtk_own (m : Monster) (x : Fix) (h : x.own = true) : (m.fixAtk x).negate.fatk = none := by
  simp [Monster.negate, Monster.fixAtk, Option.filter, h]

/-- **别的卡变成的攻击力，效果无效了还在** -/
theorem Monster.negate_fixAtk (m : Monster) (x : Fix) (h : x.own = false) : (m.fixAtk x).negate.fatk = some x := by
  simp [Monster.negate, Monster.fixAtk, Option.filter, h]

/-- **「攻击力变成 `n`」** -/
theorem State.setVals_const (s : State) (side : Side) (z : SetStat) (m : Monster) (n : Nat) (hv : z.val = .const n)
    (ha : z.atk = true) : (s.setVals side z m).startAtk = n := by
  cases hd : z.dfn <;> simp [State.setVals, hv, ha, hd, SetVal.eval, Monster.fixAtk, Monster.fixDfn, Monster.startAtk]

/-- **「攻击力变成一半」**：现在的攻击力的一半，小数进位 -/
theorem State.setVals_half (s : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .half)
    (ha : z.atk = true) : (s.setVals side z m).startAtk = (s.atkOf side m + 1) / 2 := by
  cases hd : z.dfn <;> simp [State.setVals, hv, ha, hd, SetVal.eval, Monster.fixAtk, Monster.fixDfn, Monster.startAtk]

/-- **「攻击力变成 2 倍」**：现在的攻击力的 2 倍 -/
theorem State.setVals_double (s : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .double)
    (ha : z.atk = true) : (s.setVals side z m).startAtk = s.atkOf side m * 2 := by
  cases hd : z.dfn <;> simp [State.setVals, hv, ha, hd, SetVal.eval, Monster.fixAtk, Monster.fixDfn, Monster.startAtk]

/-- **「攻击力变成原本攻击力的 `k` 倍」**：和现在的攻击力没有关系 -/
theorem State.setVals_orig (s : State) (side : Side) (z : SetStat) (m : Monster) (k : Nat) (hv : z.val = .orig k)
    (ha : z.atk = true) : (s.setVals side z m).startAtk = s.origAtkOf side m * k := by
  cases hd : z.dfn <;> simp [State.setVals, hv, ha, hd, SetVal.eval, Monster.fixAtk, Monster.fixDfn, Monster.startAtk]

/-- 原本的攻击力已经变成 `n`（收缩、紫炎）的话就是 `n`：「原本的攻击力变成……的数量 × `n`」的（无限恐龙）不再算 -/
theorem State.origAtkOf_batk (s : State) (side : Side) {m : Monster} {n : Nat} (h : m.batk = some n) :
    s.origAtkOf side m = n := by
  cases hp : m.spec.atkPer with
  | none => simp [State.origAtkOf, Monster.origAtk, h, hp]
  | some p => cases hb : p.base <;> simp [State.origAtkOf, State.atkPerBonus, Monster.origAtk, h, hp, hb]

theorem State.origDfnOf_bdfn (s : State) (side : Side) {m : Monster} {n : Nat} (h : m.bdfn = some n) :
    s.origDfnOf side m = n := by
  cases hp : m.spec.atkPer with
  | none => simp [State.origDfnOf, Monster.origDfn, h, hp]
  | some p => cases hb : p.base <;> simp [State.origDfnOf, State.defPerBonus, Monster.origDfn, h, hp, hb]

/-- **攻击力和守备力交换**（娱乐伙伴 鞭子蛇）：都是现在的数值 -/
theorem State.setVals_swap (s : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .swap) :
    (s.setVals side z m).startAtk = s.defOf side m ∧ (s.setVals side z m).startDfn = s.atkOf side m := by
  simp [State.setVals, hv, Monster.fixAtk, Monster.fixDfn, Monster.startAtk, Monster.startDfn]

/-- **原本的攻击力和守备力交换**（右手持盾左手持剑）：上升下降都不变，之前「变成……」的不再算 -/
theorem State.setVals_swapOrig (s : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .swapOrig) :
    let m' := s.setVals side z m
    m'.startAtk = s.origDfnOf side m ∧ m'.startDfn = s.origAtkOf side m ∧ m'.atkBonus = m.atkBonus ∧
      m'.atkLoss = m.atkLoss := by
  simp [State.setVals, hv, Monster.startAtk, Monster.startDfn, Monster.origAtk, Monster.origDfn]

/-- 交换两次就换回来了 -/
theorem State.setVals_swapOrig_twice (s t : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .swapOrig) :
    let m' := t.setVals side z (s.setVals side z m)
    m'.origAtk = s.origAtkOf side m ∧ m'.origDfn = s.origDfnOf side m := by
  simp only [State.setVals, hv]
  exact ⟨State.origDfnOf_bdfn _ _ rfl, State.origAtkOf_batk _ _ rfl⟩

/-- **收缩**：原本的攻击力变成一半，上升下降都不变；之前「攻击力变成……」的不再算（限制解除之后再收缩，攻击力从
原本的一半算起） -/
theorem State.setVals_halfOrig (s : State) (side : Side) (z : SetStat) (m : Monster) (hv : z.val = .halfOrig)
    (ha : z.atk = true) :
    let m' := s.setVals side z m
    m'.origAtk = (s.origAtkOf side m + 1) / 2 ∧ m'.startAtk = (s.origAtkOf side m + 1) / 2 ∧
      m'.atkBonus = m.atkBonus ∧ m'.atkLoss = m.atkLoss := by
  simp [State.setVals, hv, ha, Monster.origAtk, Monster.startAtk]

/-- 里侧表示的怪兽不变化（结算时才看：ygopro 的 `IsFaceup`） -/
theorem State.setMon_faceDown (s : State) (who side : Side) (z : SetStat) (m : Monster) (h : m.faceUp = false) :
    s.setMon who side z m = m := by
  simp [State.setMon, h]

/-- **没有守备力的连接怪兽不受攻守交换的影响** -/
theorem State.setMon_link (s : State) (who side : Side) (z : SetStat) (m : Monster) (hz : z.needsDef = true)
    (h : m.spec.isLink = true) : s.setMon who side z m = m := by
  simp [State.setMon, hz, h]

/-- 结算时再看一次的效果（`SetStat.again`）：已经不能变化的话（`SetStat.still`）什么也不做 -/
theorem State.setMon_again (s : State) (who side : Side) (z : SetStat) (m : Monster) (hz : z.again = true)
    (h : z.still (s.atkOf side m) m.level = false) : s.setMon who side z m = m := by
  simp [State.setMon, hz, h]

/-- `SetStat.still`：「攻击力变成 0，那之后效果无效」的攻击力已经是 0 的话不能再变化；「等级下降 `k` 星」的
等级不大于 `k` 的话不能再变化（缓存猫娃L2，这时也不特殊召唤：`State.riseBody_first`） -/
theorem SetStat.still_eq (z : SetStat) (a l : Nat) :
    (z.lv = none → z.still 0 l = false) ∧ ∀ k, z.lv = some (.op (.down k)) → z.still a l = decide (k < l) :=
  ⟨fun h => by simp [SetStat.still, h], fun k h => by simp [SetStat.still, h]⟩

/-- **「攻击力变成 0」的效果不能以攻击力已经是 0 的怪兽为对象**（`SetStat.nonzero`；ygopro 的 `aux.nzatk`） -/
theorem State.setHits_zero (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (m : Monster)
    (hz : z.nonzero = true) (hv : z.val = .const 0) (h : s.atkOf side m = 0) : s.setHits who side z f m = false := by
  simp [State.setHits, hz, hv, h, SetVal.moves]

/-- 能选作对象的都是表侧表示、满足条件的怪兽 -/
theorem State.refFor_setStat (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (i : Nat) (r : Option Ref)
    (hw : z.who = .one f) (h : s.refFor who (.setStat z) (some (.monster side i)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ m.faceUp = true ∧ s.setHits who side z f m = true ∧
      r = some (.monster m.id) := by
  simp only [State.refFor, hw] at h
  split at h
  · rename_i f' m hf hm
    cases hf
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨m, hm, hc.1, hc.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- **「自己场上的……全部的攻击力变成……」**：对方场上的怪兽不变 -/
theorem State.applySet_all_mine (s : State) (who : Side) (z : SetStat) (f : MonsterFilter) (need : Bool)
    (r : Option Ref) (hw : z.who = .all true false f need) :
    ((s.applySet who z r).player who).monsters =
        (s.player who).monsters.map (fun m => if f.matches who who m then s.setMon who who z m else m) ∧
      (s.applySet who z r).player who.other = s.player who.other := by
  cases who <;> simp [State.applySet, hw, State.updateMonsters, State.modifyPlayer, State.player, Side.other]

/-- **对象已经不在场上的话什么也不变**（`Effect.setStat` 记着的对象是空的） -/
theorem State.applySet_gone (s : State) (who : Side) (z : SetStat) (f : MonsterFilter) (hw : z.who = .one f) :
    s.applySet who z none = s := by
  simp [State.applySet, hw]

/-- **「这张卡的攻击力变成那只怪兽的攻击力」**：对象自己不变，变的是发动效果的怪兽 -/
theorem State.applySet_copy (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (t x : Nat) (m : Monster)
    (hw : z.who = .one f) (hb : z.both = false) (hc : z.copy = true) (hf : s.findMon t = some (side, m))
    (hu : m.faceUp = true) :
    s.applySet who z (some (.cards [t, x])) =
      (s.updateMonster .mine x (s.setSelf side z m)).updateMonster .opp x (s.setSelf side z m) := by
  simp [State.applySet, hw, hb, hc, hf, hu]

/-- **以自己为对象的「攻击力变成……」是自己的效果给自己的**（电控魔术师、No.94 极冰姬 晶零；`SetStat.own`）：这一环记着的
对象 `t` 就是发动的怪兽时才算，以别的怪兽为对象的话那只怪兽的效果被无效也还在 -/
theorem State.applySet_own (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (t x : Nat) (m : Monster)
    (hw : z.who = .one f) (hb : z.both = false) (hc : z.copy = false) (hg : z.gain = false)
    (hf : s.findMon t = some (side, m)) (hu : m.faceUp = true) :
    s.applySet who z (some (.cards [t, x])) =
      s.updateMonster side t (s.setMon who side { z with own := z.own && t == x }) := by
  simp [State.applySet, hw, hb, hc, hg, hf, hu]

/-- 等级变化不改变现在的攻击力 -/
@[simp] theorem Monster.relevel_startAtk (m : Monster) (o : Option LvOp) (own : Bool) :
    (m.relevel o own).startAtk = m.startAtk := by
  unfold Monster.relevel; split <;> rfl

/-- 变成对象现在的攻击力 -/
theorem State.setSelf_copy (s : State) (side : Side) (z : SetStat) (m x : Monster) (hx : x.faceUp = true)
    (hc : z.copy = true) (ha : z.atk = true) (hv : z.val = .same) :
    (s.setSelf side z m x).startAtk = s.atkOf side m := by
  have h : (s.setSelf side z m x).startAtk = (if z.dfn then
      (x.fixAtk { n := s.atkOf side m, seen := s.upIds x, own := z.own }).fixDfn
        { n := s.defOf side m, seen := s.upIds x, own := z.own }
      else x.fixAtk { n := s.atkOf side m, seen := s.upIds x, own := z.own }).startAtk := by
    simp [State.setSelf, hx, hc, ha, hv]
  rw [h]
  cases z.dfn <;> rfl

/-- **暗叛逆超量龙**：对象的攻击力变成一半，这张卡的攻击力上升同样的数值 -/
theorem State.setSelf_gain (s : State) (side : Side) (z : SetStat) (m x : Monster) (hx : x.faceUp = true)
    (hc : z.copy = false) (hv : z.val = .half) :
    (s.setSelf side z m x).atkBonus = x.atkBonus + (s.atkOf side m + 1) / 2 := by
  simp [State.setSelf, hx, hc, hv, SetVal.eval]

/-! ## 看墓地的发动条件（`Card.ifGrave`、`ProcCond.graveOnly`）和只在主要阶段的诱发即时效果 -/

/-- **「自己墓地没有陷阱卡的场合才能发动」**（狡猾的落穴）：自己墓地有这样的卡的话条件不成立 -/
theorem State.condOk_graveNone (s : State) (who : Side) (c : Card) (k : GraveCond) (hc : c.ifGrave = some k)
    (ho : k.opp = false) (hm : k.most = some 0) (x : Card) (hx : x ∈ (s.player who).grave)
    (hf : k.f.matches x.lying = true) : s.condOk who c = false := by
  have h : 0 < (s.player who).grave.countP (k.f.matches ·.lying) := List.countP_pos_iff.mpr ⟨x, hx, hf⟩
  have : k.holds s who = false := by
    simp only [GraveCond.holds, ho, hm, Option.all_some, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    exact Or.inr (by omega)
  simp [State.condOk, hc, this]

/-- **「对方墓地有 `n` 张以上卡的场合才能发动」**（墓地墓地的怨恨） -/
theorem GraveCond.holds_least (k : GraveCond) (s : State) (who : Side) (ho : k.opp = true) (hm : k.most = none) :
    k.holds s who = decide (k.least ≤ (s.player who.other).grave.countP (k.f.matches ·.lying)) := by
  simp [GraveCond.holds, ho, hm]

/-- **上弦式神**：自己墓地没有怪兽的话不能用召唤规则特殊召唤 -/
theorem State.procCond_graveOnly_empty (s : State) (f : CardFilter) (h : ∀ c ∈ s.me.grave, c.isMonster = false) :
    s.procCond (.graveOnly f) = false := by
  have : s.me.grave.any (·.isMonster) = false := by simpa [List.any_eq_false] using h
  simp [State.procCond, this]

/-- 自己墓地有一只不满足条件的怪兽也不能 -/
theorem State.procCond_graveOnly_other (s : State) (f : CardFilter) (c : Card) (hc : c ∈ s.me.grave)
    (hm : c.isMonster = true) (hf : f.matches c.lying = false) : s.procCond (.graveOnly f) = false := by
  have : (s.me.grave.all fun c => !c.isMonster || f.matches c.lying) = false := by
    rw [List.all_eq_false]
    exact ⟨c, hc, by simp [hm, hf]⟩
  simp only [State.procCond, this, Bool.and_false]

/-- **「双方的主要阶段」的诱发即时效果**（娱乐伙伴 鞭子蛇）在战斗阶段不能发动 -/
theorem State.quickOk_mainOnly (s : State) (who : Side) (m : Monster) (q : QuickAbility) (hq : q.mainOnly = true)
    (h : s.phase = .battle) : s.quickOk who m q = false := by
  simp [State.quickOk, hq, h]

/-- **「极神」或「极星」怪兽**：两个系列都可以（`MonsterFilter.orSeries`） -/
theorem MonsterFilter.matches_orSeries (f : MonsterFilter) (who side : Side) (m : Monster) (a b : String)
    (ha : f.series = some a) (hb : f.orSeries = some b) (h : f.matches who side m = true) :
    a ∈ m.series ∨ b ∈ m.series := by
  simp only [MonsterFilter.matches, ha, hb, Bool.and_eq_true, Bool.or_eq_true, Option.any_some, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

/-! ## 出场方法决定的原本攻击力·守备力（`Monster.made`）、按张数和等级算的「?」 -/

/-- 解放得够的话原本的数值不变（炮手龙解放 2 只上级召唤还是 2800） -/
theorem State.madeBy_tribute {s : State} {c : Card} {spec : MonsterSpec} {ts : List Nat}
    (h : s.tributeOk c spec.level ts = true) : s.madeBy c spec ts = none := by
  simp [State.madeBy, h]

/-- 5 星以上的怪兽不解放的话是 `MonsterSpec.madeStat` -/
theorem State.madeBy_free {s : State} {c : Card} {spec : MonsterSpec} (hl : 5 ≤ spec.level) :
    s.madeBy c spec [] = spec.madeStat := by
  simp [State.madeBy, State.tributeOk_nil hl]

/-- **不用解放召唤、盖放的怪兽**：5 星以上的怪兽不解放就通常召唤、盖放了的话，自己场上最后多了这只怪兽，它原本的
攻击力·守备力变成 `MonsterSpec.madeStat`（炮手龙 1400/1000、地狱大百足 1300；没写的话不变） -/
theorem State.normalSummon_made {s x : State} {i : Nat} {pos : Position} {c : Card} {spec : MonsterSpec}
    (h : s.normalSummon i [] pos = some x) (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec)
    (hl : 5 ≤ spec.level) (hg : spec.gemini = false) :
    ∃ ms m, x.me.monsters = ms ++ [m] ∧ m.pos = pos ∧ m.spec = spec ∧ m.made = spec.madeStat := by
  unfold State.normalSummon at h
  rw [hc] at h
  have hd : ∀ m : Monster, m.spec = spec → m.doze = m := fun m hm => Monster.doze_eq m (by rw [hm]; exact hg)
  simp only [hk, State.madeBy_free hl, hd] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      split <;> (try split) <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    · contradiction
  · contradiction

/-- **出场方法决定的数值**：没有别的「原本的攻击力变成……」的话，就是场上的原本攻击力 -/
theorem Monster.origAtk_made {m : Monster} {a d : Nat} (hm : m.made = some (a, d)) (hb : m.batk = none) :
    m.origAtk = a := by
  simp [Monster.origAtk, hm, hb]

theorem Monster.origDfn_made {m : Monster} {a d : Nat} (hm : m.made = some (a, d)) (hb : m.bdfn = none) :
    m.origDfn = d := by
  simp [Monster.origDfn, hm, hb]

/-- **炮手龙的效果无效了就变回原本的数值**（禁忌的圣杯：1400 变成 2800，再上升 400）：ygopro 的 `RESET_DISABLE` -/
theorem Monster.negate_made (m : Monster) (hb : m.batk = none) (hd : m.bdfn = none) :
    m.negate.origAtk = m.spec.atk ∧ m.negate.origDfn = m.spec.dfn := by
  simp [Monster.negate, Monster.origAtk, Monster.origDfn, MonsterSpec.strip, hb, hd]

/-- **变成里侧表示也变回去**（ygopro 的 `RESET_TURN_SET`；月之书的 `Effect.toFaceDown` 也一样） -/
theorem Monster.turnSet_made (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.made = none := by
  simp [Monster.turnSet, hf, hc, Monster.doze_made]

/-- **怒怒怒机器人**：「不能通常召唤，可以盖放」的怪兽不能通常召唤；盖放（`MonsterSpec.normalOk` 成立）不受影响 -/
theorem State.normalSummon_setOnly {s : State} {i : Nat} {ts : List Nat} {c : Card} {spec : MonsterSpec}
    (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (h : spec.setOnly = true) :
    s.normalSummon i ts .attack = none := by
  unfold State.normalSummon
  simp [hc, hk, MonsterSpec.normalOk, h]

/-- **对流气圈鸟**：解放的怪兽里有别的种族的话，不能通常召唤也不能盖放 -/
theorem State.normalSummon_tributeRace {s : State} {i : Nat} {ts : List Nat} {pos : Position} {c : Card}
    {spec : MonsterSpec} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (h : spec.tributeRaces ≠ [])
    {m : Monster} (hm : m ∈ pickIdxs ts s.me.monsters) (hr : m.spec.race ∉ spec.tributeRaces) :
    s.normalSummon i ts pos = none := by
  have h1 : (pickIdxs ts s.me.monsters).all (fun m => spec.tributeRaces.contains m.spec.race) = false := by
    rw [Bool.eq_false_iff]
    intro ha
    have := List.all_eq_true.1 ha m hm
    simp [hr] at this
  have h2 : spec.normalOk pos (pickIdxs ts s.me.monsters) = false := by
    simp only [MonsterSpec.normalOk, h1, Bool.or_false]
    simp [h]
  unfold State.normalSummon
  simp [hc, hk, h2]

/-- **「可以不用解放作召唤·盖放」的炮手龙**：盖放也可以不解放（`MonsterSpec.freeSet`，和 `State.set_not_free` 相反） -/
theorem State.summonOk_freeSet {s : State} {c : Card} {spec : MonsterSpec} (hs : spec.freeSet = true)
    (hf : s.freeSummonOk spec = true) (pos : Position) : s.summonOk c spec pos [] = true := by
  simp [State.summonOk, hs, hf]

/-- **自己的基本分在 `n` 以下**（茫漠的死者：2000） -/
theorem State.procCond_lpAtMost (s : State) (n : Nat) : s.procCond (.lpAtMost n) = decide (s.me.lp ≤ n) := rfl

/-- 不是「原本的攻击力变成……的数量 × `n`」的怪兽，原本的攻击力就是 `Monster.origAtk` -/
theorem State.origAtkOf_of (s : State) (side : Side) {m : Monster} (h : m.spec.atkPer.any (·.base) = false) :
    s.origAtkOf side m = m.origAtk := by
  simp [State.origAtkOf, h]

/-- **无限恐龙**：原本的攻击力按张数算（`StatPer.base`），收缩变成的是它的一半（`State.setVals_halfOrig`） -/
theorem State.origAtkOf_base (s : State) (side : Side) {m : Monster} {p : StatPer} (h : m.spec.atkPer = some p)
    (hf : m.faceUp = true) (hd : p.down = false) (hn : p.noAtk = false) (hb : p.base = true)
    (hm : m.batk = none) : s.origAtkOf side m = m.origAtk + p.n * s.perCount side m p := by
  simp [State.origAtkOf, State.atkPerBonus, h, hf, hd, hn, hb, hm]

/-- **失落守护者**：原本的守备力按张数算，攻击力不变（`StatPer.noAtk`） -/
theorem State.atkPerBonus_noAtk (s : State) (side : Side) {m : Monster} {p : StatPer} (h : m.spec.atkPer = some p)
    (hn : p.noAtk = true) {z : List Nat} : s.atkPerBonus side m z = 0 := by
  simp [State.atkPerBonus, h, hn]

/-- **命运女郎**：数的是这张卡自己现在的等级（`StatPer.me`、`StatPer.sum`） -/
theorem State.perCount_me (s : State) (side : Side) (m : Monster) (f : CardFilter) (n : Nat) :
    s.perCount side m { f, n, me := true, sum := some .level } = m.level := by
  simp [State.perCount, StatSum.of]

/-- **计算器人**：自己场上表侧表示的怪兽的等级合计（超量怪兽、连接怪兽没有等级，算 0） -/
theorem State.perCount_levels (s : State) (side : Side) (m : Monster) (n : Nat) :
    s.perCount side m { f := { sort := .any }, n, myField := true, sum := some .level } =
      (((s.player side).monsters.filter fun x => x.faceUp && CardFilter.matches { sort := .any } x.seen).map
        Monster.level).sum := by
  have h : StatSum.level.of = Monster.level := rfl
  simp [State.perCount, h]

/-- **寄生体 壁虱**：只数双方场上的衍生物（`StatPer.tokens`） -/
theorem State.perCount_tokens (s : State) (side : Side) (m : Monster) (f : CardFilter) (n : Nat)
    (h : ∀ w, ∀ x ∈ (s.player w).monsters, x.token = false) :
    s.perCount side m { f, n, myField := true, oppField := true, tokens := true } = 0 := by
  have h0 : ∀ w, (s.player w).monsters.countP (fun x => x.faceUp && f.matches x.seen && x.token) = 0 := fun w =>
    List.countP_eq_zero.mpr fun x hx => by simp [h w x hx]
  simp [State.perCount, h0]

/-- **「原本的攻击力变成 `n`」**（紫炎：2000）：上升下降都不变，之前「变成……」的数值不再算 -/
theorem State.setVals_origTo (s : State) (side : Side) (z : SetStat) (m : Monster) {n : Nat} (hv : z.val = .origTo n)
    (ha : z.atk = true) :
    let m' := s.setVals side z m
    m'.startAtk = n ∧ m'.origAtk = n ∧ m'.atkBonus = m.atkBonus ∧ m'.atkLoss = m.atkLoss := by
  simp [State.setVals, hv, ha, Monster.startAtk, Monster.origAtk]

/-- **紫炎**：结算时对象现在的攻击力已经是 2000 以上的话什么也不做（`SetStat.below`） -/
theorem State.setMon_below (s : State) (who side : Side) (z : SetStat) (m : Monster) {n : Nat} (hb : z.below = some n)
    (h : n ≤ s.atkOf side m) : s.setMon who side z m = m := by
  have : ¬ s.atkOf side m < n := by omega
  simp [State.setMon, hb, this]

/-- **攻击力是「?」的怪兽不满足「攻击力 `n` 以下」**（三眼怪不能检索红莲魔兽 塔·伊沙），虽然在场上原本的攻击力是 0 -/
theorem CardFilter.monsterOk_anyAtk {f : CardFilter} {spec : MonsterSpec} {n : Nat} (h : f.maxAtk = some n)
    (ho : f.orAny = false) (ha : spec.anyAtk = true) : f.monsterOk spec = false := by
  simp [CardFilter.monsterOk, h, ho, ha]

/-- 守备力是「?」的怪兽不满足「守备力 `n` 以下」（黑森林的魔女） -/
theorem CardFilter.monsterOk_anyDfn {f : CardFilter} {spec : MonsterSpec} {n : Nat} (h : f.maxDef = some n)
    (ha : spec.anyDfn = true) : f.monsterOk spec = false := by
  simp [CardFilter.monsterOk, h, ha]

/-- **「不能从卡组特殊召唤」**（深夜急行骑士、玩具骑士，`MonsterSpec.noSpDeck`）：从卡组特殊召唤的效果选不到 -/
theorem State.pickMonster_noSpDeck (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d rit : Bool) {c : Card} (hc : (s.player who).deck[i]? = some c) (h : c.fromDeckOk = false) :
    s.pickMonster who true f pos i d rit = none := by
  simp [State.pickMonster, hc, h]

/-- 从手卡特殊召唤不受影响 -/
theorem State.pickMonster_hand (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat)
    (d rit : Bool) {c : Card} (hc : (s.player who).hand[i]? = some c) :
    s.pickMonster who false f pos i d rit =
      if f.matches c && c.canCall rit && Position.allows pos d &&
        decide (mainCount (s.player who).monsters < maxMonsters) && s.maySpecial who c .effect then
        some (.card false c d) else none := by
  simp [State.pickMonster, hc]

/-- **猫鲨**：没有原本是水属性的超量素材的话，「不会被战斗破坏」不成立（`BattleProof.matAttr`） -/
theorem BattleProof.holds_matAttr (p : BattleProof) (s : State) (side : Side) (m : Monster) (foe : Nat)
    {a : Attribute} (ha : p.matAttr = some a)
    (h : ∀ x ∈ m.xyzMats, ∀ spec, x.1.kind = .monster spec → spec.attr ≠ a) : p.holds s side m foe = false := by
  have : (m.xyzMats.any fun x =>
      match x.1.kind with
      | .monster spec => spec.attr == a
      | _ => false) = false := by
    rw [List.any_eq_false]
    intro x hx
    cases hk : x.1.kind with
    | monster spec => simpa using h x hx spec hk
    | _ => simp
  simp only [BattleProof.holds, ha, Option.all_some]
  exact Bool.and_eq_false_iff.2 (Or.inr this)

/-! ## 不能成为效果的对象、不会被效果破坏（保护：`Ward`） -/

/-- 取对象的效果（`Effect.aims`：ygopro 的 `EFFECT_FLAG_CARD_TARGET`）就是对象写在动作里的效果（`Effect.targeted`），
加上以攻击的怪兽、召唤的怪兽为对象的效果（`Effect.aimsEvent`：炸裂装甲、魔法筒、落穴） -/
theorem Effect.aims_eq (e : Effect) : e.aims = (e.targeted || e.aimsEvent) := by
  cases e with
  | ward to w => cases to <;> rfl
  | setStat z => simp [Effect.aims, Effect.targeted, Effect.aimsEvent]
  | _ => rfl

/-- **只对对方的效果的保护**（威风妖怪·狸）挡不住自己的效果 -/
theorem Ward.stops_own (w : Ward) (owner : Side) (x : Source) (hw : w.foe = true) (h : x.who = owner) :
    w.stops owner x = false := by
  simp [Ward.stops, hw, h]

/-- **只对几种卡的效果的保护**（异次元龙、翡翠骑士）挡不住别的卡的效果 -/
theorem Ward.stops_kind (w : Ward) (owner : Side) (x : Source) (hw : w.kinds ≠ []) (h : x.kind ∉ w.kinds) :
    w.stops owner x = false := by
  simp [Ward.stops, hw, h]

/-- **只对不取对象的效果的保护**（异次元龙）挡不住取对象的效果 -/
theorem Ward.stops_loose (w : Ward) (owner : Side) (x : Source) (hw : w.loose = true) (h : x.aims = true) :
    w.stops owner x = false := by
  simp [Ward.stops, hw, h]

/-- 没有任何保护：双方的怪兽没有效果给的保护，双方也没有「这回合自己场上的……」，场上没有给保护的怪兽、魔法·陷阱卡的话，
谁都没有保护 -/
theorem State.warded_none {s : State} (h1 : ∀ side, ∀ m ∈ (s.player side).monsters, m.wards = [] ∧ m.spec.shields = [])
    (h2 : ∀ side, (s.player side).shelters = [])
    (h3 : ∀ side, ∀ c ∈ (s.player side).spellTraps, ∀ f w, Aura.ward f w ∉ c.card.kind.auras) (side : Side)
    (m : Monster) (hm : m ∈ (s.player side).monsters) (p : Ward → Side → Bool) : s.warded side m p = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [State.warded, (h1 side m hm).1, h2 side, List.any_nil, Bool.false_or, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨w, -, ⟨c, hc, ⟨-, sh, hsh, -⟩, -⟩ | ⟨c, hc, ⟨⟨-, a, ha, hp⟩, -⟩, -⟩⟩ := h
  · simp [(h1 w c hc).2] at hsh
  · cases a with
    | ward f x => exact h3 w c hc f x ha
    | _ => simp at hp

/-- 除外不是破坏：来源记着是除外（`killer true`）的话，只有不受它影响的怪兽留在场上 -/
theorem State.spares_ban (s : State) (x : Option Source) (side : Side) (m : Monster) :
    s.spares (killer true x) side m = s.immune x side m := by
  cases x <;> simp [killer, State.spares, State.immune, State.immuneTo, Immune.stops]

/-- **没有保护的话和以前一样**：没有怪兽不会被这个效果破坏、不受它影响的话，结算和不看来源的一样（上面各节
`State.resolve` 的定理都是这种情况）。「这回合自己场上的……」的保护和和睦的使者记着来源，灵使这样得到控制权的
（`TakeHow.hold`）要看来源还在不在场上，除外；「这张卡的攻击力下降……，那样做的话，那只怪兽送去墓地」（`Send.toll`）
在攻击力下降之后才看那只怪兽受不受影响，也除外；`Relief.field` 的保护也记着来源，「这张卡在场上的期间……不能发动」
（`Effect.jam` 的 `hold`）记在来源的怪兽上，也除外 -/
theorem State.resolve_unwarded {s : State} {x : Option Source} (h : ∀ side m, s.spares x side m = false) (who : Side)
    (e : Effect) (r : Option Ref) (he : ∀ f ws, e ≠ .ward (.field f) ws) (hw : e ≠ .waboku)
    (hh : ∀ f t, e = .control f t → t.how ≠ .hold) (hq : ∀ g, e = .sendMonster g → g.toll = none)
    (hz : ∀ z, e = .relief z → z.field = none) (hj : ∀ fs, e ≠ .jam fs true) :
    s.resolve who e r x = s.resolve who e r := by
  have hi : ∀ side m, s.immune x side m = false := fun side m => by
    cases x with
    | none => rfl
    | some x => exact (Bool.or_eq_false_iff.1 (h side m)).2
  have h1 : ∀ side pred, s.breaks x side pred = pred := fun side pred => by
    funext m; simp [State.breaks, h side m]
  have h2 : ∀ b side pred, s.breaks (killer b x) side pred = pred := fun b side pred => by
    cases b
    · exact h1 side pred
    · funext m; simp [State.breaks, State.spares_ban, hi side m]
  have h3 : ∀ mine opp f g, s.destroyCount who mine opp f g x = s.destroyCount who mine opp f g := by
    intro mine opp f g
    simp only [State.destroyCount, h1, State.breaks_none]
  have h4 : ∀ b side m, s.spares (killer b x) side m = false := fun b side m => by
    cases b
    · exact h side m
    · rw [State.spares_ban, hi side m]
  have h5 : ∀ side m, s.spares none side m = false := fun _ _ => rfl
  have h6 : ∀ side pred, s.reach x side pred = pred := fun side pred => by
    funext m; simp [State.reach, hi side m]
  have h7 : ∀ z, s.applySet who z r x = s.applySet who z r := fun z => by
    unfold State.applySet
    simp only [h6, State.reach_none]
  have h8 : ∀ (t : Take) (n n' : Option Nat) (a b : Side), t.how ≠ .hold → t.mark a b n = t.mark a b n' := by
    intro t n n' a b ht
    funext m
    unfold Take.mark
    split <;> split <;> simp_all
  have hx : s.immune x = s.immune none := by funext side m; exact hi side m
  have h9 : ∀ a z b w up stuck, s.swapPair a z b w up stuck x = s.swapPair a z b w up stuck none := by
    intro a z b w up stuck
    unfold State.swapPair State.swapMonsters
    rw [hx]
  have h10 : s.swapAll x = s.swapAll none := by unfold State.swapAll; rw [hx]
  have h11 : s.returnAll x = s.returnAll none := by unfold State.returnAll; rw [hx]
  have h12 : ∀ g id, s.sendOff who g id x = s.sendOff who g id := by
    intro g id
    unfold State.sendOff
    simp only [h2, killer_none, State.breaks_none]
  have h13 : ∀ xs, s.bounceAll x xs = s.bounceAll none xs := by
    intro xs
    simp only [State.bounceAll, State.bounceOf, hx]
  by_cases hs : ∃ g, e = .sendMonster g
  · obtain ⟨g, rfl⟩ := hs
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ | _ | _ | _ | _ | _ | _ |
      ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩⟩ <;>
      simp only [State.resolve, h12, hq g rfl]
  by_cases hs' : ∃ fs hold, e = .jam fs hold
  · obtain ⟨fs, hold, rfl⟩ := hs'
    cases hold
    · rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
    · exact absurd rfl (hj fs)
  unfold State.resolve
  split <;> first
    | exact absurd rfl hw
    | exact absurd ⟨_, rfl⟩ hs
    | exact absurd rfl (he _ _)
    | (have hf := hz _ rfl
       simp only [Player.relieve, hf, Option.toList_none, List.map_nil, List.append_nil])
    | exact absurd ⟨_, _, rfl⟩ hs'
    | (have ht := hh _ _ rfl
       have ht' : ∀ t : Take, t.how ≠ .hold → (t.how != .hold) = true := fun t h => by simpa using h
       simp only [ht' _ ht, Bool.true_or, h8 _ (x.bind Source.id) (none.bind Source.id) _ _ ht])
    | simp only [h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h13, hx, killer_none, State.breaks_none,
        State.reach_none]

/-- 一次破坏（来源是 `x`，`State.breaks`）之后，不会被它破坏的怪兽还在场上 -/
theorem State.mem_remove_spared {s t : State} {side : Side} {m : Monster} {x : Option Source}
    (h : s.spares x side m = true) (hm : m ∈ (t.player side).monsters) (w : Side) (pred : Monster → Bool) (b : Bool) :
    m ∈ ((t.removeMonsters w (s.breaks x w pred) b).player side).monsters := by
  rw [State.removeMonsters_monsters]
  split
  · rename_i hs
    subst hs
    exact List.mem_filter.2 ⟨hm, by simp [State.breaks, h]⟩
  · exact hm

/-- **不会被效果破坏的怪兽留在场上**（全部破坏）：黑洞、雷击、闪电漩涡…… -/
theorem State.resolve_destroyMonsters_spared (s : State) (who side : Side) (mine opp : Bool) (f : MonsterFilter)
    (burn : Nat) (g : Bool) (r : Option Ref) (x : Source) {m : Monster} (hm : m ∈ (s.player side).monsters)
    (h : s.spares (some x) side m = true) :
    m ∈ ((s.resolve who (.destroyMonsters mine opp f burn g) r (some x)).player side).monsters := by
  have hk : ∀ (t : State) (n : Nat), m ∈ (t.player side).monsters →
      m ∈ ((if burn == 0 then t else t.modifyPlayer who.other fun y => y.damage n).player side).monsters := by
    intro t n ht
    split
    · exact ht
    · rw [State.player_modifyPlayer]; split <;> simpa [Player.damage] using ht
  simp only [State.resolve]
  apply hk
  cases mine <;> cases opp <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact hm
  · exact State.mem_remove_spared h hm _ _ _
  · exact State.mem_remove_spared h hm _ _ _
  · exact State.mem_remove_spared h (State.mem_remove_spared h hm _ _ _) _ _ _

/-- **不会被效果破坏的怪兽留在场上**（以 1 只怪兽为对象破坏的，除外的不算）：地割、我我我枪手…… -/
theorem State.resolve_destroyMonster_spared (s : State) (who side : Side) (f : MonsterFilter) (id : Nat)
    (x : Source) {m : Monster} (hm : m ∈ (s.player side).monsters) (h : s.spares (some x) side m = true) :
    m ∈ ((s.resolve who (.destroyMonster f false) (some (.monster id)) (some x)).player side).monsters :=
  State.mem_remove_spared h (State.mem_remove_spared h hm _ _ _) _ _ _

/-- 「抽卡」也一样：对象不会被破坏的话留在场上，也不抽卡（鱼弹突击：`Duel.Destroy(...)~=0` 才抽） -/
theorem State.resolve_destroyCard_spared (s : State) (who side : Side) (f : FieldFilter) (n : Nat) (x : Source)
    {m : Monster} (hm : m ∈ (s.player side).monsters) (h : s.spares (some x) side m = true)
    (hu : ∀ w, ∀ m' ∈ (s.player w).monsters, m'.id = m.id → w = side ∧ m' = m) :
    m ∈ ((s.resolve who (.destroyCard f false n) (some (.monster m.id)) (some x)).player side).monsters ∧
      ((s.resolve who (.destroyCard f false n) (some (.monster m.id)) (some x)).player who).hand =
        (s.player who).hand := by
  have hb : ∀ w, ∀ m' ∈ (s.player w).monsters, s.breaks (some x) w (fun a =>
      a.id == m.id && (if a.faceUp then f.faceUp else f.faceDown)) m' = false := by
    intro w m' hm'
    by_cases he : m'.id = m.id
    · obtain ⟨rfl, rfl⟩ := hu w m' hm' he
      simp [State.breaks, h]
    · simp [State.breaks, he]
  have ha : ∀ w, (s.player w).monsters.any (s.breaks (some x) w fun a =>
      a.id == m.id && (if a.faceUp then f.faceUp else f.faceDown)) = false := fun w =>
    List.any_eq_false.2 fun m' hm' => by simp [hb w m' hm']
  simp only [State.resolve, State.burnIf_none, killer_false, ha, Bool.or_self, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, State.removeMonsters_hand, and_true]
  simp only [State.removeMonsters_monsters]
  cases side <;> simp only [reduceCtorEq, ↓reduceIte] <;>
    exact List.mem_filter.2 ⟨hm, by simp [hb _ _ hm]⟩

/-- 除外的话，没有不受这个效果影响的怪兽就都离场 -/
theorem State.breaks_ban (s : State) (x : Option Source) (hi : ∀ side m, s.immune x side m = false) (side : Side)
    (pred : Monster → Bool) : s.breaks (killer true x) side pred = pred := by
  funext m; simp [State.breaks, State.spares_ban, hi side m]

/-- **除外不是破坏**：「不会被效果破坏」管不了除外的效果（次元幽闭、废品弓手；「不受……的效果影响」管得了，`hi`） -/
theorem State.resolve_destroyCard_banish (s : State) (who : Side) (f : FieldFilter) (n : Nat) (r : Option Ref)
    (x : Option Source) (hi : ∀ side m, s.immune x side m = false) :
    s.resolve who (.destroyCard f true n) r x = s.resolve who (.destroyCard f true n) r := by
  cases r with
  | none => rfl
  | some r =>
    cases r <;> first
      | rfl
      | simp only [State.resolve, State.breaks_ban s x hi, killer_none, State.breaks_none]

theorem State.resolve_destroyMonster_banish (s : State) (who : Side) (f : MonsterFilter) (r : Option Ref)
    (x : Option Source) (hi : ∀ side m, s.immune x side m = false) :
    s.resolve who (.destroyMonster f true) r x = s.resolve who (.destroyMonster f true) r := by
  cases r with
  | none => rfl
  | some r =>
    cases r <;> first
      | rfl
      | simp only [State.resolve, State.breaks_ban s x hi, killer_none, State.breaks_none]

/-- **神圣防护罩 -反射镜力-**（「攻击表示的怪兽全部破坏」）：不会被破坏的攻击怪兽留在场上，攻击照样继续 -/
theorem State.resolve_massRemoval_spared (s : State) (who : Side) (ap : Bool) (n : Nat) (r : Option Ref)
    (x : Source) {m : Monster} (hm : m ∈ (s.player who.other).monsters)
    (h : s.spares (some x) who.other m = true) :
    m ∈ ((s.resolve who (.massRemoval ap false n false) r (some x)).player who.other).monsters := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;>
    simp only [State.resolve, killer_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      State.removeMonsters_monsters] <;>
    exact List.mem_filter.2 ⟨hm, by simp [State.breaks, h]⟩

/-- **炸裂装甲、毒蝎的陷阱**：攻击怪兽不会被这个效果破坏的话什么也不发生，也不给与伤害 -/
theorem State.resolve_removeAttacker_spared (s : State) (who : Side) (burn : Nat) (aim : Bool) (x : Source)
    {m : Monster} (hm : (s.player who.other).monster? m.id = some m) (h : s.spares (some x) who.other m = true) :
    s.resolve who (.removeAttacker false burn aim) (some (.monster m.id)) (some x) = s := by
  simp only [State.resolve, hm, Option.isSome_some, killer_false, h, ↓reduceIte, ite_self]

/-- **落穴、奈落的落穴**：不会被破坏的怪兽留在场上（奈落的落穴是「破坏并除外」，不能破坏就不除外） -/
theorem State.resolve_destroySummoned_spared (s : State) (who : Side) (k : Nat) (b aim : Bool) (ids : List Nat)
    (x : Source) {m : Monster} (hm : m ∈ (s.player who.other).monsters)
    (h : s.spares (some x) who.other m = true) :
    m ∈ ((s.resolve who (.destroySummoned k b aim) (some (.cards ids)) (some x)).player who.other).monsters := by
  simp only [State.resolve]
  split
  · exact State.mem_remove_spared h (State.mem_remove_spared h hm _ _ _) _ _ _
  · exact State.mem_remove_spared h hm _ _ _

/-- **活死人的呼声离场，不会被它的效果破坏的怪兽留在场上**（回到手卡） -/
theorem State.bounceSpellTrap_safe (s : State) (side w : Side) (c : SetCard) (h : s.boundSafe side c = true) :
    ((s.bounceSpellTrap side c).player w).monsters = (s.player w).monsters := by
  unfold State.bounceSpellTrap
  simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [State.dropBound_nil_monsters]
  cases side <;> cases w <;> rfl

/-- 被破坏也一样：离场的卡连着的怪兽都不会被它们破坏的话，双方的怪兽都不变 -/
theorem State.removeSpellTraps_safe (s : State) (side w : Side) (pred : SetCard → Bool) (b g : Bool)
    (h : ∀ c ∈ (s.player side).spellTraps, pred c = true → s.boundSafe side c = true) :
    ((s.removeSpellTraps side pred b g).player w).monsters = (s.player w).monsters := by
  unfold State.removeSpellTraps
  have hg : ((s.player side).spellTraps.filter fun c =>
      pred c && c.takes (s.auraOff c) (!b && !g) && !s.boundSafe side c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    cases hp : pred c
    · simp
    · simp [h c hc hp]
  rw [hg, State.dropBound_nil_monsters]
  cases b <;> cases g <;> cases side <;> cases w <;> rfl

/-- 除外连着的怪兽的卡（`Bond.banish`：再融合）不是破坏，照样除外（不受它影响的怪兽除外，`hi`） -/
theorem State.boundSafe_banish (s : State) (side : Side) (c : SetCard) (h : c.card.bond.banish = true)
    (hi : ∀ w m, s.immuneTo (c.source side) w m = false) : s.boundSafe side c = false := by
  have key : ∀ w m, s.spares (some { c.source side with ban := c.card.bond.banish }) w m = false := by
    intro w m
    rw [h]
    exact (State.spares_ban s (some (c.source side)) w m).trans (hi w m)
  have : ∀ w, s.spares (some { c.source side with ban := c.card.bond.banish }) w = fun _ => false := fun w =>
    funext (key w)
  simp [State.boundSafe, this]

/-! ### 对象 -/

/-- 没有对象的效果（黑洞、神圣防护罩 -反射镜力-）不看「不能成为效果的对象」 -/
theorem State.aimOk_none (s : State) (x : Source) (e : Effect) (h : e.aimsEvent = false)
    (h2 : s.selfAim x e none = true) : s.aimOk x e none = true := by
  simp [State.aimOk, h, h2]

/-- 不是「攻击力（等级）变成……」的效果没有和发动的怪兽自己有关的条件 -/
theorem State.selfAim_free (s : State) (x : Source) (e : Effect) (m : Option Monster) (h : ∀ z, e ≠ .setStat z) :
    s.selfAim x e m = true := by
  unfold State.selfAim
  split
  · rename_i z
    exact absurd rfl (h z)
  · rfl

/-- **「以另外 1 只……为对象」不能选自己**（三角蜻蜓龙、星辉龙、复制植物） -/
theorem State.selfAim_others (s : State) (x : Source) (z : SetStat) (f : MonsterFilter) (m : Monster)
    (hz : z.who = .one f) (hf : f.others = true) (hx : x.id = some m.id) :
    s.selfAim x (.setStat z) (some m) = false := by
  simp [State.selfAim, hz, hf, hx]

/-- **等级要和自己不一样**（幻木龙、机关傀儡-齿轮变速者；`SetStat.lvMoves`）：对象现在的等级和自己的一样的话不能选 -/
theorem State.selfAim_same (s : State) (x : Source) (z : SetStat) (f : MonsterFilter) (side : Side) (i : Nat)
    (m y : Monster) (hz : z.who = .one f) (hm : z.lvMoves = true) (hv : z.lv = some .same) (hx : x.id = some i)
    (hy : s.findMon i = some (side, y)) (hl : y.level = m.level) : s.selfAim x (.setStat z) (some m) = false := by
  simp [State.selfAim, hz, hm, hv, hx, hy, hl]

/-- 以 1 只怪兽为对象：能成为对象的条件就是它没有挡得住这个效果的保护（`State.unaimable`），满足和发动的怪兽自己有关的
条件（`State.selfAim`） -/
theorem State.aimOk_monster (s : State) (x : Source) (e : Effect) (side : Side) (i : Nat) {m : Monster}
    (hm : (s.player side).monsters[i]? = some m) :
    s.aimOk x e (some (.monster side i)) = (!s.unaimable x side m && s.selfAim x e (some m)) := by
  simp [State.aimOk, hm]

/-- **魔法·陷阱卡不能以有保护的怪兽为对象**：发动成功的话，对象的怪兽（支付代价之后的局面里）能成为这张卡的对象 -/
theorem State.activateCard_aims {s x : State} {fromHand : Bool} {i : Nat} {d : List Nat} {c : Card}
    {srcId : Option Nat} {t : Option Target} (h : s.activateCard fromHand i t d c srcId = some x) :
    ∃ e t', c.pick t = some (e, t') ∧
      (s.targetState fromHand i c d).aimOk (.of s.priority (some c.kind) false e) e t' = true := by
  unfold State.activateCard at h
  split at h
  · contradiction
  · rename_i e t' hp
    refine ⟨e, t', hp, ?_⟩
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i hc
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
          exact hc.2
    · contradiction

/-- **怪兽的诱发效果也不能以有保护的怪兽为对象** -/
theorem State.trigRef_unaimable (s : State) (p : Pend) (side : Side) (i : Nat) {m : Monster}
    (hm : (s.player side).monsters[i]? = some m)
    (h : s.unaimable (.of p.who none p.spellFx p.effect.toEffect p.mon) side m = true) :
    s.trigRef p (some (.monster side i)) = none := by
  simp [State.trigRef, State.aimOk_monster s _ _ side i hm, h]

/-- **支付代价之前就要有对象**：代价是取除超量素材的效果，场上没有一只能成为它的对象的怪兽的话不能发动，
取除素材之后才能成为对象的不算（超量遮护罩和机装天使 引擎天兵） -/
theorem State.aimPaid_noAim (s after : State) (x : Source) (e : Effect) (side : Side) (i : Nat)
    (h : ∀ sd, ∀ m ∈ (s.player sd).monsters, s.unaimable x sd m = true) :
    s.aimPaid after true x e (some (.monster side i)) = false := by
  have hn : s.canAim x e (some (.monster side i)) = false := by
    simp only [State.canAim, List.any_eq_false]
    intro sd _ hc
    obtain ⟨j, hj, hc⟩ := List.any_eq_true.1 hc
    have hj := List.mem_range.1 hj
    have hm := List.getElem?_eq_getElem hj
    rw [State.aimOk_monster s x e sd j hm, h sd _ (List.getElem_mem hj)] at hc
    simp at hc
  simp [State.aimPaid, hn]

/-- 别的代价（或者没有代价）的效果只看支付代价之后的局面（以墓地的卡、除外状态的卡为对象的效果除外：`State.costFirstOk`） -/
theorem State.aimPaid_free (s after : State) (x : Source) (e : Effect) (t : Option Target)
    (h : s.costFirstOk x.who e = true) : s.aimPaid after false x e t = after.aimOk x e t := by
  simp [State.aimPaid, h]

/-- **支付代价之前墓地里就要有对象**：墓地里没有满足条件的卡的话，不管支付代价之后墓地里多了什么，「以自己墓地的卡为对象，
加入手卡」的怪兽效果都不能发动（创世之预言者、神龙 默示龙：不能只以丢弃的那张为对象） -/
theorem State.aimPaid_recover (s after : State) (det : Bool) (x : Source) (f : CardFilter) (t : Option Target)
    (h : (s.player x.who).grave.any (f.matches ·.lying) = false) :
    s.aimPaid after det x (.recover f .grave) t = false := by
  simp [State.aimPaid, State.costFirstOk, h]

/-- 特殊召唤自己墓地的怪兽的效果也一样（光道召唤师 露米娜丝） -/
theorem State.aimPaid_reborn (s after : State) (det : Bool) (x : Source) (f : CardFilter) (dfn neg : Bool)
    (lim : AtkLimit) (t : Option Target) (h : (s.player x.who).grave.any (f.matches ·.lying) = false) :
    s.aimPaid after det x (.reborn true f dfn neg .grave lim) t = false := by
  have h' : ∀ g : Card → Bool, ((s.player x.who).grave.any fun c => f.matches c.lying && g c) = false := by
    intro g
    simp only [List.any_eq_false, Bool.and_eq_true, not_and] at h ⊢
    exact fun c hc hf => absurd hf (h c hc)
  simp [State.aimPaid, State.costFirstOk, h', Bool.and_assoc]

/-- **炸裂装甲、魔法筒、攻击无力化**：攻击的怪兽不能成为这张卡的对象的话不能发动 -/
theorem State.aimOk_attacker (s : State) (x : Source) (e : Effect) (he : e.aimsEvent = true)
    (hd : ∀ k b a, e ≠ .destroySummoned k b a) {b : Attack} (hb : s.battle = some b) {m : Monster}
    (hm : (s.player x.who.other).monster? b.attacker = some m) :
    s.aimOk x e none = !s.unaimable x x.who.other m := by
  have hs := State.selfAim_free s x e none fun z hz => by simp [hz, Effect.aimsEvent] at he
  cases e with
  | destroySummoned k b a => exact absurd rfl (hd k b a)
  | _ => simp_all [State.aimOk]

/-- **毒蝎的陷阱、速攻稻草人**不取对象（`aim` 为假）：攻击的怪兽有这样的保护也能发动 -/
theorem State.aimOk_loose (s : State) (x : Source) (burn : Nat) (b : Bool) (rw : Reward) :
    s.aimOk x (.removeAttacker b burn false) none = true ∧ s.aimOk x (.negateAttack b rw false) none = true :=
  ⟨rfl, rfl⟩

/-! ### 谁有保护 -/

/-- **怪兽的持续效果给的保护**：`who` 一方表侧表示的怪兽 `c` 的 `sh`，条件满足（`Shield.on`）、管得到 `m`
（`Shield.covers`）的话，`m` 有它的保护 -/
theorem State.warded_shield {s : State} {who side : Side} {c m : Monster} {sh : Shield} {p : Ward → Side → Bool}
    (hc : c ∈ (s.player who).monsters) (hu : c.faceUp = true) (hs : sh ∈ c.spec.shields) (hp : p sh.ward who = true)
    (ho : sh.on s who c = true) (hv : sh.covers s who c side m = true) {aim : Bool}
    (hz : s.deafTo aim side m c.id = false) : s.warded side m p aim = true := by
  simp only [State.warded, Bool.or_eq_true, List.any_eq_true]
  refine Or.inr ⟨who, by cases who <;> simp, Or.inl ⟨c, hc, ?_⟩⟩
  simp only [hu, hz, Bool.true_and, Bool.not_false, Bool.and_true, List.any_eq_true]
  exact ⟨sh, hs, by simp [hp, ho, hv]⟩

/-- **超量遮护罩**：装备卡给的保护只有装备的怪兽有 -/
theorem State.warded_equip {s : State} {who side : Side} {c : SetCard} {m : Monster} {f : MonsterFilter} {w : Ward}
    {p : Ward → Side → Bool} (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : Aura.ward f w ∈ c.card.kind.auras) (hm : c.attached = some m.id) (hp : p w who = true) {aim : Bool}
    (hz : s.deafTo aim side m c.id = false) : s.warded side m p aim = true := by
  simp only [State.warded, Bool.or_eq_true, List.any_eq_true]
  refine Or.inr ⟨who, by cases who <;> simp, Or.inr ⟨c, hc, ?_⟩⟩
  simp only [hu, ho, hz, Bool.true_and, Bool.not_false, Bool.and_true, List.any_eq_true]
  exact ⟨_, ha, by simp [hp, hm]⟩

/-- **这回合自己场上的……**（海龙神的加护）：发动之后上场的怪兽也有保护（看的是现在的怪兽，`State.warded`；`x` 是给保护的
效果的来源，不受它影响的怪兽没有） -/
theorem State.warded_shelter {s : State} {side : Side} {m : Monster} {f : MonsterFilter} {w : Ward} {x : Option Source}
    {p : Ward → Side → Bool} (h : (f, w, x) ∈ (s.player side).shelters) (hf : f.matches side side m = true)
    (hp : p w side = true) (hi : s.immune x side m = false) : s.warded side m p = true := by
  simp only [State.warded, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl (Or.inr ⟨(f, w, x), h, by simp [hp, hf, hi]⟩)

/-- 效果给这只怪兽的保护（引擎天兵、亚马逊童军、半封） -/
theorem State.warded_own {s : State} {side : Side} {m : Monster} {w : Ward} {p : Ward → Side → Bool}
    (h : w ∈ m.wards) (hp : p w side = true) : s.warded side m p = true := by
  simp only [State.warded, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl (Or.inl ⟨w, h, hp⟩)

/-- 自己有手卡的话，「自己没有手卡的场合」的保护（永火守护者）不适用 -/
theorem Shield.on_noHand (sh : Shield) (s : State) (who : Side) (c : Monster) (h : sh.noHand = true)
    (hh : (s.player who).hand ≠ []) : sh.on s who c = false := by
  simp [Shield.on, h, hh]

/-- 自己的主要阶段 2 里，「自己的主要阶段 2 以外」的保护（神树的守护兽-牙王）不适用；对方的回合里总是适用 -/
theorem Shield.on_main2 (sh : Shield) (s : State) (c : Monster) (h : sh.notMain2 = true) (hp : s.phase = .main2) :
    sh.on s .mine c = false := by
  simp [Shield.on, h, hp]

/-- 表示形式不对的话，「攻击（守备）表示存在的场合」的保护（森之圣兽 羊驼驯鹿）不适用 -/
theorem Shield.on_pos (sh : Shield) (s : State) (who : Side) (c : Monster) {q : Position} (h : sh.pos = some q)
    (hp : c.pos ≠ q) : sh.on s who c = false := by
  simp [Shield.on, h, hp]

/-- 「同名卡以外的」（暗之侯爵 彼列）：同名的怪兽没有这个保护 -/
theorem Shield.covers_others (sh : Shield) (s : State) (who side : Side) (c m : Monster) (h : sh.others = true)
    (hm : sh.me = false) (hn : c.name = m.name) : sh.covers s who c side m = false := by
  simp [Shield.covers, h, hm, hn]

/-- 怪兽自己的保护（威风妖怪·狸）只有它自己有 -/
theorem Shield.covers_me (sh : Shield) (s : State) (who side : Side) (c m : Monster) (h : sh.me = true)
    (hn : c.id ≠ m.id) : sh.covers s who c side m = false := by
  simp [Shield.covers, h, hn]

/-- **翡翠骑士**：攻击力超过 `maxAtk` 的怪兽没有这个保护 -/
theorem Shield.covers_maxAtk (sh : Shield) (s : State) (who side : Side) (c m : Monster) {n : Nat}
    (h : sh.maxAtk = some n) (hn : n < s.atkOf side m) : sh.covers s who c side m = false := by
  have : ¬ s.atkOf side m ≤ n := by omega
  simp [Shield.covers, h, this]

/-- **效果被无效的怪兽不再给保护**，别的卡给它的保护还在 -/
theorem Monster.negate_wards (m : Monster) : m.negate.spec.shields = [] ∧ m.negate.wards = m.wards := ⟨rfl, rfl⟩

/-- **变成里侧表示的话保护消失**（把这张卡变成里侧守备表示的效果） -/
theorem Monster.turnSet_wards (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.wards = [] := by
  simp [Monster.turnSet, hf, hc]

/-- **「同名怪兽以外的」不能被选择为攻击对象**（暗之侯爵 彼列、幻变骚灵·延迟菲芬尼拉）：同名的怪兽（也包括它自己）都能被选择，
所以场上有 2 只的话也不会互相保护 -/
theorem Monster.screens_unlike (c m : Monster) (who : Side) (ms : List Monster) (f : MonsterFilter)
    (hs : c.spec.screen = some (.unlike f)) :
    c.screens who ms m = (c.faceUp && (c.name != m.name && f.matches who who m)) := by
  simp [Monster.screens, hs]

/-! ### 这回合的保护 -/

/-- 「这回合自己场上的……」结算：记下这个保护，怪兽都不变 -/
theorem State.resolve_ward_field (s : State) (who : Side) (f : MonsterFilter) (ws : List Ward) (r : Option Ref)
    (x : Option Source) :
    ((s.resolve who (.ward (.field f) ws) r x).player who).shelters =
        (s.player who).shelters ++ ws.map (f, ·, x) ∧
      ∀ side, ((s.resolve who (.ward (.field f) ws) r x).player side).monsters = (s.player side).monsters := by
  constructor
  · cases who <;> rfl
  · intro side; cases who <;> cases side <;> rfl

/-- 「自己场上的……全部」（亚马逊童军）结算：满足条件、受这个效果影响的怪兽得到这个保护，之后上场的没有 -/
theorem State.resolve_ward_now (s : State) (who : Side) (f : MonsterFilter) (ws : List Ward) (r : Option Ref)
    (x : Option Source) :
    ((s.resolve who (.ward (.now f) ws) r x).player who).monsters =
      (s.player who).monsters.map fun m =>
        if s.reach x who (f.matches who who) m then { m with wards := m.wards ++ ws } else m := by
  cases who <;> rfl

theorem State.updateMonster_monsters (s : State) (w side : Side) (id : Nat) (f : Monster → Monster) :
    ((s.updateMonster w id f).player side).monsters =
      if side = w then (s.player side).monsters.map (fun m => if m.id == id then f m else m)
      else (s.player side).monsters := by
  cases w <;> cases side <;> rfl

theorem State.flipTo_monsters (s : State) (w side : Side) (id : Nat) (pos : Position) :
    ((s.flipTo w id pos).player side).monsters =
      if side = w then (s.player side).monsters.map (fun m => if m.id == id then { m with pos } else m)
      else (s.player side).monsters := by
  unfold State.flipTo
  cases hm : (s.player w).monster? id with
  | some m =>
    dsimp only
    split
    · cases w <;> cases side <;> rfl
    · exact State.updateMonster_monsters s w side id _
  | none =>
    show (s.player side).monsters = _
    split
    · rename_i hs
      subst hs
      have hn : ∀ m ∈ (s.player side).monsters, (m.id == id) = false := by
        simpa [Player.monster?] using hm
      exact ((List.map_congr_left fun m h => by simp [hn m h]).trans (List.map_id _)).symm
    · rfl

/-- **机装天使 引擎天兵**：对象变成表侧守备表示，得到这个保护 -/
theorem State.resolve_ward_one (s : State) (who side : Side) (f : MonsterFilter) (ws : List Ward) (id : Nat)
    (x : Option Source) {m : Monster}
    (hm : m ∈ ((s.resolve who (.ward (.one f true) ws) (some (.monster id)) x).player side).monsters)
    (hid : m.id = id) : (∀ w ∈ ws, w ∈ m.wards) ∧ m.pos = .defense := by
  simp only [State.resolve, ↓reduceIte, State.updateMonster_monsters, State.flipTo_monsters] at hm
  cases side <;> simp only [reduceCtorEq, ↓reduceIte, List.map_map, List.mem_map, Function.comp] at hm <;>
  · obtain ⟨a, -, ha⟩ := hm
    by_cases h : a.id = id
    · simp only [h, beq_self_eq_true, ↓reduceIte] at ha
      subst ha
      exact ⟨fun w hw => List.mem_append_right _ hw, rfl⟩
    · simp only [beq_eq_false_iff_ne.2 h, Bool.false_eq_true, ↓reduceIte] at ha
      subst ha
      exact absurd hid h

/-- **「直到结束时变成 100，不会被……破坏」不重复适用**（极弱音）：已经受到这个效果的怪兽不变，也不能再成为对象 -/
theorem State.setMon_fresh (s : State) (who side : Side) (z : SetStat) (m : Monster) {w : Ward} (hz : z.fresh = true)
    (hw : z.ward = some w) (h : w ∈ m.wards) : s.setMon who side z m = m := by
  simp [State.setMon, hz, hw, h]

theorem State.setHits_fresh (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (m : Monster) {w : Ward}
    (hz : z.fresh = true) (hw : z.ward = some w) (h : w ∈ m.wards) : s.setHits who side z f m = false := by
  simp [State.setHits, hz, hw, h]

/-- 不取对象、不改变怪兽的保护总能发动（海龙神的加护）；给现在有的怪兽的要有这样的怪兽（亚马逊童军） -/
theorem State.refFor_ward (s : State) (who : Side) (f : MonsterFilter) (ws : List Ward) :
    s.refFor who (.ward (.field f) ws) none = some none ∧
      ((s.refFor who (.ward (.now f) ws) none).isSome = (s.player who).monsters.any (f.matches who who)) := by
  refine ⟨rfl, ?_⟩
  simp only [State.refFor]
  split <;> simp_all

/-- **「对方把卡的效果发动时」**（红莲守卫者，`Chaining.other`）：对方从墓地发动、离场时诱发的魔法·陷阱卡的效果也能响应 -/
theorem State.triggerOk_chaining_other {s : State} {who : Side} {k : Chaining} {l : Link} {ls : List Link}
    (h : s.chain = l :: ls) (hc : l.card = none) (hf : l.spellFx = true) (hb : k.battle = false)
    (hn : k.notCalc = false) (ho : k.opp = false ∨ l.who ≠ who) : s.triggerOk who (.chaining k) = k.other := by
  rcases ho with ho | ho <;> simp [State.triggerOk, h, hc, hf, hb, hn, ho]

/-! ### 战斗 -/

/-- **「不会被战斗破坏」的保护**：有这样的保护（海龙神的加护、我我我防御）的怪兽不会被战斗破坏 -/
theorem State.battleGuard_warded (s : State) (side : Side) (m : Monster) (foe : Nat)
    (h : s.warded side m (fun w _ => w.battle) = true) : s.battleGuard side m foe = some false :=
  State.battleGuard_shielded s side m foe (by simp [State.shielded, h])

/-- **异次元龙**：只在和攻击力 `maxAtk` 以下的怪兽战斗时不会被战斗破坏；对方怪兽的攻击力超过的话（又没有别的保护）
照样被破坏 -/
theorem State.battleGuard_strong_foe (s : State) (side : Side) (m : Monster) (foe n : Nat) (p : BattleProof)
    (hs : s.shielded side m = false) (hp : m.spec.battleProof = some p) (hn : p.maxAtk = some n) (hlt : n < foe) :
    s.battleGuard side m foe = none := by
  have h : p.holds s side m foe = false := by
    have : ¬ foe ≤ n := by omega
    simp [BattleProof.holds, hn, this]
  simp [State.battleGuard, hs, hp, h]

/-! ## 按条件、按张数的持续变化（`Flux`） -/

/-- **只影响自己的变化**（黑魔术少女）对别的怪兽没有作用 -/
theorem Flux.mods_me (x : Flux) (s : State) (who side : Side) (c m : Monster) (h : x.me = true) (hn : c.id ≠ m.id) :
    x.mods s who (some c) side m = {} := by
  simp [Flux.mods, h, hn]

/-- **「这张卡以外的」**（文具电子人002、盟军·次世代集电人）：来源的怪兽自己不受影响 -/
theorem Flux.mods_other (x : Flux) (s : State) (who side : Side) (c : Monster) (h : x.other = true)
    (hm : x.me = false) : x.mods s who (some c) side c = {} := by
  simp [Flux.mods, h, hm]

/-- 不在范围里的怪兽（`Flux.f`）不受影响：强者的苦痛只对对方场上的怪兽 -/
theorem Flux.mods_filter (x : Flux) (s : State) (who side : Side) (c : Option Monster) (m : Monster)
    (hm : x.me = false) (h : x.f.matches who side m = false) : x.mods s who c side m = {} := by
  simp [Flux.mods, hm, h]

/-- **「和这张卡同属性的」**（盟军·次世代集电人）：属性不同的怪兽不受影响 -/
theorem Flux.mods_sameAttr (x : Flux) (s : State) (who side : Side) (c m : Monster) (h : x.sameAttr = true)
    (hn : c.spec.attr ≠ m.spec.attr) : x.mods s who (some c) side m = {} := by
  simp [Flux.mods, h, hn]

/-- **条件有一个不满足就没有变化**（`Flux.whens`） -/
theorem Flux.mods_whens (x : Flux) (s : State) (who side : Side) (c : Option Monster) (m : Monster) {w : FluxWhen}
    (hw : w ∈ x.whens) (h : w.holds s who c m = false) : x.mods s who c side m = {} := by
  have : x.whens.all (·.holds s who c m) = false := by
    simp only [List.all_eq_false]
    exact ⟨w, hw, by simp [h]⟩
  simp [Flux.mods, this]

/-- **按张数的变化，一张也没有的话是 0**（黑魔术少女：双方墓地没有黑魔术师） -/
theorem Flux.mods_none (x : Flux) (s : State) (who side : Side) (c : Option Monster) (m : Monster) {p : StatPer}
    (hp : x.per = some p) (h : s.perCount who m p = 0) : x.mods s who c side m = {} := by
  simp only [Flux.mods, hp, Option.elim_some, h, Nat.zero_mul, Nat.mul_zero]
  exact ite_self _

/-- **摩诃毗卢**：没有装备卡的话没有上升 -/
theorem Flux.mods_noEquips (x : Flux) (s : State) (who side : Side) (c m : Monster) (hx : x.equips = true)
    (h : s.equipsOn c = 0) : x.mods s who (some c) side m = {} := by
  simp only [Flux.mods, hx, ↓reduceIte, Option.elim_some, h, Nat.mul_zero]
  exact ite_self _

/-- 只影响自己、没有条件的变化：每一项是数值 × 张数（黑魔术少女：300 × 双方墓地的黑魔术师的数量） -/
theorem Flux.mods_self (x : Flux) (s : State) (who side : Side) (m : Monster) {p : StatPer} (hm : x.me = true)
    (ha : x.sameAttr = false) (he : x.equips = false) (hw : x.whens = []) (hp : x.per = some p) :
    x.mods s who (some m) side m =
      { atkUp := x.atkUp * s.perCount who m p, atkDown := x.atkDown * s.perCount who m p,
        defUp := x.defUp * s.perCount who m p, defDown := x.defDown * s.perCount who m p } := by
  simp [Flux.mods, hm, ha, he, hw, hp]

/-- 装备卡的变化只给装备的怪兽（地狱联盟、守护神之矛） -/
theorem Aura.fluxMods_attached (a : Aura) (s : State) (who side : Side) (c : SetCard) (m : Monster) {i : Nat}
    (h : c.attached = some i) (hn : i ≠ m.id) : a.fluxMods s who c side m = {} := by
  cases a <;> simp [Aura.fluxMods, h, hn]

/-- **里侧表示的怪兽不受影响** -/
theorem State.flux_faceDown (s : State) (side : Side) (m : Monster) (h : m.faceUp = false) : s.flux side m = {} := by
  simp [State.flux, h]

/-- **效果被无效的怪兽没有这样的变化** -/
theorem Monster.negate_fluxes (m : Monster) : m.negate.spec.fluxes = [] := rfl

/-- 「没有……的场合」（`FluxWhen.count p 0 (some 0)`）就是数出来是 0（电控独眼巨人：自己没有手卡） -/
theorem FluxWhen.holds_none (s : State) (who : Side) (c : Option Monster) (m : Monster) (p : StatPer) :
    (FluxWhen.count p 0 (some 0)).holds s who c m = (s.perCount who m p == 0) := by
  simp only [FluxWhen.holds, Nat.zero_le, decide_true, Bool.true_and, Option.all_some, Nat.le_zero_eq]
  rfl

/-- **电控独眼巨人**：自己有手卡的话不满足 -/
theorem FluxWhen.holds_noHand (s : State) (who : Side) (c : Option Monster) (m : Monster)
    (h : (s.player who).hand ≠ []) :
    (FluxWhen.count { f := { sort := .any }, myHand := true } 0 (some 0)).holds s who c m = false := by
  rw [FluxWhen.holds_none, State.perCount_hand s who m 1 false false]
  simpa using h

/-- 「自己的回合」（破邪之魔法壁）：回合玩家的卡满足，对方的卡不满足；「对方的回合」相反 -/
theorem FluxWhen.holds_turn (s : State) (c : Option Monster) (m : Monster) (b : Bool) :
    (FluxWhen.turn b).holds s .mine c m = b ∧ (FluxWhen.turn b).holds s .opp c m = !b := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- **「只在战斗阶段」的变化在主要阶段没有**（勇气的旗印、炎之精灵 伊夫里特） -/
theorem FluxWhen.holds_battle (s : State) (who : Side) (c : Option Monster) (m : Monster) (b : Bool)
    (h : s.phase ≠ .battle) : (FluxWhen.battle b).holds s who c m = false := by
  simp [FluxWhen.holds, h]

/-- **一族的团结**：自己的墓地没有怪兽的话不适用 -/
theorem FluxWhen.holds_kin_empty (s : State) (who : Side) (c : Option Monster) (m : Monster)
    (h : ∀ d ∈ (s.player who).grave, d.isMonster = false) : FluxWhen.kin.holds s who c m = false := by
  have : (s.player who).grave.filter (·.isMonster) = [] := by
    simp only [List.filter_eq_nil_iff]
    exact fun d hd => by simp [h d hd]
  simp [FluxWhen.holds, this]

/-- **一族的团结**：墓地里有别的种族的怪兽的话不适用 -/
theorem FluxWhen.holds_kin_mixed (s : State) (who : Side) (c : Option Monster) (m : Monster) {d : Card}
    (hd : d ∈ (s.player who).grave) (hm : d.isMonster = true)
    (h : ({ races := [m.spec.race] } : CardFilter).matches d = false) : FluxWhen.kin.holds s who c m = false := by
  have : ((s.player who).grave.filter (·.isMonster)).all
      (fun d => ({ races := [m.spec.race] } : CardFilter).matches d) = false := by
    simp only [List.all_eq_false]
    exact ⟨d, List.mem_filter.2 ⟨hd, hm⟩, by simp [h]⟩
  simp only [FluxWhen.holds, this, Bool.and_false]

/-- **强者的苦痛**：下降 100 × 等级，超量怪兽、连接怪兽（没有等级）不变 -/
theorem State.perCount_ownLevel (s : State) (side : Side) (m : Monster) :
    s.perCount side m { f := {}, me := true, sum := some .level } = m.level := by
  simp [State.perCount, StatSum.of]

/-- **「卡名不同的……」**（光道龙 格拉古尼斯）：最多和墓地里满足条件的卡一样多 -/
theorem List.eraseDups_length_le [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (List.eraseDups_length_le _) (List.length_filter_le _ _))
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem State.perCount_distinct (s : State) (side : Side) (m : Monster) (f : CardFilter) :
    s.perCount side m { f, myGrave := true, distinct := true } ≤ s.perCount side m { f, myGrave := true } := by
  have h : f.matches = fun c => f.matches c := rfl
  simp only [State.perCount, Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, Nat.add_zero, List.countP_eq_length_filter]
  exact Nat.le_trans (List.eraseDups_length_le _) (by simp)

/-- **黑羽-兵翼鸦**：「攻击守备表示怪兽的场合」看的是攻击对象现在的表示形式；直接攻击、被攻击的场合没有 -/
theorem BattleWhen.holds_attacksDefense (atk direct : Bool) (other : Option Monster) :
    BattleWhen.attacksDefense.holds atk direct other = (atk && other.any (·.pos != .attack)) := rfl

/-- **空中的昆虫兵**：只在攻击风属性的表侧表示怪兽的场合；被攻击的场合没有 -/
theorem BattleWhen.holds_attacksAttr (l : List Attribute) (direct : Bool) (other : Option Monster) :
    (BattleWhen.attacksAttr l).holds false direct other = false := rfl

/-! ## 不受……的效果影响（`Immune`） -/

/-- **自己的效果总是适用**（「这张卡以外的效果」；ygopro 的 `card::is_affect_by_effect` 先看效果是不是这只怪兽自己的） -/
theorem Immune.stops_self (i : Immune) (owner : Side) (id : Nat) (x : Source) (h : x.id = some id) :
    i.stops owner id x = false := by
  simp [Immune.stops, h]

/-- **「不受对方的……影响」**（黑魔导幻像、幻奏的幻像、水物语-浦岛）挡不住自己的效果 -/
theorem Immune.stops_own (i : Immune) (owner : Side) (id : Nat) (x : Source) (hi : i.foe = true) (h : x.who = owner) :
    i.stops owner id x = false := by
  simp [Immune.stops, hi, h]

/-- **只不受几种卡的效果影响**（天下人 紫炎：陷阱卡；深海战士：魔法卡）：别的卡的效果照样适用 -/
theorem Immune.stops_kind (i : Immune) (owner : Side) (id : Nat) (x : Source) (hi : i.kinds ≠ [])
    (h : x.kind ∉ i.kinds) : i.stops owner id x = false := by
  simp [Immune.stops, hi, h]

/-- **只不受发动的效果影响**：场地魔法这样的持续效果照样适用 -/
theorem Immune.stops_lasting (i : Immune) (owner : Side) (id : Nat) (x : Source) (hi : i.acts = true)
    (h : x.lasting = true) : i.stops owner id x = false := by
  simp [Immune.stops, hi, h]

/-- 是不是除外、取不取对象都一样：不受影响的怪兽也不会被效果除外 -/
theorem Immune.stops_ban (i : Immune) (owner : Side) (id : Nat) (x : Source) (a b : Bool) :
    i.stops owner id { x with aims := a, ban := b } = i.stops owner id x := rfl

/-- 怪兽自己的「不受影响」（天下人 紫炎）只有它自己有 -/
theorem Exempt.covers_me (e : Exempt) (s : State) (who side : Side) (c m : Monster) (h : e.me = true)
    (hn : c.id ≠ m.id) : e.covers s who (some c) side m = false := by
  simp [Exempt.covers, h, hn]

/-- **「这张卡以外的……怪兽」**（白骨夫人）：同名的怪兽没有 -/
theorem Exempt.covers_others (e : Exempt) (s : State) (who side : Side) (c m : Monster) (h : e.others = true)
    (hm : e.me = false) (hn : c.name = m.name) : e.covers s who (some c) side m = false := by
  simp [Exempt.covers, h, hm, hn]

/-- **暴君的威压**：只有这张卡的控制者持有的怪兽有（控制权被得到了的也有），对方持有的没有 -/
theorem Exempt.covers_owned (e : Exempt) (s : State) (who side : Side) (c : Option Monster) (m : Monster)
    (h : e.owned = true) (hw : (who == side) = m.foreign) : e.covers s who c side m = false := by
  simp [Exempt.covers, h, hw]

/-- **绝对魔法禁止区域**：效果怪兽没有 -/
theorem Exempt.covers_plain (e : Exempt) (s : State) (who side : Side) (c : Option Monster) (m : Monster)
    (h : e.plain = true) (h1 : m.spec.normal = false) (h2 : m.spec.plain = false) :
    e.covers s who c side m = false := by
  simp [Exempt.covers, h, h1, h2]

/-- 条件不满足的话没有（深海战士：场上没有「海」；守墓的异端者：场上没有「王家长眠之谷」） -/
theorem Exempt.covers_when (e : Exempt) (s : State) (who side : Side) (c : Option Monster) (m : Monster) {w : FluxWhen}
    (hw : w ∈ e.whens) (h : w.holds s who c m = false) : e.covers s who c side m = false := by
  have : e.whens.all (fun w => w.holds s who c m) = false := by
    rw [Bool.eq_false_iff]
    intro ha
    rw [List.all_eq_true] at ha
    simp [ha w hw] at h
  simp [Exempt.covers, this]

/-- **里侧表示的怪兽没有「不受影响」** -/
theorem State.immunities_faceDown (s : State) (side : Side) (m : Monster) (h : m.faceUp = false) :
    s.immunities side m = [] := by
  simp [State.immunities, h]

theorem State.immuneTo_faceDown (s : State) (x : Source) (side : Side) (m : Monster) (h : m.faceUp = false) :
    s.immuneTo x side m = false := by
  simp [State.immuneTo, State.immunities_faceDown s side m h]

/-- **这回合效果给的**（禁忌的圣枪、律法之魔导书）：表侧表示的怪兽 `m` 有 `i` 的话，不受 `i` 挡得住的效果影响 -/
theorem State.immuneTo_given {s : State} {x : Source} {side owner : Side} {m : Monster} {i : Immune}
    (h : (owner, i) ∈ m.immunes) (hf : m.faceUp = true) (hs : i.stops owner m.id x = true) :
    s.immuneTo x side m = true := by
  simp only [State.immuneTo, State.immunities, hf, ↓reduceIte, List.any_eq_true]
  exact ⟨(owner, i), List.mem_append_left _ h, hs⟩

/-- **怪兽的持续效果给的**（天下人 紫炎、深海战士、白骨夫人）：`who` 一方表侧表示的 `c` 的 `e` 管得到 `m` 的话 -/
theorem State.immuneTo_exempt {s : State} {x : Source} {side who : Side} {c m : Monster} {e : Exempt}
    (hc : c ∈ (s.player who).monsters) (hu : c.faceUp = true) (he : e ∈ c.spec.exempts)
    (hv : e.covers s who (some c) side m = true) (hf : m.faceUp = true) (hs : e.immune.stops who m.id x = true) :
    s.immuneTo x side m = true := by
  simp only [State.immuneTo, State.immunities, hf, ↓reduceIte, List.any_eq_true]
  refine ⟨(who, e.immune), List.mem_append_right _ (List.mem_flatMap.2 ⟨who, by cases who <;> simp, ?_⟩), hs⟩
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩)
  simp only [hu, ↓reduceIte, List.mem_map, List.mem_filter]
  exact ⟨e, ⟨he, hv⟩, rfl⟩

/-- **魔法陷阱卡的持续效果给的**（绝对魔法禁止区域、暴君的威压）：装备卡只给装备的怪兽 -/
theorem State.immuneTo_aura {s : State} {x : Source} {side who : Side} {c : SetCard} {m : Monster} {e : Exempt}
    (hc : c ∈ (s.player who).spellTraps) (hu : c.faceUp = true) (ho : s.auraOff c = false)
    (ha : c.attached = none ∨ c.attached = some m.id) (he : Aura.exempt e ∈ c.card.kind.auras)
    (hv : e.covers s who none side m = true) (hf : m.faceUp = true) (hs : e.immune.stops who m.id x = true) :
    s.immuneTo x side m = true := by
  simp only [State.immuneTo, State.immunities, hf, ↓reduceIte, List.any_eq_true]
  refine ⟨(who, e.immune), List.mem_append_right _ (List.mem_flatMap.2 ⟨who, by cases who <;> simp, ?_⟩), hs⟩
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, ?_⟩)
  have hz : c.attached.all (· == m.id) = true := by rcases ha with ha | ha <;> simp [ha]
  simp only [hu, hz, ho, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_filterMap]
  exact ⟨.exempt e, he, by simp [hv]⟩

/-! ### 不受影响的怪兽 -/

/-- **不会被那个效果破坏，也不会被除外**：不管来源记着是破坏还是除外（`Source.ban`），都留在场上（`State.spares`；
黑洞、落穴这些各自的定理见「不会被效果破坏」一节，只看 `State.spares`） -/
theorem State.spares_immune (s : State) (x : Source) (side : Side) (m : Monster) (h : s.immuneTo x side m = true)
    (b : Bool) : s.spares (some { x with ban := b }) side m = true := by
  have : s.immuneTo { x with ban := b } side m = true := h
  simp [State.spares, this]

theorem State.spares_immune_killer (s : State) (x : Source) (side : Side) (m : Monster)
    (h : s.immuneTo x side m = true) (b : Bool) : s.spares (killer b (some x)) side m = true := by
  cases b
  · exact State.spares_immune s x side m h x.ban
  · exact State.spares_immune s x side m h true

/-- **全部怎么样的效果也不管它**（攻击力变化、改变表示形式、效果无效……，`State.reach`） -/
theorem State.reach_immune (s : State) (x : Source) (side : Side) (m : Monster) (pred : Monster → Bool)
    (h : s.immuneTo x side m = true) : s.reach (some x) side pred m = false := by
  simp [State.reach, State.immune, h]

/-- **只对这一只怪兽做什么的效果什么都不做**（突进、月之书、强制脱出装置、心变……）：对象不受影响的话局面不变 -/
theorem State.resolveOn_immune (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source) {id : Nat}
    (hr : e.soleMon r = some id) (h : s.shuns x id = true) (hp : ∀ p, e = .pump p → p.solo = false) :
    s.resolveOn who e r x = s := by
  unfold State.resolveOn
  simp only [hr, Option.any_some, h, ↓reduceIte]
  unfold State.fizzle
  split
  · simp [hp _ rfl]
  · rfl

/-- 受影响的话照常结算 -/
theorem State.resolveOn_eq (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source)
    (h : (e.soleMon r).any (s.shuns x) = false) : s.resolveOn who e r x = s.resolve who e r (some x) := by
  simp [State.resolveOn, h]

/-- 场上没有「不受……的效果影响」的话，每个效果都照常结算 -/
theorem State.resolveOn_noImmune (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source) (hq : s.noImmune) :
    s.resolveOn who e r x = s.resolve who e r (some x) := by
  refine State.resolveOn_eq s who e r x ?_
  cases hr : e.soleMon r with
  | none => rfl
  | some id =>
    simp only [Option.any_some, State.shuns, State.findMon]
    cases h1 : s.me.monster? id with
    | some m =>
      have hz := ((hq .mine).2 m (List.mem_of_find?_eq_some h1)).2
      simp [State.immuneTo_nil s x .mine m hq hz]
    | none =>
      cases h2 : s.opp.monster? id with
      | none => rfl
      | some m =>
        have hz := ((hq .opp).2 m (List.mem_of_find?_eq_some h2)).2
        simp [State.immuneTo_nil s x .opp m hq hz]

/-- **持续效果也不适用**：双方魔法与陷阱区的卡 `c`，怪兽不受它影响的话在 `State.deaf` 里：攻击力变化、不能攻击、贯穿这些
都不算 -/
theorem State.deaf_spellTrap {s : State} {side who : Side} {m : Monster} {c : SetCard}
    (hc : c ∈ (s.player who).spellTraps) (h : s.immuneTo (c.source who) side m = true) : c.id ∈ s.deaf side m := by
  unfold State.immuneTo at h
  unfold State.deaf
  split
  · rename_i hn; simp [hn] at h
  · refine List.mem_flatMap.2 ⟨who, by cases who <;> simp, List.mem_append_right _ (List.mem_map.2 ⟨c, ?_, rfl⟩)⟩
    exact List.mem_filter.2 ⟨hc, h⟩

/-- 怪兽的持续效果（加特姆士、守墓的长老）也一样 -/
theorem State.deaf_monster {s : State} {side who : Side} {m c : Monster}
    (hc : c ∈ (s.player who).monsters) (h : s.immuneTo (c.source who) side m = true) : c.id ∈ s.deaf side m := by
  unfold State.immuneTo at h
  unfold State.deaf
  split
  · rename_i hn; simp [hn] at h
  · refine List.mem_flatMap.2 ⟨who, by cases who <;> simp, List.mem_append_left _ (List.mem_map.2 ⟨c, ?_, rfl⟩)⟩
    exact List.mem_filter.2 ⟨hc, h⟩

/-- **照样能成为对象**：「不受影响」不是「不能成为效果的对象」，看能不能成为对象时持续效果也照样适用 -/
theorem State.deafTo_aim (s : State) (side : Side) (m : Monster) (id : Nat) : s.deafTo true side m id = false := rfl

/-- **和睦的使者**保护不了不受它影响的怪兽（不受陷阱卡的效果影响的天下人 紫炎照样会被战斗破坏） -/
theorem State.protects_immune (s : State) (side : Side) (id : Nat) (m : Monster)
    (hm : (s.player side).monster? id = some m) (hp : (s.player side).protectors ≠ [])
    (h : ∀ x ∈ (s.player side).protectors, s.immuneTo x side m = true) :
    s.protects side id = false := by
  have h1 : (s.player side).protectors.any (fun x => !s.immuneTo x side m) = false := by
    rw [List.any_eq_false]
    intro x hx
    simp [h x hx]
  simp [State.protects, hm, h1, hp]

/-- **不能作为融合、仪式召唤的素材**：不受魔法卡的效果影响的场上的怪兽不行（手卡的可以） -/
theorem State.canMelt_immune (s : State) (who : Side) (ms : List Monster) (m : Monster) (hm : m ∈ ms)
    (h : s.immuneTo { who, kind := .spell } who m = true) : s.canMelt who ms = false := by
  rw [Bool.eq_false_iff]
  intro hc
  have := List.all_eq_true.1 hc m hm
  simp [h] at this

theorem State.fusionOk_immune (s : State) (who : Side) (f : CardFilter) (hh : Bool) (i : Nat) (hs fs : List Nat)
    (z : Zone) (h : s.canMelt who (pickIdxs fs (s.player who).monsters) = false) :
    s.fusionOk who f hh i hs fs z = false := by
  unfold State.fusionOk
  dsimp only
  repeat' split
  all_goals first | rfl | simp [h]

theorem State.ritualOk_immune (s : State) (who : Side) (f : CardFilter) (e : Bool) (i : Nat) (hs fs : List Nat)
    (h : s.canMelt who (pickIdxs fs (s.player who).monsters) = false) : s.ritualOk who f e i hs fs = false := by
  unfold State.ritualOk
  dsimp only
  repeat' split
  all_goals first | rfl | simp [h]

/-! ### 得到和失去 -/

/-- **效果给的「不受影响」加在怪兽原来有的后面**，是哪一方给的也记着（「不受对方的……影响」看它） -/
theorem Monster.exempted_some (who : Side) (i : Immune) (m : Monster) :
    (Monster.exempted who (some i) m).immunes = m.immunes ++ [(who, i)] := rfl

/-- **效果被无效的话自己的持续效果没有了**（天下人 紫炎被缔结契约的龙之战士战斗），这回合别的效果给的还在 -/
theorem Monster.negate_exempts (m : Monster) : m.negate.spec.exempts = [] ∧ m.negate.immunes = m.immunes := ⟨rfl, rfl⟩

/-- **变成里侧表示的话都消失** -/
theorem Monster.turnSet_immunes (m : Monster) (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true) :
    m.turnSet.immunes = [] := by
  simp [Monster.turnSet, hf, hc]

/-- **禁忌的圣枪**：先改变攻击力，再得到「不受影响」。结算之后表侧表示的对象有它给的「不受影响」 -/
theorem State.resolve_pump_immune (s : State) (who side : Side) (p : Pump) (id : Nat) {i : Immune}
    (hi : p.immune = some i) :
    ∀ m ∈ ((s.resolve who (.pump p) (some (.monster id))).player side).monsters, m.id = id → m.faceUp = true →
      (who, i) ∈ m.immunes := by
  intro m hm hid hf
  cases who <;> cases side <;>
    simp only [State.resolve, State.updateMonster, State.modifyPlayer, State.player, List.mem_map] at hm <;>
    obtain ⟨a, -, rfl⟩ := hm <;> by_cases h1 : a.id = id <;> by_cases h2 : a.faceUp = true <;>
    cases ht : p.twice <;> cases ha : p.anyTime <;> cases hn : p.negate <;>
      simp_all [Monster.negateIf, Monster.negate, Monster.faceUp, Monster.exempted]

/-! ## 作为同调·连接素材、为上级召唤解放时诱发的效果，被解放时诱发的效果 -/

/-- **什么时候诱发**（`TrigWhen.material`：氮素同调士、阳光妖精、淘气仙星·胡蒂、骷髅骑士）：只在用这种召唤方法、
召唤的怪兽满足条件（「光属性的同调怪兽」「「淘气仙星」连接怪兽」「恶魔族怪兽」……）的时候诱发 -/
theorem TrigWhen.material_firesOn (h : MatFor) (f : CardFilter) (ev : TrigEvent) :
    (TrigWhen.material h f).firesOn ev = true ↔ ∃ c, ev = .material h c ∧ f.matches c = true := by
  cases ev with
  | material g c =>
    simp only [TrigWhen.firesOn, Bool.and_eq_true, beq_iff_eq, TrigEvent.material.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨c, ⟨h1.symm, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨h1.symm, h2 ▸ h3⟩⟩
  | _ => simp [TrigWhen.firesOn]

/-- **「这张卡被解放的场合」**（`TrigWhen.tributed`：进化虫·圣诱蛇、念力王牌机师）：只在从场上被解放时诱发 -/
theorem TrigWhen.tributed_firesOn (ev : TrigEvent) :
    TrigWhen.tributed.firesOn ev = true ↔ ev = .toGrave .released := by
  cases ev <;> simp [TrigWhen.firesOn]

/-- **被解放、作为素材、送去墓地不是一回事**（`Monster.gone`）：不是被破坏、也不是作为同调、连接、融合素材离场、
也不是被送去墓地（`Gone.sent`）的才是被解放
（为上级召唤、仪式召唤解放，作为代价解放） -/
theorem Monster.gone_released (m : Monster) (d : Bool) (why : Gone) :
    m.gone d why = .released ↔ d = false ∧ why = .released := by
  cases hb : m.byBattle <;> cases hr : m.byRule <;> cases d <;> simp [Monster.gone, hb, hr]

/-- **素材诱发的效果**（`Monster.matFires`）：召唤方法和召唤的怪兽都对得上的话诱发一个，由**持有者**在墓地里发动，
不算这张卡通常召唤成功时的效果，记着用它召唤的怪兽（`Pend.sum`） -/
theorem Monster.matFires_spec (m : Monster) (side : Side) (how : MatFor) (x : Monster) (t : TrigAbility)
    (f : CardFilter) (ht : m.spec.trigger = some t) (hw : t.when = .material how f)
    (hs : m.spec.scale = none) (hf : f.matches x.toCard = true) :
    m.matFires side how x =
      [{ who := if m.foreign then side.other else side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := none, onSummon := false, cond := t.cond, sum := some x.id }] := by
  simp [Monster.matFires, Monster.fires, ht, hw, hs, TrigWhen.firesOn, hf]

/-- **对不上的话不诱发**：召唤方法不对（作为同调素材的效果，作为连接素材时不诱发），或者召唤的怪兽不满足条件 -/
theorem Monster.matFires_other (m : Monster) (side : Side) (how h : MatFor) (x : Monster) (t : TrigAbility)
    (f : CardFilter) (ht : m.spec.trigger = some t) (hw : t.when = .material h f)
    (hf : h ≠ how ∨ f.matches x.toCard = false) : m.matFires side how x = [] := by
  rcases hf with hf | hf <;> simp [Monster.matFires, Monster.fires, ht, hw, TrigWhen.firesOn, hf]

/-- 不是「作为素材……」的诱发效果，召唤成功时不因为作为素材诱发 -/
theorem Monster.matFires_none (m : Monster) (side : Side) (how : MatFor) (x : Monster) (t : TrigAbility)
    (ht : m.spec.trigger = some t) (hw : ∀ h f, t.when ≠ .material h f) : m.matFires side how x = [] := by
  have h : t.when.firesOn (.material how x.toCard) = false := by
    cases hk : t.when <;> simp_all [TrigWhen.firesOn]
  simp [Monster.matFires, Monster.fires, ht, h]

/-- **超量素材不诱发**：它们没有送去墓地 -/
theorem ExtraKind.matFires_xyz (ms : List Monster) (x : Monster) (r l n : Nat) (more : Bool) (f : CardFilter) :
    (ExtraKind.xyz r l n more f).matFires ms x = [] := rfl

/-- 「作为素材……」的效果离场时不诱发：等到召唤成功才诱发 -/
theorem Monster.fires_material_toGrave (m : Monster) (side : Side) (g : Gone) (t : TrigAbility) (h : MatFor)
    (f : CardFilter) (ht : m.spec.trigger = some t) (hw : t.when = .material h f) :
    m.fires side (.toGrave g) = [] := by
  simp [Monster.fires, ht, hw, TrigWhen.firesOn]

/-- **「被解放的场合」的效果**：解放时诱发，由持有者在墓地里发动 -/
theorem Monster.fires_tributed (m : Monster) (side : Side) (t : TrigAbility) (ht : m.spec.trigger = some t)
    (hw : t.when = .tributed) (hs : m.spec.scale = none) :
    m.fires side (.toGrave (m.gone false)) =
      [{ who := if m.foreign then side.other else side, name := m.name, effect := t.effect, optional := t.optional,
         once := t.once, canMiss := t.canMiss, mon := none, onSummon := false, cond := t.cond }] := by
  simp [Monster.fires, ht, hw, hs, TrigWhen.firesOn, Monster.gone]

/-- **作为素材离场、被送去墓地、被破坏的时候不是「被解放」**：「被解放的场合」的效果不诱发 -/
theorem Monster.fires_tributed_no (m : Monster) (side : Side) (t : TrigAbility) (ht : m.spec.trigger = some t)
    (hw : t.when = .tributed) (d : Bool) (why : Gone) (h : d = true ∨ why ≠ .released) :
    m.fires side (.toGrave (m.gone d why)) = [] := by
  have hg : m.gone d why ≠ .released := fun hn => by
    have := (m.gone_released d why).1 hn
    rcases h with rfl | h <;> simp_all
  have hf : t.when.firesOn (.toGrave (m.gone d why)) = false := by
    rw [hw]
    cases hk : m.gone d why <;> simp_all [TrigWhen.firesOn]
  simp [Monster.fires, ht, hf]

/-- 不是素材诱发的效果不记着召唤的怪兽 -/
theorem Monster.fires_sum {m : Monster} {side : Side} {ev : TrigEvent} {p : Pend} (h : p ∈ m.fires side ev) :
    p.sum = none := by
  unfold Monster.fires at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      rw [h]
    · simp at h
  · simp at h

/-- 特殊召唤的最后（`State.beginSummon` 或者马上召唤成功）：召唤成功时诱发的效果 `fires` 排进了队列，
或者记在召唤之际的窗口里 -/
theorem State.endSpecial_fires (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires : List Pend)
    (ev : Event) :
    ((if b then s0.beginSummon t ids kind fires else (t.addPending fires).openWindow ev).window = some ev ∧
        ∀ p ∈ fires, p ∈ (if b then s0.beginSummon t ids kind fires
          else (t.addPending fires).openWindow ev).pending) ∨
      ∃ later, (if b then s0.beginSummon t ids kind fires else (t.addPending fires).openWindow ev).window =
          some (.summoning ids kind later fires) ∧
        (if b then s0.beginSummon t ids kind fires else (t.addPending fires).openWindow ev).pending = [] := by
  cases b
  · refine .inl ⟨rfl, fun p hp => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, State.openWindow, State.addPending, mem_segoc, List.mem_append]
    exact .inr hp
  · exact .inr ⟨_, rfl, rfl⟩

/-- 魔法陷阱卡离场时诱发的效果也不记着 -/
theorem Card.leaveFires_sum {who : Side} {f d : Bool} {c : Card} {p : Pend} (h : p ∈ Card.leaveFires who f d c) :
    p.sum = none := by
  unfold Card.leaveFires at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      rw [h]
    · simp at h
  · simp at h

/-- **同调、连接召唤成功时素材的效果诱发**：不能被无效的召唤马上成功，素材诱发的效果都排进待处理的队列；
对方能无效的话先打开召唤之际的窗口，它们记在窗口里（队列是空的），召唤成功之后（`State.finishSummon`）才排进去；
召唤被无效的话不诱发（`State.finishSummon_negated` 的 `fires`） -/
theorem State.extraSummon_matFires {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) :
    ∃ (c : Card) (spec : MonsterSpec) (k : ExtraKind) (m : Monster),
      s.me.extra[i]? = some c ∧ c.kind = .monster spec ∧ spec.extra = some k ∧ m.id = s.nextId ∧ m.name = c.name ∧
      ((x.window = some (.special s.nextId) ∧
          ∀ p ∈ k.matFires (pickIdxs ts s.me.monsters) m, p ∈ x.pending) ∨
        ∃ sps later fires, x.window = some (.summoning [s.nextId] (.special sps) later fires) ∧ x.pending = [] ∧
          ∀ p ∈ k.matFires (pickIdxs ts s.me.monsters) m, p ∈ fires) := by
  unfold State.extraSummon at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · rename_i spec hk
        split at h
        · rename_i k hx
          dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            refine ⟨c, spec, k, { id := s.nextId, name := c.name, spec, series := c.series,
                                  pos := if d then .defense else .attack, summoned := true, zone := z,
                                  xyzMats := match k with
                                    | .xyz .. => (pickIdxs ts s.me.monsters).map fun m => (m.toCard, m.foreign)
                                    | _ => [] }, hc, hk, hx, rfl, rfl, ?_⟩
            rcases State.endSpecial_fires _ s _ [s.nextId] _ _ (.special s.nextId) with ⟨hw, hf⟩ | ⟨later, hw, hp⟩
            · exact .inl ⟨hw, fun p hp => hf p (List.mem_append_left _ hp)⟩
            · exact .inr ⟨_, later, _, hw, hp, fun p hp => List.mem_append_left _ hp⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- 通常召唤成功：诱发的效果和打开召唤成功的响应窗口一样 -/
theorem State.summonSuccess_pending (s : State) (id : Nat) :
    (s.summonSuccess id).pending = (s.openWindow (.summoned id false)).pending := rfl

/-- **上级召唤成功时「为……的上级召唤而解放时」的效果诱发**：和 `State.extraSummon_matFires` 一样，召唤不能被无效的话
排进待处理的队列，能被无效的话先记在召唤之际的窗口里 -/
theorem State.normalSummon_matFires {s x : State} {i : Nat} {ts : List Nat}
    (h : s.normalSummon i ts .attack = some x) :
    ∃ (c : Card) (m : Monster), s.me.hand[i]? = some c ∧ m.id = s.nextId ∧ m.name = c.name ∧
      ((x.window = some (.summoned s.nextId false) ∧
          ∀ p ∈ matFires .mine .tribute (pickIdxs ts s.me.monsters) m, p ∈ x.pending) ∨
        ∃ later fires, x.window = some (.summoning [s.nextId] .normal later fires) ∧ x.pending = [] ∧
          ∀ p ∈ matFires .mine .tribute (pickIdxs ts s.me.monsters) m, p ∈ fires) := by
  unfold State.normalSummon at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · rename_i spec hk
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨c, Monster.doze
            { id := s.nextId, name := c.name, spec, series := c.series, pos := .attack, summoned := true,
              normalUp := true, made := s.madeBy c spec ts,
              proven := spec.provenBy (pickIdxs ts s.me.monsters) }, hc, rfl, rfl, ?_⟩
          simp only [beq_self_eq_true, ↓reduceIte]
          split
          · exact .inr ⟨_, _, rfl, rfl, fun p hp => List.mem_append_left _ hp⟩
          · refine .inl ⟨rfl, fun p hp => ?_⟩
            rw [State.summonSuccess_pending]
            simp only [State.openWindow, State.addPending, mem_segoc, List.mem_append]
            exact .inr (.inl hp)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **盖放不是上级召唤成功**：里侧守备表示盖放时，解放的怪兽「为……的上级召唤而解放时」的效果不诱发
（待处理的效果都不记着召唤的怪兽，`Pend.sum`） -/
theorem State.normalSummon_set_noMat {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) (hpos : pos ≠ .attack) (hs : ∀ p ∈ s.pending, p.sum = none) :
    ∀ p ∈ x.pending, p.sum = none := by
  unfold State.normalSummon at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hb : (pos == .attack) = false := by simpa using hpos
          intro p hp
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
          have hq : p ∈ ((((s.modifyPlayer .mine fun p =>
              { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters, normalSummoned := true,
                       summonedUp := p.summonedUp || pos != .faceDown }).releaseWith
                ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff).toGrave .mine
                  (pickIdxs ts s.me.monsters) false false).detach
              (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))).pending := by
            split at hp <;>
            · simp only [State.openTriggers, State.modifyPlayer_pending] at hp
              exact (State.mem_missTiming.1 hp).1
          simp only [State.detach, State.dropSpellTraps, State.toGrave, State.addPending, State.releaseWith,
            State.modifyPlayer_pending, mem_segoc, List.mem_append, List.mem_flatMap, Bool.false_eq_true,
            ↓reduceIte] at hq
          rcases hq with ((hq | ⟨m, -, hq⟩) | ⟨c, -, hq⟩) | ⟨c, -, hq⟩
          · exact hs p hq
          · exact Monster.fires_sum hq
          · exact Card.leaveFires_sum hq
          · exact Card.leaveFires_sum hq
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- **「那只怪兽」**（`Pend.self`）：素材诱发的效果说的是用这张卡召唤的怪兽，别的诱发效果说的是这张卡自己 -/
theorem Pend.self_spec (p : Pend) :
    (∀ id, p.sum = some id → p.self = some id) ∧ (p.sum = none → p.self = p.mon) := by
  refine ⟨fun id h => ?_, fun h => ?_⟩ <;> simp [Pend.self, h]

/-- **「那只怪兽的攻击力上升」**（高超同调士）：发动时这一环记着的是用这张卡同调召唤的怪兽，不是对象 -/
theorem Monster.matFires_grow {m x : Monster} {side : Side} {how : MatFor} {p : Pend} {g : Grow}
    (hp : p ∈ m.matFires side how x) (he : p.effect = .grow g) (r : Option Ref) :
    p.effect.selfRef p.self r = some (.monster x.id) := by
  have hs : p.sum = some x.id := by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  rw [he, p.self_spec.1 _ hs]
  rfl

/-- **素材的效果给的攻击力变化不是召唤的怪兽自己的效果**（`Grow.mat`）：召唤的怪兽效果无效了还在 -/
theorem Monster.negate_grown_mat (m : Monster) (g : Grow) (k : Nat) (hg : g.mat = true) (h : m.own = {}) :
    (m.grown g k).negate = m.negate.grown g k := by
  cases hu : g.up <;> cases hd : g.dfn <;> simp [Monster.grown, Monster.negate, Monster.orig, h, hg, hu, hd]

/-- **「自己场上有 `n` 只以上同种族的怪兽」**（电子界白帽客）：有一个种族，自己场上表侧表示的这个种族的怪兽有 `n` 只以上
（`n` 至少 1；里侧表示的不算） -/
theorem State.procCond_sameRace (s : State) (n : Nat) (hn : 0 < n) :
    s.procCond (.sameRace n) = true ↔
      ∃ r : Race, n ≤ s.me.monsters.countP fun m => m.faceUp && m.spec.race == r := by
  simp only [State.procCond, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, -, -, h⟩
    exact ⟨m.spec.race, h⟩
  · rintro ⟨r, h⟩
    obtain ⟨m, hm, hr⟩ := List.countP_pos_iff.1 (Nat.lt_of_lt_of_le hn h)
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    exact ⟨m, hm, hr.1, by rw [hr.2]; exact h⟩

/-! ## 伤害计算后、伤害步骤结束时（异次元的战士、圣导骑士 伊什扎克、龙骨鬼、三千根针、亚马逊贤者……） -/

/-- 要被战斗破坏的怪兽只是记下（`State.battleMark`）：双方场上的怪兽一只也不少，顺序也不变 -/
theorem State.battleMark_ids (s : State) (side : Side) (id foe : Nat) (who : Side) :
    ((s.battleMark side id foe).player who).monsters.map (·.id) = (s.player who).monsters.map (·.id) := by
  have key : ∀ (f : Monster → Monster), (∀ m, (f m).id = m.id) →
      ((s.updateMonster side id f).player who).monsters.map (·.id) = (s.player who).monsters.map (·.id) := by
    intro f hf
    have hl : ∀ l : List Monster, (l.map fun m => if m.id == id then f m else m).map (·.id) = l.map (·.id) := by
      intro l
      rw [List.map_map]
      refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp]
      split
      · exact hf m
      · rfl
    cases side <;> cases who <;> first | rfl | exact hl _
  unfold State.battleMark
  split
  · rfl
  · split
    · rfl
    · exact key _ fun _ => rfl
    · exact key _ fun _ => rfl

theorem State.hurtBy_monsters (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) (who : Side) :
    ((s.hurtBy side b n id d).player who).monsters = (s.player who).monsters := by
  have h : ((s.hurt side b n).player who).monsters = (s.player who).monsters := by
    unfold State.hurt
    split
    · rfl
    · cases side <;> cases who <;> rfl
  unfold State.hurtBy
  dsimp only
  split
  · rw [State.dealing_players, h]
  · exact h

theorem State.flipTo_ids (s : State) (side : Side) (id : Nat) (pos : Position) (who : Side) :
    ((s.flipTo side id pos).player who).monsters.map (·.id) = (s.player who).monsters.map (·.id) := by
  have hl : ∀ (f : Monster → Monster), (∀ m, (f m).id = m.id) → ∀ l : List Monster,
      (l.map fun m => if m.id == id then f m else m).map (·.id) = l.map (·.id) := by
    intro f hf l
    rw [List.map_map]
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp]
    split
    · exact hf m
    · rfl
  unfold State.flipTo
  split
  · dsimp only
    split <;> cases side <;> cases who <;>
      first | rfl | exact hl (fun m => { m with pos := pos }) (fun _ => rfl) _
  · rfl

/-- **要被战斗破坏的怪兽先留在场上**：伤害计算后有效果要发动的话，伤害计算（`State.strike`）之后双方场上的怪兽
一只也不少，战斗还在进行（`AttackStep.battled`），所以这些效果可以除外（破坏）和这张卡战斗的怪兽 -/
theorem State.strike_ids (s : State) (b : Attack) (who : Side) :
    ((s.strike b).player who).monsters.map (·.id) = (s.player who).monsters.map (·.id) := by
  have hf : ∀ a d, ((s.fightHeld b a d).player who).monsters.map (·.id) = (s.player who).monsters.map (·.id) := by
    intro a d
    unfold State.fightHeld
    split <;> dsimp only <;> (repeat' split) <;>
      simp only [State.hurtBy_monsters, State.battleMark_ids, State.flipTo_ids]
  have hp : ∀ (t : State) (o : Option Attack), ({ t with battle := o } : State).player who = t.player who := by
    intro t o; cases who <;> rfl
  unfold State.strike
  dsimp only
  rw [hp]
  split
  · split
    · rw [State.hurtBy_monsters]
    · exact hf _ _
    · rfl
  · rfl

/-- **伤害计算后没有效果要发动的话**（「伤害计算后」的效果、反转效果、「给与战斗伤害时」的效果都没有）：伤害计算、战斗破坏
一起处理，然后伤害步骤结束 -/
theorem State.afterChain_damageCalc_quiet {s : State} {b : Attack} (hp : s.hasPending = false)
    (hb : s.battle = some b) (hs : b.step = .damageCalc) (hg : s.gameOver = false)
    (hq : ((s.strike b).addPending ((s.strike b).clashFires { b with step := .battled } .after)).hasPending = false) :
    s.afterChain = ((s.damageCalc b).concludes b (s.me.monster? b.attacker)
      (b.target.bind s.opp.monster?)).afterBattle (s.battleLost b) := by
  unfold State.afterChain
  simp [hp, hb, hs, hg, hq]

/-- **伤害计算后有效果要发动的话**（「伤害计算后」的效果、反转效果、「给与战斗伤害时」的效果，决斗还没结束）：战斗伤害给与了，
要被战斗破坏的怪兽还没有离场，打开伤害步骤里的窗口，先处理诱发的效果 -/
theorem State.afterChain_damageCalc_fires {s : State} {b : Attack} (hp : s.hasPending = false)
    (hb : s.battle = some b) (hs : b.step = .damageCalc) (hg : s.gameOver = false)
    (hq : ((s.strike b).addPending ((s.strike b).clashFires { b with step := .battled } .after)).hasPending = true) :
    s.afterChain = ((s.strike b).addPending ((s.strike b).clashFires { b with step := .battled } .after)).openTriggers
      true := by
  unfold State.afterChain
  simp [hp, hb, hs, hg, hq]

/-- **要被战斗破坏、还在场上的怪兽**（`Monster.doomed`）不能成为效果的对象 -/
theorem State.unaimable_doomed (s : State) (x : Source) (side : Side) {m : Monster} (h : m.doomed = true) :
    s.unaimable x side m = true := by
  simp [State.unaimable, h]

/-- 要被战斗破坏、还在场上的怪兽不能发动诱发即时效果（星尘龙） -/
theorem State.quickOk_doomed (s : State) (who : Side) {m : Monster} (q : QuickAbility) (h : m.doomed = true) :
    s.quickOk who m q = false := by
  simp [State.quickOk, h]

/-- 要被战斗破坏的怪兽先被效果破坏的话是**被效果破坏**：离场的原因只看 `Monster.byBattle`，不看 `Monster.doomed` -/
theorem Monster.gone_doomed (m : Monster) (b d : Bool) (why : Gone) :
    ({ m with doomed := b } : Monster).gone d why = m.gone d why := rfl

/-- **诱发的效果处理完了**（`State.fall`）：还在场上的、要被战斗破坏的怪兽这时才被战斗破坏，别的怪兽不变 -/
theorem State.fall_monsters (s : State) (side : Side) :
    (s.fall.player side).monsters =
      (s.player side).monsters.map fun m => if m.doomed then { m with byBattle := true } else m := by
  cases side <;> rfl

/-- 伤害计算后诱发的效果处理完了：要被战斗破坏的怪兽这时离场（`State.fall`、`State.battleBreak`），然后伤害步骤结束 -/
theorem State.afterChain_battled {s : State} {b : Attack} (hp : s.hasPending = false) (hb : s.battle = some b)
    (hs : b.step = .battled) (hg : s.gameOver = false) :
    s.afterChain = ((s.fall.battleBreak b).concludes b (s.me.monster? b.attacker)
      (b.target.bind s.opp.monster?)).afterBattle (s.breakLost b) := by
  unfold State.afterChain
  simp [hp, hb, hs, hg]

/-- 「伤害步骤结束时」的效果处理完了：这次战斗结束 -/
theorem State.afterChain_ended {s : State} {b : Attack} (hp : s.hasPending = false) (hb : s.battle = some b)
    (hs : b.step = .ended) : s.afterChain = { s with battle := none } := by
  unfold State.afterChain
  simp [hp, hb, hs]

/-- **战斗破坏**（`State.battleBreak`）：记下要被战斗破坏（`Monster.byBattle`）的攻击对象离场，对方别的怪兽都留着；
已经被「伤害计算后」的效果除外了的话什么也不破坏 -/
theorem State.battleBreak_opp (s : State) (b : Attack) :
    (s.battleBreak b).opp.monsters = s.opp.monsters.filter fun m =>
      !((b.target.bind s.opp.monster?).any (·.byBattle) && b.target == some m.id) := by
  have h1 : ∀ (t : State) (k : Bool) (pred : Monster → Bool),
      (if k then t.removeMonsters .mine pred else t).opp.monsters = t.opp.monsters := by
    intro t k pred
    split
    · exact State.removeMonsters_monsters t .mine .opp pred false false
    · rfl
  have h2 : ∀ (k : Bool) (pred : Monster → Bool),
      (if k then s.removeMonsters .opp pred else s).opp.monsters = s.opp.monsters.filter fun m => !(k && pred m) := by
    intro k pred
    cases k
    · exact (List.filter_eq_self.2 (by simp)).symm
    · exact (State.removeMonsters_monsters s .opp .opp pred false false).trans (by simp [State.player])
  unfold State.battleBreak
  dsimp only
  split
  · rw [State.destroying_opp, State.destroying_opp, h1, h2]
  · rw [h1, h2]

/-- 攻击的怪兽也一样：记下要被战斗破坏的话离场，自己别的怪兽都留着 -/
theorem State.battleBreak_me (s : State) (b : Attack) :
    (s.battleBreak b).me.monsters = s.me.monsters.filter fun m =>
      !((s.me.monster? b.attacker).any (·.byBattle) && m.id == b.attacker) := by
  have h1 : ∀ (k : Bool) (pred : Monster → Bool),
      (if k then s.removeMonsters .opp pred else s).me.monsters = s.me.monsters := by
    intro k pred
    split
    · exact State.removeMonsters_monsters s .opp .mine pred false false
    · rfl
  have h2 : ∀ (t : State) (k : Bool) (pred : Monster → Bool),
      (if k then t.removeMonsters .mine pred else t).me.monsters = t.me.monsters.filter fun m => !(k && pred m) := by
    intro t k pred
    cases k
    · exact (List.filter_eq_self.2 (by simp)).symm
    · exact (State.removeMonsters_monsters t .mine .mine pred false false).trans (by simp [State.player])
  unfold State.battleBreak
  dsimp only
  split
  · rw [State.destroying_me, State.destroying_me, h2, h1]
  · rw [h2, h1]

/-- **「伤害步骤结束时」还在场上的话**：场上的这只怪兽的效果诱发（效果无效了的话不诱发） -/
theorem State.stopFire_field (s : State) (side : Side) (atk : Bool) (m x : Monster)
    (hx : (s.player side).monster? m.id = some x) :
    s.stopFire side atk m = x.fires side (.clash .stop atk) := by
  simp [State.stopFire, hx]

/-- **「伤害步骤结束时」已经被战斗破坏了的话**（龙骨鬼）：在墓地里照样诱发，不记着场上的怪兽；
得到控制权的对方的怪兽不诱发 -/
theorem State.stopFire_gone (s : State) (side : Side) (atk : Bool) (m : Monster)
    (hx : (s.player side).monster? m.id = none) :
    s.stopFire side atk m =
      if m.foreign then [] else (m.fires side (.clash .stop atk)).map fun p => { p with mon := none } := by
  simp [State.stopFire, hx]

/-- 「伤害步骤结束时」没有效果诱发的话，这次战斗就结束了 -/
theorem State.concludes_quiet {s : State} {b : Attack} {a d : Option Monster}
    (h : ({ s.endDamageStep b with battle := some { b with step := .ended } } : State).stopFires a d = []) :
    s.concludes b a d = s.endDamageStep b := by
  simp [State.concludes, h]

/-- **诱发的话**：战斗还留着（`AttackStep.ended`），等诱发的效果处理完 -/
theorem State.concludes_fires {s : State} {b : Attack} {a d : Option Monster}
    (h : ({ s.endDamageStep b with battle := some { b with step := .ended } } : State).stopFires a d ≠ []) :
    (s.concludes b a d).battle = some { b with step := .ended } ∧ (s.concludes b a d).me = (s.endDamageStep b).me ∧
      (s.concludes b a d).opp = (s.endDamageStep b).opp := by
  have : (({ s.endDamageStep b with battle := some { b with step := .ended } } : State).stopFires a d).isEmpty =
      false := by
    cases hq : ({ s.endDamageStep b with battle := some { b with step := .ended } } : State).stopFires a d <;> simp_all
  unfold State.concludes
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

/-- **「那只怪兽被战斗破坏的场合」**（`TrigCond.felled`）：和这张卡战斗的对方怪兽（这张卡）还在场上，要被战斗破坏 -/
theorem State.trigCond_felled (s : State) (who : Side) (foe : Bool) :
    s.trigCond who (.felled foe) = true ↔
      ∃ d, s.foe who = some d ∧ if foe then d.doomed = true else ∃ m, s.fighter who = some m ∧ m.doomed = true := by
  cases foe <;> cases h : s.foe who <;> simp [State.trigCond, h, Option.any_eq_true]

/-- **「里侧守备表示的这张卡被攻击的场合」**（棉花糖）：对方回合的怪兽，伤害步骤开始时是里侧表示 -/
theorem State.trigCond_hidden (s : State) (who : Side) :
    s.trigCond who .hidden = true ↔
      who = .opp ∧ (∃ d, s.fighter .opp = some d) ∧ ∃ b, s.battle = some b ∧ b.hidden = true := by
  simp [State.trigCond, and_assoc, Option.isSome_iff_exists, Option.any_eq_true]

/-- **「这张卡还在场上」**（亚马逊贤者） -/
theorem State.trigCond_standing (s : State) (who : Side) :
    s.trigCond who .standing = true ↔ ∃ m, s.fighter who = some m := by
  simp [State.trigCond, Option.isSome_iff_exists]

/-- **「攻击的怪兽的攻击力比这张卡的守备力低的场合」**（千根针、两千根针、三千根针）：两只都还在场上，这张卡守备表示 -/
theorem State.trigCond_outlasts (s : State) (who : Side) :
    s.trigCond who .outlasts = true ↔
      who = .opp ∧ ∃ d a, s.fighter .opp = some d ∧ s.fighter .mine = some a ∧ d.pos = .defense ∧
        s.atkOf .mine a < s.defOf .opp d := by
  cases h1 : s.fighter .opp <;> cases h2 : s.fighter .mine <;> simp [State.trigCond, h1, h2]

/-- **「和守备力在这张卡的攻击力以下的表侧表示怪兽战斗的场合」**（黑羽-空风之精）：连接怪兽没有守备力，不算 -/
theorem State.trigCond_overpowers (s : State) (who : Side) :
    s.trigCond who .overpowers = true ↔
      ∃ d m, s.foe who = some d ∧ s.fighter who = some m ∧ d.faceUp = true ∧ d.spec.isLink = false ∧
        s.defOf who.other d ≤ s.atkOf who m := by
  cases h1 : s.foe who <;> cases h2 : s.fighter who <;> simp [State.trigCond, h1, h2, and_assoc]

/-- 两个条件都要成立（剃刀蜥蜴） -/
theorem State.trigCond_and (s : State) (who : Side) (a b : TrigCond) :
    s.trigCond who (.and a b) = true ↔ s.trigCond who a = true ∧ s.trigCond who b = true := by
  simp [State.trigCond]

/-- **「自己场上有这张卡以外的……」**（剃刀蜥蜴）：这张卡自己不算 -/
theorem State.trigCond_ally (s : State) (who : Side) (f : CardFilter) (x : Monster) (hx : s.fighter who = some x) :
    s.trigCond who (.ally f) = true ↔
      ∃ m ∈ (s.player who).monsters, m.faceUp = true ∧ f.matches m.seen = true ∧ m.id ≠ x.id := by
  simp only [State.trigCond, List.any_eq_true, Bool.and_eq_true, hx, Option.all_some, bne_iff_ne, ne_eq, and_assoc]
  exact ⟨fun ⟨m, h1, h2, h3, h4⟩ => ⟨m, h1, h2, h3, Ne.symm h4⟩, fun ⟨m, h1, h2, h3, h4⟩ => ⟨m, h1, h2, h3, Ne.symm h4⟩⟩

/-- **「那只怪兽和这张卡除外」**（异次元的战士；`self` 为假时只有那只怪兽）：发动时记住，不取对象；
直接攻击的话没有那只怪兽，不能发动 -/
theorem State.refFor_banishFoe (s : State) (who : Side) (self : Bool) :
    s.refFor who (.banishFoe self) none = (s.foe who).map fun d =>
      some (.cards (d.id :: if self then ((s.fighter who).map (·.id)).toList else [])) := by
  simp only [State.refFor]
  cases s.foe who <;> rfl

/-- **结算**：记住的怪兽里还在场上的都除外（`State.breaks`：不受怪兽的效果影响的除外），别的怪兽不受影响 -/
theorem State.resolve_banishFoe (s : State) (who : Side) (self : Bool) (ids : List Nat) (x : Option Source)
    (side : Side) :
    ((s.resolve who (.banishFoe self) (some (.cards ids)) x).player side).monsters =
      (s.player side).monsters.filter fun m => !s.breaks (killer true x) side (fun m => ids.contains m.id) m := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
  cases side <;> simp

/-- **「那只怪兽变成守备表示」**（袋鼠冠军）：表侧攻击表示的那只怪兽变成表侧守备表示；已经是守备表示的不变，
连接怪兽没有守备表示，不变 -/
theorem State.resolve_tireFoe (s : State) (who : Side) (id : Nat) (x : Option Source) :
    s.resolve who .tireFoe (some (.monster id)) x =
      s.reposAll { atk := true } who.other (s.reach x who.other (·.id == id)) := rfl

/-- 这三种效果（破坏、除外那只怪兽，变成守备表示）都不会让局面「变大」，都不取对象 -/
theorem TrigEffect.foe_safe (self : Bool) :
    (TrigEffect.banishFoe self).safe = true ∧ TrigEffect.tireFoe.safe = true ∧
      (Effect.banishFoe self).safe = true ∧ Effect.tireFoe.safe = true ∧
      (Effect.banishFoe self).targeted = false ∧ Effect.tireFoe.targeted = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 结算时由对方选、双方都选（强制转移、替身石人、暗黑界的取引、手札断杀……） -/

/-- **结算时由谁选**（`Link.chooser`）：对方选自己的卡的效果（替身石人、武器库盗贼、电气金鱼、强制转移的第二步）是对方 -/
theorem Link.chooser_foe {l : Link}
    (h : (∃ a loose stuck, l.effect = .cede a loose stuck) ∨ (∃ f need, l.effect = .foeDump f need) ∨
      l.effect = .foeDiscard) : l.chooser = l.who.other := by
  rcases h with ⟨a, loose, stuck, h⟩ | ⟨f, need, h⟩ | h <;> simp [Link.chooser, h]

/-- **双方各自从手卡选卡的顺序**：先选的是发动的一方（暗黑界的取引），或者回合玩家（手札断杀，`d.turn`）；然后是另一方 -/
theorem Link.chooser_deal {l : Link} {d : Deal} :
    (l.effect = .deal d → l.chooser = if d.turn then .mine else l.who) ∧
      ∀ hs, l.effect = .dealt d hs → l.chooser = (if d.turn then .mine else l.who).other :=
  ⟨fun h => by simp [Link.chooser, h, Deal.lead], fun hs h => by simp [Link.chooser, h, Deal.lead]⟩

/-- 连锁停在要选卡的一环时，行动的就是选的一方 -/
theorem State.actor_choosing {s : State} {neg : List Nat} {l : Link} {ls : List Link} (hr : s.resolving = some neg)
    (hc : s.chain = l :: ls) : s.actor = l.chooser := by
  simp [State.actor, hr, hc]

/-- **被无效的怪兽效果不选卡**：连锁上那只怪兽的效果已经无效的话，结算到这一环时不停下来问选哪张 -/
theorem State.needsChoice_monNegated {s : State} {neg : List Nat} {pos : Nat} {l : Link} (h : s.monNegated l = true) :
    s.needsChoice neg pos l = false := by
  simp [State.needsChoice, h]

/-- **可以拿去交换的怪兽**：控制权能变更，它离开之后自己的怪兽区还放得下 1 只（虏获装置不看对方的放不放得下，`loose`） -/
theorem State.tradable_iff {s : State} {side : Side} {loose : Bool} {m : Monster} :
    s.tradable side loose m = true ↔
      m.steady = false ∧
        (loose = true ∨ mainCount ((s.player side).monsters.filter (·.id != m.id)) < maxMonsters) := by
  simp [State.tradable]

/-- **强制转移、虏获装置的第一步**：发动的一方选自己场上满足条件、可以拿去交换的 1 只，而且对方也要有这样的怪兽 -/
theorem State.choiceRef_trade {s : State} {who side : Side} {f : MonsterFilter} {loose stuck : Bool} {i : Nat}
    {r : Ref} :
    s.choiceRef who (.trade f loose stuck) (some (.monster side i)) = some r ↔
      side = who ∧ ∃ m, (s.player who).monsters[i]? = some m ∧ s.tradeOk who f loose m = true ∧
        r = .monster m.id := by
  simp only [State.choiceRef]
  constructor
  · intro h
    split at h
    · rename_i m hm
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        exact ⟨rfl, m, hm, hc, by simpa using h.symm⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl, m, hm, hc, rfl⟩
    simp [hm, hc]

/-- **第二步**（强制转移、虏获装置；替身石人只有这一步）：对方选自己场上可以拿去交换的 1 只；先选好的那只（替身石人自己）要还在
发动的一方的场上，没有被战斗破坏 -/
theorem State.choiceRef_cede {s : State} {who side : Side} {a : Nat} {loose stuck : Bool} {i : Nat} {r : Ref} :
    s.choiceRef who (.cede (some a) loose stuck) (some (.monster side i)) = some r ↔
      side = who.other ∧ ∃ n, (s.player who.other).monsters[i]? = some n ∧ s.cedeOk who a loose n = true ∧
        r = .swap a .main n.id .main := by
  simp only [State.choiceRef]
  constructor
  · intro h
    split at h
    · rename_i m hm
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        exact ⟨rfl, m, hm, hc, by simpa using h.symm⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl, m, hm, hc, rfl⟩
    simp [hm, hc]

/-- 选法里有合法的：`canChoose` 的意思 -/
theorem State.canChoose_iff {s : State} {who : Side} {e : Effect} :
    s.canChoose who e = true ↔ ∃ t r, s.choiceRef who e (some t) = some r := by
  simp only [State.canChoose, List.any_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨t, -, r, h⟩
    exact ⟨t, r, h⟩
  · rintro ⟨t, r, h⟩
    obtain ⟨y, hy, hm⟩ := State.mem_choiceTargets h
    simp only [Option.some.injEq] at hy
    subst hy
    exact ⟨t, hm, r, h⟩

/-- **强制转移、虏获装置的发动条件**：双方都有可以拿去交换的怪兽（自己的要满足条件） -/
theorem State.refFor_trade {s : State} {who : Side} {f : MonsterFilter} {loose stuck : Bool} :
    (s.refFor who (.trade f loose stuck) none).isSome = true ↔
      ∃ m ∈ (s.player who).monsters, s.tradeOk who f loose m = true := by
  have h0 : (s.refFor who (.trade f loose stuck) none).isSome = s.canChoose who (.trade f loose stuck) := by
    simp only [State.refFor]
    split <;> simp_all
  rw [h0, State.canChoose_iff]
  constructor
  · rintro ⟨t, r, h⟩
    cases t with
    | monster side i =>
      obtain ⟨-, m, hm, hok, -⟩ := State.choiceRef_trade.1 h
      exact ⟨m, List.mem_of_getElem? hm, hok⟩
    | _ => simp [State.choiceRef] at h
  · rintro ⟨m, hm, hok⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    exact ⟨.monster who i, .monster m.id, State.choiceRef_trade.2 ⟨rfl, m, hi, hok, rfl⟩⟩

/-- **替身石人不在自己场上了**（被破坏、控制权已经变更）或者被战斗破坏了：对方不选怪兽，什么也不做 -/
theorem State.canChoose_cede_gone {s : State} {who : Side} {a : Nat} {loose stuck : Bool}
    (h : ∀ m, (s.player who).monster? a = some m → m.doomed = true) :
    s.canChoose who (.cede (some a) loose stuck) = false := by
  cases hc : s.canChoose who (.cede (some a) loose stuck) with
  | false => rfl
  | true =>
    obtain ⟨t, r, h1⟩ := State.canChoose_iff.1 hc
    cases t with
    | monster side i =>
      obtain ⟨-, n, -, hok, -⟩ := State.choiceRef_cede.1 h1
      simp only [State.cedeOk, Bool.and_eq_true, Option.any_eq_true] at hok
      obtain ⟨⟨m, hm, h2⟩, -⟩ := hok
      simp [h m hm] at h2
    | _ => simp [State.choiceRef] at h1

/-- **第一步选完，换对方选**：强制转移的发动者选好了自己的怪兽 `a`，场面什么都没有变，这一环换成第二步，由对方行动 -/
theorem State.goOn_trade {s : State} {neg : List Nat} {l : Link} {ls : List Link} {f : MonsterFilter}
    {loose stuck : Bool} {a : Nat} (hr : s.resolving.isSome = true) (ht : l.trig = none)
    (he : l.effect = .trade f loose stuck) (hf : l.ref = some (.monster a)) :
    s.goOn neg l ls = { s with chain := { l with effect := .cede (some a) loose stuck, ref := none } :: ls } ∧
      (s.goOn neg l ls).actor = l.who.other := by
  have h1 : s.goOn neg l ls =
      { s with chain := { l with effect := .cede (some a) loose stuck, ref := none } :: ls } := by
    simp [State.goOn, Link.next, ht, he, hf]
  refine ⟨h1, ?_⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hr
  rw [h1]
  exact State.actor_choosing (l := { l with effect := .cede (some a) loose stuck, ref := none }) hn rfl

/-- **两边都选好了**：交换控制权（`State.swapPair`，和强制切断那样的卡一样） -/
theorem State.resolve_cede (s : State) (who : Side) (o : Option Nat) (loose stuck : Bool) (a b : Nat) (z w : Zone)
    (x : Option Source) :
    s.resolve who (.cede o loose stuck) (some (.swap a z b w)) x = s.swapPair a z b w false stuck x := rfl

/-- **武器库盗贼、黑蝎盗掘团**：对方从自己的卡组选满足条件的卡 -/
theorem State.choiceRef_foeDump {s : State} {who : Side} {f : CardFilter} {need : Bool} {i : Nat} {r : Ref} :
    s.choiceRef who (.foeDump f need) (some (.deck i false)) = some r ↔
      ∃ c, (s.player who.other).deck[i]? = some c ∧ f.matches c = true ∧ r = .card true c false := by
  simp only [State.choiceRef]
  constructor
  · intro h
    split at h
    · rename_i c hc
      split at h
      · rename_i hf
        exact ⟨c, hc, hf, by simpa using h.symm⟩
      · contradiction
    · contradiction
  · rintro ⟨c, hc, hf, rfl⟩
    simp [hc, hf]

/-- **武器库盗贼、黑蝎盗掘团的结算**：选的卡从对方的卡组送去对方的墓地，自己这边不变 -/
theorem State.resolve_foeDump {s : State} {who : Side} {f : CardFilter} {need : Bool} {c : Card} {b : Bool}
    {x : Option Source} (h : (s.player who.other).deck.contains c = true) :
    ((s.resolve who (.foeDump f need) (some (.card true c b)) x).player who.other).deck =
        (s.player who.other).deck.erase c ∧
      ((s.resolve who (.foeDump f need) (some (.card true c b)) x).player who.other).grave =
        (s.player who.other).grave ++ [c] ∧
      (s.resolve who (.foeDump f need) (some (.card true c b)) x).player who = s.player who := by
  simp only [State.resolve, h, ↓reduceIte]
  cases who <;> exact ⟨rfl, rfl, rfl⟩

/-- **武器库盗贼的发动条件**：对方卡组有卡就行（有没有装备魔法不看）；黑蝎盗掘团（必发）总能发动 -/
theorem State.refFor_foeDump (s : State) (who : Side) (f : CardFilter) (need : Bool) :
    (s.refFor who (.foeDump f need) none).isSome = (!need || !(s.player who.other).deck.isEmpty) := by
  simp only [State.refFor]
  split <;> simp_all

/-- **电气金鱼的结算**：对方选的手卡丢弃去对方的墓地，它「被对方的效果丢弃时」的效果（暗黑界、伊比）诱发 -/
theorem State.resolve_foeDiscard {s : State} {who : Side} {c : Card} {b : Bool} {x : Option Source}
    (h : (s.player who.other).hand.contains c = true) :
    ((s.resolve who .foeDiscard (some (.card false c b)) x).player who.other).hand =
        (s.player who.other).hand.erase c ∧
      ((s.resolve who .foeDiscard (some (.card false c b)) x).player who.other).grave =
        (s.player who.other).grave ++ [c] ∧
      (s.resolve who .foeDiscard (some (.card false c b)) x).pending =
        segoc (s.pending ++ discardFires who.other true true [c]) := by
  simp only [State.resolve, h, ↓reduceIte]
  cases who <;> exact ⟨rfl, rfl, rfl⟩

/-- **礼物卡的发动条件**：对方有手卡，卡组有 `n` 张以上 -/
theorem State.refFor_foeReset (s : State) (who : Side) (n : Nat) :
    (s.refFor who (.foeReset n) none).isSome = true ↔
      (s.player who.other).hand ≠ [] ∧ n ≤ (s.player who.other).deck.length := by
  simp only [State.refFor]
  split <;> simp_all

/-- **礼物卡的结算**：对方的手卡全部丢弃，抽 `n` 张；结算时对方没有手卡了的话什么也不做（ygopro：
`if Duel.SendtoGrave(g,REASON_EFFECT+REASON_DISCARD)~=0`） -/
theorem State.resolve_foeReset (s : State) (who : Side) (n : Nat) (r : Option Ref) (x : Option Source) :
    s.resolve who (.foeReset n) r x =
      if (s.player who.other).hand.isEmpty then s
      else (s.modifyPlayer who.other (·.handReset (some n))).addPending
        (discardFires who.other true true (s.player who.other).hand) := rfl

/-- **暗黑界的取引、手札断杀的发动条件**（这张卡离开手卡之后）：双方都抽得到那么多张；不先抽卡的话双方的手卡还要够 -/
theorem State.refFor_deal (s : State) (who : Side) (d : Deal) :
    (s.refFor who (.deal d) none).isSome = true ↔
      ∀ w : Side, d.first + d.last ≤ (s.player w).deck.length ∧
        (d.first ≠ 0 ∨ d.lose ≤ (s.player w).hand.length) := by
  have h0 : (s.refFor who (.deal d) none).isSome = [Side.mine, .opp].all fun w =>
      decide (d.first + d.last ≤ (s.player w).deck.length) &&
        (d.first != 0 || decide (d.lose ≤ (s.player w).hand.length)) := by
    simp only [State.refFor]
    generalize [Side.mine, .opp].all _ = b
    cases b <;> rfl
  rw [h0]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  exact ⟨fun h w => match w with | .mine => h.1 | .opp => h.2, fun h => ⟨h .mine, h .opp⟩⟩

/-- 手札断杀这张卡不算在手卡里：发动时先离开手卡，再看手卡的张数 -/
theorem Effect.costFirst_deal (d : Deal) : (Effect.deal d).costFirst = true := rfl

/-- **一方的处理**（选法合法、抽得到时）：手卡少了选的 `lose` 张、多了抽的，墓地正好多了选的张数，场上不变 -/
theorem Player.deal_spec {p : Player} {d : Deal} {hs : List Nat} (hd : d.first ≤ p.deck.length)
    (hok : p.dealOk d hs = true) :
    (p.deal d hs).grave.length = p.grave.length + min d.lose (p.hand.length + d.first) ∧
      (p.deal d hs).monsters = p.monsters ∧ (p.deal d hs).spellTraps = p.spellTraps ∧
      (d.first + d.last ≤ p.deck.length → (p.deal d hs).hand.length + min d.lose (p.hand.length + d.first) =
        p.hand.length + d.first + d.last) := by
  have hok' : p.discardOk d.first d.lose hs = true := by simpa [Player.dealOk, hd] using hok
  obtain ⟨h1, h2, h3, h4, h5⟩ := Player.drawDiscard_spec hok'
  refine ⟨h2, h4, h5, fun h => ?_⟩
  simp only [Player.deal, Player.draw, List.length_append, List.length_take] at h1 h3 ⊢
  omega

/-- **抽不到卡的一方不丢弃**：暗黑界的取引结算时卡组是空的话只能选空的 -/
theorem Player.dealOk_short {p : Player} {d : Deal} {hs : List Nat} (h : p.deck.length < d.first) :
    p.dealOk d hs = true ↔ hs = [] := by
  have : ¬ d.first ≤ p.deck.length := by omega
  simp [Player.dealOk, this]

/-- **第一步选完，换另一方选**：双方的手卡都还没有变，这一环换成第二步，由另一方行动 -/
theorem State.goOn_deal {s : State} {neg : List Nat} {l : Link} {ls : List Link} {d : Deal} {hs : List Nat}
    (hr : s.resolving.isSome = true) (ht : l.trig = none) (he : l.effect = .deal d) (hf : l.ref = some (.discard hs)) :
    s.goOn neg l ls = { s with chain := { l with effect := .dealt d hs, ref := none } :: ls } ∧
      (s.goOn neg l ls).actor = (d.lead l.who).other := by
  have h1 : s.goOn neg l ls = { s with chain := { l with effect := .dealt d hs, ref := none } :: ls } := by
    simp [State.goOn, Link.next, ht, he, hf]
  refine ⟨h1, ?_⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hr
  rw [h1]
  exact State.actor_choosing (l := { l with effect := .dealt d hs, ref := none }) hn rfl

/-- **两边都选好了，一起处理**：先选的一方按 `gs`、另一方按 `hs` -/
theorem State.resolve_dealt {s : State} {who : Side} {d : Deal} {gs hs : List Nat} {x : Option Source}
    (h1 : (s.player (d.lead who)).dealOk d gs = true) (h2 : (s.player (d.lead who).other).dealOk d hs = true) :
    (s.resolve who (.dealt d gs) (some (.discard hs)) x).player (d.lead who) = (s.player (d.lead who)).deal d gs ∧
      (s.resolve who (.dealt d gs) (some (.discard hs)) x).player (d.lead who).other =
        (s.player (d.lead who).other).deal d hs := by
  simp only [State.resolve, h1, h2, Bool.and_self, ↓reduceIte]
  generalize d.lead who = a
  cases a <;> exact ⟨rfl, rfl⟩

/-- **手札断杀不是丢弃**（`discard` 为假）：送去墓地的卡「被丢弃时」的效果不诱发 -/
theorem State.resolve_dealt_send {s : State} {who : Side} {d : Deal} {gs : List Nat} {r : Option Ref}
    {x : Option Source} (h : d.discard = false) (hp : s.pending = segoc s.pending) :
    (s.resolve who (.dealt d gs) r x).pending = s.pending := by
  rcases r with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> simp only [State.resolve]
  split
  · simp only [h, Bool.false_eq_true, ↓reduceIte, State.addPending, List.append_nil]
    generalize d.lead who = a
    cases a <;> exact hp.symm
  · rfl

/-- **对方的卡是被对方的效果丢弃的**：暗黑界的取引结算后诱发的效果，自己的是「被自己的效果丢弃」，对方的是
「被对方的效果丢弃」（伊比、电蛇只有对方的会诱发） -/
theorem State.resolve_dealt_pending {s : State} {who : Side} {d : Deal} {gs hs : List Nat} {x : Option Source}
    (ht : d.turn = false) (hd : d.discard = true) (h1 : (s.player who).dealOk d gs = true)
    (h2 : (s.player who.other).dealOk d hs = true) :
    (s.resolve who (.dealt d gs) (some (.discard hs)) x).pending =
      segoc (s.pending ++ (discardFires who true false (pickIdxs gs ((s.player who).draw d.first).hand) ++
        discardFires who.other true true (pickIdxs hs ((s.player who.other).draw d.first).hand))) := by
  have hl : d.lead who = who := by simp [Deal.lead, ht]
  simp only [State.resolve, hl, h1, h2, hd, Bool.and_self, ↓reduceIte]
  cases who <;> rfl

/-- 对方选、双方选的这些效果都不取对象；第一步（`trade`、`deal`）因为要选两次不算「安全」，其他的都是 -/
theorem Effect.yield_family (f : MonsterFilter) (g : CardFilter) (a : Option Nat) (loose stuck need : Bool) (n : Nat)
    (d : Deal) (hs : List Nat) :
    (Effect.cede a loose stuck).safe = true ∧ (Effect.foeDump g need).safe = true ∧ Effect.foeDiscard.safe = true ∧
      (Effect.foeReset n).safe = true ∧ (Effect.dealt d hs).safe = true ∧ (Effect.trade f loose stuck).safe = false ∧
      (Effect.deal d).safe = false ∧ (Effect.trade f loose stuck).targeted = false ∧
      (Effect.cede a loose stuck).targeted = false ∧ (Effect.foeDump g need).targeted = false ∧
      Effect.foeDiscard.targeted = false ∧ (Effect.deal d).targeted = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 把场上的卡送去墓地：不是破坏、不是解放（马骨的对价、非常食、即神佛、No.50 黑玉米号、地磅计量） -/

/-- **什么时候诱发**：不破坏地送去墓地的怪兽（`Gone.sent`），「从场上送去墓地时」的效果诱发，「被解放时」「被破坏
送去墓地时」「被战斗破坏时」「作为素材时」的不诱发 -/
theorem TrigWhen.sent_firesOn (e f : Bool) (h : MatFor) (g : CardFilter) :
    TrigWhen.toGrave.firesOn (.toGrave .sent) = true ∧ TrigWhen.tributed.firesOn (.toGrave .sent) = false ∧
      (TrigWhen.destroyed e f).firesOn (.toGrave .sent) = false ∧
      TrigWhen.battleDestroyed.firesOn (.toGrave .sent) = false ∧
      (TrigWhen.material h g).firesOn (.toGrave .sent) = false := by
  cases e <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **能不能作为代价送去墓地**：衍生物、灵摆怪兽（离场时去不了墓地）、要被战斗破坏的怪兽不可以，
「不能解放」的怪兽可以 -/
theorem Monster.payable_send (m : Monster) :
    m.payable true = true ↔ m.token = false ∧ m.spec.scale = none ∧ m.doomed = false := by
  simp [Monster.payable, and_assoc]

theorem Monster.payable_noRelease (m : Monster) (b : Bool) :
    ({ m with noRelease := b } : Monster).payable true = m.payable true ∧
      (m.payable = true ↔ m.noRelease = false) := by
  simp [Monster.payable]

/-- **代价是把怪兽送去墓地**（马骨的对价、六武众之理……）：选的正好是自己场上的 `n` 只（编号从小到大），都满足 `f`，
都去得了墓地 -/
theorem Cost.ok_tribute_send (p : Player) (n : Nat) (f : MonsterFilter) (d : List Nat) :
    (Cost.tribute n f false true).ok p d = true ↔
      strictlyIncreasing d = true ∧ d.length = n ∧ (∀ j ∈ d, j < p.monsters.length) ∧
        ∀ m ∈ pickIdxs d p.monsters, f.matches .mine .mine m = true ∧ m.payable true = true := by
  simp [Cost.ok, and_assoc]

/-- **代价是把魔法·陷阱卡送去墓地**（魔法花盆、平行龙卷；非常食是 `more`：`n` 张以上任意张）：选的是自己魔法与陷阱区的
卡（发动的卡已经离开），都满足 `f`，不能是灵摆区的灵摆怪兽卡；`up` 的话都要是表侧表示 -/
theorem Cost.ok_sendST (p : Player) (n : Nat) (f : CardFilter) (up more : Bool) (d : List Nat) :
    (Cost.sendST n f up more).ok p d = true ↔
      strictlyIncreasing d = true ∧ (if more = true then n ≤ d.length else d.length = n) ∧
        (∀ j ∈ d, j < p.spellTraps.length) ∧
        ∀ c ∈ pickIdxs d p.spellTraps, f.matches c.card = true ∧ c.card.isMonster = false ∧
          (up = true → c.faceUp = true) := by
  cases more <;> cases up <;> simp [Cost.ok, and_assoc]

/-- **送去墓地的魔法·陷阱卡离场**：选的卡不在自己的魔法与陷阱区了（按编号） -/
theorem State.payTributes_sendST (s : State) (who : Side) (n : Nat) (f : CardFilter) (up more : Bool) (d : List Nat) :
    ∀ c ∈ ((s.payTributes who (.sendST n f up more) d).player who).spellTraps,
      ∀ x ∈ pickIdxs d (s.player who).spellTraps, x.id ≠ c.id := by
  intro c hc x hx he
  have h1 : c ∈ ((s.removeSpellTraps who (fun y => (pickIdxs d (s.player who).spellTraps).any (·.id == y.id))
    false true).player who).spellTraps := hc
  have h2 := State.removeSpellTraps_ids s who (fun k => (pickIdxs d (s.player who).spellTraps).any (·.id == k))
    false true c h1
  simp only [List.any_eq_false, beq_iff_eq] at h2
  exact h2 x hx he

/-- **非常食**：回复的基本分是 `m` × 送去墓地的张数（发动时定下来）；**继承之力**：上升的攻击力是送去墓地的怪兽
原本的攻击力 -/
theorem Cost.effectOf_send (k m n : Nat) (f : CardFilter) (g : MonsterFilter) (ms : List Monster) (p : Pump) :
    (Cost.sendST n f false true).effectOf k ms (.gainLP m) = .gainLP (m * k) ∧
      (Cost.tribute n g true true).effectOf k ms (.pump p) = .pump { p with n := (ms.map (·.spec.atk)).sum } ∧
      (Cost.sendST n f).effectOf k ms (.gainLP m) = .gainLP m := ⟨rfl, rfl, rfl⟩

/-- **即神佛、暗黑终结龙的结算**：双方场上少了的只有这只怪兽（来源不影响的情况）；`still` 的话它换了控制者就留在场上 -/
theorem State.sendOff_monsters (s : State) (who side : Side) (h : Send) (id : Nat) :
    ((s.sendOff who h id).player side).monsters = (s.player side).monsters.filter fun m =>
      !(m.id == id && (!h.still || h.f.side.all fun r => side == if r == .mine then who else who.other)) := by
  have key : ∀ (t : State) (n : Nat), ((t.modifyPlayer who.other (·.damage n)).player side).monsters =
      (t.player side).monsters := by
    intro t n
    rw [State.player_modifyPlayer]
    split <;> rfl
  unfold State.sendOff
  simp only [killer_none, State.breaks_none]
  split
  · rw [key, State.removeMonsters_monsters, State.removeMonsters_monsters]
    cases side <;> simp
  · rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
    cases side <;> simp

/-- **不是破坏**：「不会被效果破坏」（没有「不受影响」）的怪兽照样被送去墓地：送不走的只有不受这个效果影响的怪兽 -/
theorem State.sendOff_spares (s : State) (x : Option Source) (side : Side) (m : Monster) :
    s.spares (killer true x) side m = s.immune x side m := State.spares_ban s x side m

/-- 不受这个效果影响的怪兽留在场上 -/
theorem State.sendOff_immune {s : State} {who side : Side} {h : Send} {id : Nat} {x : Option Source} {m : Monster}
    (hm : m ∈ (s.player side).monsters) (hi : s.immune x side m = true) :
    m ∈ ((s.sendOff who h id x).player side).monsters := by
  have hs : s.spares (killer true x) side m = true := by rw [State.spares_ban]; exact hi
  have h1 : ∀ (t : State) (n : Nat), m ∈ (t.player side).monsters →
      m ∈ ((t.modifyPlayer who.other (·.damage n)).player side).monsters := by
    intro t n ht
    rw [State.player_modifyPlayer]
    split <;> exact ht
  have h2 : ∀ (t : State) (w : Side) (pred : Monster → Bool), m ∈ (t.player side).monsters →
      m ∈ ((t.removeMonsters w (s.breaks (killer true x) w pred) false true).player side).monsters := by
    intro t w pred ht
    rw [State.removeMonsters_monsters]
    split
    · rename_i hw
      subst hw
      exact List.mem_filter.2 ⟨ht, by simp [State.breaks, hs]⟩
    · exact ht
  unfold State.sendOff
  dsimp only
  split
  · exact h1 _ _ (h2 _ _ _ (h2 _ _ _ hm))
  · exact h2 _ _ _ (h2 _ _ _ hm)

/-- **没有对象、对象不是怪兽的话什么都不做** -/
theorem State.resolve_sendMonster (s : State) (who : Side) (h : Send) (id : Nat) (x : Option Source) :
    s.resolve who (.sendMonster h) none x = s ∧
      s.resolve who (.sendMonster h) (some (.monster id)) x = s.sendOff who h id x := ⟨rfl, rfl⟩

/-- **「这张卡的攻击力下降……，那样做的话」**（暗黑终结龙、堕天使 迪赛尔）：结算时这张卡不在场上了、变成了里侧表示、
数值不够了的话，什么都不处理（那只怪兽也留在场上） -/
theorem State.resolve_sendMonster_toll {s : State} {who : Side} {h : Send} {t id : Nat} {x : Option Source} {g : Grow}
    (hg : h.toll = some g)
    (hn : ∀ side m, s.findMon id = some (side, m) → m.faceUp = false ∨ s.tollOk side g m = false) :
    s.resolve who (.sendMonster h) (some (.cards [t, id])) x = s := by
  simp only [State.resolve, hg]
  cases hf : s.findMon id with
  | none => rfl
  | some p =>
    obtain ⟨side, m⟩ := p
    rcases hn side m hf with h1 | h1 <;> simp [h1]

/-- 够的话这张卡的数值下降，那只怪兽送去墓地 -/
theorem State.resolve_sendMonster_paid {s : State} {who side : Side} {h : Send} {t id : Nat} {x : Option Source}
    {g : Grow} {m : Monster} (hg : h.toll = some g) (hf : s.findMon id = some (side, m)) (hu : m.faceUp = true)
    (ho : s.tollOk side g m = true) :
    s.resolve who (.sendMonster h) (some (.cards [t, id])) x =
      ((s.updateMonster .mine id (·.grown g g.n)).updateMonster .opp id (·.grown g g.n)).sendOff who h t x := by
  simp [State.resolve, hg, hf, hu, ho]

/-- **数值够不够看现在的**（`State.tollOk`）：攻击力至少是 `g.n`，写着守备力的话守备力也要 -/
theorem State.tollOk_iff (s : State) (side : Side) (g : Grow) (m : Monster) :
    s.tollOk side g m = true ↔ g.n ≤ s.atkOf side m ∧ (g.dfn = true → g.n ≤ s.defOf side m) := by
  cases hd : g.dfn <;> simp [State.tollOk, hd]

/-- **发动时选的对象**：满足 `h.f`，现在的攻击力不超过 `h.maxAtk`（No.50 黑玉米号：不超过这张卡的攻击力） -/
theorem State.refFor_sendMonster {s : State} {who side : Side} {h : Send} {i : Nat} {r : Option Ref}
    (hr : s.refFor who (.sendMonster h) (some (.monster side i)) = some r) :
    ∃ m, (s.player side).monsters[i]? = some m ∧ h.f.matches who side m = true ∧
      (∀ n, h.maxAtk = some n → s.atkOf side m ≤ n) ∧ r = some (.monster m.id) := by
  simp only [State.refFor] at hr
  cases hm : (s.player side).monsters[i]? with
  | none => simp [hm] at hr
  | some m =>
    simp only [hm] at hr
    split at hr
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      refine ⟨m, rfl, hok.1, fun n hn => by simpa [hn] using hok.2, ?_⟩
      simpa using hr.symm
    · contradiction

/-- **No.50 黑玉米号**：只能选对方场上攻击力在这张卡的攻击力以下的表侧表示怪兽 -/
theorem IgnEffect.eval_sendBelow (burn atk own : Nat) :
    (IgnEffect.sendBelow burn).eval atk own =
      .sendMonster { f := { side := some .opp }, maxAtk := some own, burn } := rfl

/-- **地磅计量的发动条件**：对方场上的怪兽比自己的多 `gap` 只以上 -/
theorem State.refFor_foeKeep (s : State) (who : Side) (gap : Nat) :
    s.refFor who (.foeKeep gap) none = some none ↔
      (s.player who).monsters.length + gap ≤ (s.player who.other).monsters.length := by
  simp [State.refFor]

/-- **地磅计量的结算**：对方选 1 只留下，剩下的都送去墓地；自己的怪兽不变 -/
theorem State.resolve_foeKeep (s : State) (who : Side) (gap id : Nat) (x : Option Source) :
    ((s.resolve who (.foeKeep gap) (some (.monster id)) x).player who.other).monsters =
        (s.player who.other).monsters.filter (·.id == id) ∧
      ((s.resolve who (.foeKeep gap) (some (.monster id)) x).player who).monsters = (s.player who).monsters := by
  simp only [State.resolve]
  rw [State.removeMonsters_monsters, State.removeMonsters_monsters]
  constructor
  · simp only [↓reduceIte]
    congr 1
    funext m
    simp [bne]
  · cases who <;> rfl

/-- 留下哪一只由对方选 -/
theorem Link.chooser_foeKeep {l : Link} {gap : Nat} (h : l.effect = .foeKeep gap) :
    l.chooser = l.who.other := by
  simp [Link.chooser, h]

/-- **陷阱吞噬者**（`ProcCost.send`）：代价是对方场上 1 张满足 `f` 的表侧表示的魔法·陷阱卡（灵摆区的灵摆怪兽卡不行），
还要有放怪兽的位置 -/
theorem State.procCostOk_send (s : State) (n : Nat) (f : CardFilter) (j : Nat) :
    s.procCostOk n (.send f) [j] = true ↔ ∃ c, s.opp.spellTraps[j]? = some c ∧ c.faceUp = true ∧
      f.matches c.card = true ∧ c.card.isMonster = false ∧ mainCount s.me.monsters < maxMonsters := by
  cases h : s.opp.spellTraps[j]? <;> simp [State.procCostOk, h, and_assoc]

/-- 陷阱吞噬者的代价付了之后，那张卡离开对方的魔法与陷阱区 -/
theorem State.payProc_send (s : State) (f : CardFilter) (cs : List Nat) :
    ∀ c ∈ (s.payProc (.send f) cs).opp.spellTraps, ∀ x ∈ pickIdxs cs s.opp.spellTraps, x.id ≠ c.id := by
  intro c hc x hx he
  have h1 : c ∈ ((s.removeSpellTraps .opp (fun y => (pickIdxs cs s.opp.spellTraps).any (·.id == y.id))
    false true).player .opp).spellTraps := hc
  have h2 := State.removeSpellTraps_ids s .opp (fun k => (pickIdxs cs s.opp.spellTraps).any (·.id == k)) false true
    c h1
  simp only [List.any_eq_false, beq_iff_eq] at h2
  exact h2 x hx he

/-- **深渊激流**（`Sweep.send`）：不是破坏，「不会被效果破坏」的怪兽也送去墓地 -/
theorem Sweep.send_not_destroy (w : Sweep) (h : w.send = true) (s : State) (x : Option Source) (side : Side)
    (m : Monster) : s.spares (killer w.send x) side m = s.immune x side m := by
  rw [h]
  exact State.spares_ban s x side m

/-- 「把这张卡送去墓地」（黑龙之雏、凤凰花种、三眼死灵）、「把……怪兽送去墓地」的起动效果的代价的原因是 `Gone.sent`，
解放的是 `Gone.released` -/
theorem IgnCost.why_send (n : Nat) (f : MonsterFilter) :
    (IgnCost.self true).why = .sent ∧ (IgnCost.tribute n f true).why = .sent ∧
      (IgnCost.self).why = .released ∧ (IgnCost.tribute n f).why = .released := ⟨rfl, rfl, rfl, rfl⟩

/-- 这些效果里，把对象送去墓地的取对象、「安全」，对方选留下的怪兽的不取对象 -/
theorem Effect.send_family (h : Send) (gap : Nat) :
    (Effect.sendMonster h).targeted = true ∧ (Effect.sendMonster h).safe = true ∧
      (Effect.foeKeep gap).targeted = false ∧ (Effect.foeKeep gap).safe = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 解放 1 只就行的上级召唤，看解放了什么的诱发效果，把魔法·陷阱卡全部除外 -/

/-- **「可以把 1 只……怪兽解放作上级召唤」**（光神机-轰龙、堕天使 迪赛尔、异虫王）：7 星以上的怪兽的一种方法
（`State.oneWays`）条件成立、第 `t` 只怪兽满足它的条件、解放之后主要怪兽区放得下的话，只解放它就能通常召唤。
要解放的怪兽是表侧表示还是里侧表示都可以 -/
theorem State.summonOk_one {s : State} {c : Card} {spec : MonsterSpec} {t : Nat} {m : Monster} {w : OneTribute}
    (hm : s.me.monsters[t]? = some m) (hl : 7 ≤ spec.level) (ht : m.noTribute = false)
    (hr : mainCount (dropIdxs [t] s.me.monsters) < maxMonsters) (hw : w ∈ s.oneWays spec)
    (hc : s.procCond w.cond = true) (hf : w.f.matches m.seen = true) : s.summonOk c spec .attack [t] = true := by
  have h : s.oneTributeOk spec .attack [t] = true :=
    State.oneTributeOk_iff.2 ⟨t, m, rfl, hm, hl, ht, hr, w, hw, rfl, hc, hf⟩
  simp [State.summonOk, h]

/-- 只有 7 星以上（普通的上级召唤要解放 2 只）的怪兽才有这种方法（上级召唤力也写着「7 星以上」） -/
theorem State.oneTributeOk_low {s : State} {spec : MonsterSpec} {pos : Position} {ts : List Nat}
    (h : spec.level < 7) : s.oneTributeOk spec pos ts = false := by
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨_, _, _, _, hl, _⟩ := State.oneTributeOk_iff.1 ha
  omega

/-- **「盖放不能」**：方法都只管召唤的话（`OneTribute.set` 为假：ygopro 只有 `EFFECT_SUMMON_PROC`），不能只解放 1 只盖放 -/
theorem State.oneTributeOk_attackOnly {s : State} {spec : MonsterSpec} {ts : List Nat}
    (h : ∀ w ∈ s.oneWays spec, w.set = false) : s.oneTributeOk spec .faceDown ts = false := by
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨_, _, _, _, _, _, _, w, hw, hp, _⟩ := State.oneTributeOk_iff.1 ha
  simp [h w hw] at hp

/-- 怪兽自己的方法 -/
theorem State.oneWays_own (s : State) {spec : MonsterSpec} {w : OneTribute} (h : spec.oneTribute = some w) :
    w ∈ s.oneWays spec := by
  simp [State.oneWays, h]

/-- **上级召唤力**（`Aura.oneTribute`）：在自己场上表侧表示、效果没有被无效的话，每一只 7 星以上的怪兽都多一种方法，
盖放也可以 -/
theorem State.oneWays_aura {s : State} {c : SetCard} {f : CardFilter} (hc : c ∈ s.me.spellTraps)
    (hu : c.faceUp = true) (ho : s.auraOff c = false) (ha : .oneTribute f ∈ c.card.kind.auras) (spec : MonsterSpec) :
    { f, set := true } ∈ s.oneWays spec := by
  refine List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨c, hc, ?_⟩))
  simp only [hu, ho, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact List.mem_filterMap.2 ⟨_, ha, rfl⟩

/-- **鲛颚人**：解放的怪兽里有别的属性的话，不能通常召唤也不能盖放 -/
theorem State.normalSummon_tributeAttr {s : State} {i : Nat} {ts : List Nat} {pos : Position} {c : Card}
    {spec : MonsterSpec} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (h : spec.tributeAttrs ≠ [])
    {m : Monster} (hm : m ∈ pickIdxs ts s.me.monsters) (hr : m.spec.attr ∉ spec.tributeAttrs) :
    s.normalSummon i ts pos = none := by
  have h1 : (pickIdxs ts s.me.monsters).all (fun m => spec.tributeAttrs.contains m.spec.attr) = false := by
    rw [Bool.eq_false_iff]
    intro ha
    have := List.all_eq_true.1 ha m hm
    simp [hr] at this
  have h2 : spec.normalOk pos (pickIdxs ts s.me.monsters) = false := by
    simp only [MonsterSpec.normalOk, h1, Bool.or_false]
    simp [h]
  unfold State.normalSummon
  simp [hc, hk, h2]

/-- **「把龙族怪兽解放作上级召唤成功时」**（虎龙、次世代军队、战甲机人 铠电合）：只在通常召唤成功时诱发，解放的卡里
至少要有 1 张满足条件的 -/
theorem TrigWhen.firesOn_raised {f : CardFilter} {ev : TrigEvent} (h : (TrigWhen.raised f).firesOn ev = true) :
    ∃ ts, ev = .normalSummon ts ∧ ∃ c ∈ ts, f.matches c = true := by
  cases ev <;> simp only [TrigWhen.firesOn, Bool.false_eq_true] at h
  exact ⟨_, rfl, List.any_eq_true.1 h⟩

/-- **邪帝 盖乌斯**（`State.burnIf`）：离场了的卡里有满足条件的怪兽卡的话对方受到伤害；不是这样的话（光属性怪兽、
魔法·陷阱卡）没有伤害 -/
theorem State.burnIf_lp (s : State) (side w : Side) (f : CardFilter) (k : Nat) (cs : List Card) :
    ((s.burnIf side (some (f, k)) cs).player w).lp =
      (s.player w).lp - if side = w ∧ ∃ c ∈ cs, c.isMonster = true ∧ f.matches c = true then s.takes side k else 0 := by
  have h : (cs.any fun c => c.isMonster && f.matches c) = true ↔
      ∃ c ∈ cs, c.isMonster = true ∧ f.matches c = true := by
    simp [List.any_eq_true]
  unfold State.burnIf
  by_cases hc : ∃ c ∈ cs, c.isMonster = true ∧ f.matches c = true
  · simp only [h.2 hc, hc, ↓reduceIte, and_true]
    generalize s.takes side k = j
    cases side <;> cases w <;> simp [State.modifyPlayer, State.player, Player.damage]
  · have h' := mt h.1 hc
    simp only [h', hc, and_false, ↓reduceIte, Bool.false_eq_true, Nat.sub_zero]

/-- **战甲机人 铠电合**（`Sweep.ban`）：不是破坏，是除外，和「不会被效果破坏」没有关系 -/
theorem Sweep.ban_not_destroy (w : Sweep) (h : w.ban = true) (s : State) (x : Option Source) (side : Side)
    (m : Monster) : s.spares (killer (w.send || w.ban) x) side m = s.immune x side m := by
  rw [h, Bool.or_true]
  exact State.spares_ban s x side m

/-- 除外的魔法与陷阱区的卡都放到除外区（离场时的效果不诱发：`State.dropSpellTraps_banish_pending`） -/
theorem State.dropSpellTraps_banish (s : State) (side : Side) (pred : SetCard → Bool) (g : Bool) :
    ((s.dropSpellTraps side pred true g).player side).banished =
      (s.player side).banished ++ ((s.player side).spellTraps.filter pred).map (·.card) := by
  cases side <;> simp [State.dropSpellTraps, State.addPending, State.modifyPlayer, State.player, Player.put]

/-- **虎龙**（`FieldFilter.noField`）：「魔法与陷阱区盖放的卡」不包括场地区的 -/
theorem State.spotId_noField {s : State} {who side : Side} {f : FieldFilter} {i : Nat} {c : SetCard}
    (h : f.noField = true) (hc : (s.player side).spellTraps[i]? = some c) (hk : c.card.kind.isField = true) :
    s.spotId who f ⟨side, false, i⟩ = none := by
  simp [State.spotId, hc, h, hk]

/-- **投人的巨魔**（`MonsterFilter.noToken`）：衍生物不算（衍生物也是通常怪兽） -/
theorem MonsterFilter.matches_noToken {f : MonsterFilter} {who side : Side} {m : Monster} (h : f.noToken = true)
    (ht : m.token = true) : f.matches who side m = false := by
  simp [MonsterFilter.matches, h, ht]

/-! ## 「不能发动……」（暗黑之侵略者、真空鼬鼠、电气长颈鹿、魔法族之里、魔钟洞、超次元机器人 银河破坏王） -/

/-- **不能发动魔法卡·陷阱卡·手卡的怪兽的效果**：`State.gagged` 的话，有优先权的一方不能发动这张卡
（从手卡发动、盖放的都一样，`State.condOk` 不成立） -/
theorem State.canActivate_gagged {s : State} {c : Card} (h : s.gagged s.priority c.kind.act = true) (fromHand : Bool)
    (i : Nat) (t : Option Target) (d : List Nat) : s.canActivate fromHand i c t d = false := by
  simp [State.canActivate, State.condOk, h]

/-- **墓地发动的效果**也是效果的发动：「不能发动魔法·陷阱卡」不限制它们（`Act.spellFx`），「不能发动卡的效果」限制 -/
theorem State.graveOk_gagged {s : State} {c : Card} (h : s.gagged s.priority (.fx (!c.isMonster)) = true) (i : Nat)
    (g : GraveFx) (d : List Nat) : s.graveOk i c g d = false := by
  simp [State.graveOk, h]

/-- **诱发效果**（必发的也一样）不能发动：对任何对象发动都不合法 -/
theorem State.canTrigger_gagged {s : State} {p : Pend} (h : s.gagged p.who (.fx p.spellFx) = true) :
    s.canTrigger p = false := by
  simp [State.canTrigger, State.trigRef, h]

/-- **起动效果**不能发动 -/
theorem State.ignite_gagged {s : State} (h : s.gagged .mine .monster = true) (i : Nat) (ts : List Nat)
    (t : Option Target) : s.ignite i ts t = none := by
  unfold State.ignite
  split
  · split
    · simp [h]
    · rfl
  · rfl

/-- **诱发即时效果**不能发动 -/
theorem State.quickOk_gagged {s : State} {who : Side} (h : s.gagged who .monster = true) (m : Monster)
    (q : QuickAbility) : s.quickOk who m q = false := by
  simp [State.quickOk, h]

/-- **「这回合不能发动……」的效果结算之后**（真空鼬鼠、木鳞龙的鳞片、大寒气）：写着的那一方（`mine`：自己，
`opp`：对方）这回合不能发动 `g` 限制的 -/
theorem State.resolve_gag (s : State) (who side : Side) (mine opp : Bool) (g : Gag) (r : Option Ref)
    (x : Option Source) (a : Act) (hg : g.blocks a = true) (h : (if side = who then mine else opp) = true) :
    (s.resolve who (.gag mine opp g) r x).gagged side a = true := by
  have hm : g ∈ ((s.resolve who (.gag mine opp g) r x).player side).gags := by
    cases who <;> cases side <;> simp_all [State.resolve, State.modifyPlayer, State.player, Player.silence, Side.other]
  have : ((s.resolve who (.gag mine opp g) r x).player side).gags.any (·.blocks a) = true :=
    List.any_eq_true.2 ⟨g, hm, hg⟩
  simp [State.gagged, this]

/-- 这回合的限制只会增加：不能发动的，再有别的「不能发动……」之后也还是不能发动 -/
theorem Player.silence_blocks (p : Player) (gs : List Gag) (a : Act) :
    (p.silence gs).gags.any (·.blocks a) = (p.gags.any (·.blocks a) || gs.any (·.blocks a)) := by
  simp [Player.silence]

/-- **「对方不能对应这个效果的发动把……发动」**（超次元机器人 银河破坏王）：这一环是连锁上最后一环的时候，对方不能
发动 `Link.limit` 限制的 -/
theorem State.gagged_chain {s : State} {l : Link} {ls : List Link} {a : Act} (hc : s.chain = l :: ls)
    (h : l.limit.opp.blocks a = true) : s.gagged l.who.other a = true := by
  have : (l.who.other == l.who) = false := by cases l.who <;> rfl
  simp [State.gagged, State.chainGag, hc, this, h]

/-- **只管下一环**：最后一环没有写这样的话的话，前面的环写着什么都没有关系（ygopro 的 `Duel.SetChainLimit`） -/
theorem State.chainGag_free {s : State} {l : Link} {ls : List Link} (hc : s.chain = l :: ls) (h : l.limit = {})
    (who : Side) (a : Act) : s.chainGag who a = false := by
  have hn : ({} : Gag).blocks a = false := by cases a <;> simp [Gag.blocks]
  simp only [State.chainGag, hc, h, ite_self, hn]

/-- **持续效果**（`MonsterSpec.hold`）：对方场上没有这样的表侧表示的怪兽的话没有限制——怪兽离场、变成里侧表示、
效果被无效（`MonsterSpec.stripped`）之后马上又能发动了 -/
theorem State.monGag_none {s : State} {who : Side}
    (h : ∀ m ∈ (s.player who.other).monsters, m.faceUp = false ∨ m.spec.hold = none) (a : Act) :
    s.monGag who a = false := by
  simp only [State.monGag, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and]
  intro m hm hf ha
  rcases h m hm with h | h
  · simp [h] at hf
  · simp [h] at ha

/-- **「这张卡进行战斗的场合」「这张卡攻击的场合」**（宝石骑士·橙黄晶、永火兽）：战斗阶段结束之后（`State.endBattlePhase`）
不限制了 -/
theorem State.holds_endBattlePhase (s : State) (owner : Side) (m : Monster) (h : Hold)
    (hb : h.battles = true ∨ h.attacks = true) : s.endBattlePhase.holds owner m h = false := by
  rcases hb with hb | hb <;> simp [State.holds, State.fought, State.endBattlePhase, hb]

/-- **魔法族之里**：不会双方同时不能发动。只有对方不能（自己有魔法师族、对方没有），或者只有自己不能
（自己没有魔法师族），或者都能（双方都有） -/
theorem State.gagFor_only (s : State) (owner : Side) (f : MonsterFilter) :
    (s.gagFor owner owner (.only f) && s.gagFor owner owner.other (.only f)) = false := by
  have h : (owner.other == owner) = false := by cases owner <;> rfl
  simp only [State.gagFor, beq_self_eq_true, ↓reduceIte, h, Bool.false_eq_true]
  cases (s.player owner).monsters.any fun m => m.faceUp && f.matches owner owner m <;> simp

/-- **魔钟洞**：只限制怪兽比另一方多的一方——双方一样多的话谁都能发动，而且不会双方同时不能发动 -/
theorem State.gagFor_more (s : State) (owner who : Side) :
    s.gagFor owner who .more = true ↔ (s.player who.other).monsters.length < (s.player who).monsters.length := by
  simp [State.gagFor]

/-- **「这张卡的召唤不会被无效化」**（躲避龙）：没有召唤之际的窗口 -/
theorem State.negatable_sure (s : State) (kind : SumKind) : s.negatable kind true = false := rfl

/-- **「召唤成功的回合，对方不能发动……」**（雪暴公主、躲避龙）：召唤成功的时候就不能了（不是发动的效果，不能连锁） -/
theorem State.summonSuccess_gagged {s : State} {id : Nat} {m : Monster} {g : Gag} {a : Act}
    (hm : s.me.monster? id = some m) (hs : m.spec.sumGag = some g) (ha : g.blocks a = true) :
    (s.summonSuccess id).gagged .opp a = true := by
  have h : ((s.summonSuccess id).player .opp).gags.any (·.blocks a) = true := by
    simp [State.summonSuccess, State.openWindow, State.modifyPlayer, State.player, Player.silence, hm, hs, ha]
  simp [State.gagged, h]

/-- **惩罚游戏！**（`Card.ifOppHand`）：对方的手卡不是正好 `n` 张的话不能发动 -/
theorem State.condOk_oppHand {s : State} {who : Side} {c : Card} {n : Nat} (hc : c.ifOppHand = some n)
    (h : (s.player who.other).hand.length ≠ n) : s.condOk who c = false := by
  have : (n == (s.player who.other).hand.length) = false := by simpa using fun e => h e.symm
  simp [State.condOk, hc, this]

/-! ## 不受伤害、盖放的卡不能发动（冥王结界波、羽翼棉花、死亡袋熊、灵魂障壁、心镇壶、夜摄） -/

/-- 没有「受到的伤害变成 0」的效果的话，效果给与的伤害照原来的 -/
theorem State.takes_full {s : State} {side : Side} {own : Bool} (h : s.unhurt side own = false) (n : Nat) :
    s.takes side n own = n := by
  simp [State.takes, h]

/-- **「受到的效果伤害变成 0」**（死亡袋熊、羽翼棉花）：效果给与的伤害是 0 -/
theorem State.takes_spared {s : State} {side : Side} {own : Bool} (h : s.unhurt side own = true) (n : Nat) :
    s.takes side n own = 0 := by
  simp [State.takes, h]

/-- **死亡袋熊**：表侧表示在自己场上的话（不在召唤之际），自己受到的效果伤害都是 0，自己的卡给与的也一样 -/
theorem State.takes_deathWombat {s : State} {side : Side} {m : Monster} (hm : m ∈ (s.player side).monsters)
    (hf : m.faceUp = true) (hs : m.spec.noEffectDamage = true) (hi : m.id ∉ s.summoningIds) (n : Nat) (own : Bool) :
    s.takes side n own = 0 := by
  refine State.takes_spared ?_ n
  simp only [State.unhurt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact .inr ⟨m, hm, ⟨hf, hs⟩, by simpa using hi⟩

/-- 只管「对方的卡给与的伤害」的效果（神圣生命防护罩、钢铁巨兵）不管自己的卡给与的伤害 -/
theorem NoHurt.covers_own {h : NoHurt} (hf : h.foe = true) (battle : Bool) : h.covers battle true = false := by
  simp [NoHurt.covers, hf]

/-- 只管效果伤害的效果（羽翼棉花、绒儿的魔法阵）不管战斗伤害 -/
theorem NoHurt.covers_battle {h : NoHurt} (hf : h.battle = false) (own : Bool) : h.covers true own = false := by
  simp [NoHurt.covers, hf]

/-- **「这张卡的发动后，直到回合结束时对方受到的全部伤害变成 0」**（冥王结界波、削命的宝札、土俵间际）：这张卡处理完之后，
对方这回合不受战斗伤害，效果给与对方的伤害也都是 0，自己的基本分、对方的基本分都不变 -/
theorem State.spareFoe_safe {s : State} {who : Side} {c : Card} (h : c.mercy = true) :
    ((s.spareFoe who (some c)).player who.other).battleSafe = true ∧
      (∀ n own, (s.spareFoe who (some c)).takes who.other n own = 0) ∧
      ∀ w, ((s.spareFoe who (some c)).player w).lp = (s.player w).lp := by
  have hx : s.spareFoe who (some c) = s.modifyPlayer who.other fun p => { p with noHurts := p.noHurts ++ [{}] } := by
    simp [State.spareFoe, h]
  have hm : ({} : NoHurt) ∈ ((s.spareFoe who (some c)).player who.other).noHurts := by
    rw [hx, State.player_modifyPlayer]
    simp only [↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  refine ⟨?_, fun n own => State.takes_spared ?_ n, fun w => ?_⟩
  · simp only [Player.battleSafe, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨_, hm, rfl⟩
  · simp only [State.unhurt, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨_, hm, by cases own <;> rfl⟩
  · rw [hx]
    rw [State.player_modifyPlayer]
    split <;> rfl

/-- 没有这样写着的卡什么也不改变 -/
theorem State.spareFoe_other {s : State} {who : Side} {c : Card} (h : c.mercy = false) :
    s.spareFoe who (some c) = s := by
  simp [State.spareFoe, h]

/-- **「自己受到的伤害变成 0」和「不受战斗伤害」不一样**：战斗伤害给与的时候才变成 0，所以「自己受到战斗伤害的伤害计算时」的
卡（栗子球）照样能发动 -/
theorem State.takesBattleDamage_noHurts (s : State) (who : Side) (hs : List NoHurt) :
    (s.modifyPlayer who fun p => { p with noHurts := hs }).takesBattleDamage who = s.takesBattleDamage who := by
  cases who <;> rfl

/-- **「这回合自己受到的伤害变成 0」**（`Relief.hurt`）：结算之后自己的 `Player.noHurts` 里有它，双方的基本分不变 -/
theorem State.resolve_relief_hurt (s : State) (who : Side) (z : Relief) (h : NoHurt) (hz : z.hurt = some h)
    (hd : z.dfn = 0) :
    ((s.resolve who (.relief z) none).player who).noHurts = (s.player who).noHurts ++ [h] ∧
      ∀ w, ((s.resolve who (.relief z) none).player w).lp = (s.player w).lp := by
  have hx : s.resolve who (.relief z) none = s.modifyPlayer who (·.relieve z none) := by
    simp only [State.resolve, hd, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hx]
  refine ⟨?_, fun w => ?_⟩
  · rw [State.player_modifyPlayer]
    simp [Player.relieve, hz]
  · rw [State.player_modifyPlayer]
    split <;> rfl

/-- **钢铁巨兵**：效果处理时这张卡已经不在场上（或者里侧表示）的话，什么也不发生 -/
theorem State.resolve_relief_gone (s : State) (who : Side) (z : Relief) (id : Nat) (hd : z.dfn ≠ 0)
    (hg : (s.findMon id).any (·.2.faceUp) = false) : s.resolve who (.relief z) (some (.monster id)) = s := by
  have : (z.dfn != 0) = true := by simpa using hd
  simp only [State.resolve, this, hg, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- **护罩共鸣者、死灵防御者、耳边风风鸟**：这回合这样保护着的怪兽进行的战斗，它的控制者受到的战斗伤害是 0 -/
theorem Monster.takes_calm {d : Monster} (h : d.wards.any (·.calm) = true) (m : Monster) (n : Nat) :
    d.takes m n = 0 := by
  simp [Monster.takes, Monster.battleDamage, h]

/-- **灵魂障壁**：伤害计算的时候对方场上有怪兽（被攻击的怪兽也算），对方的灵魂障壁表侧表示在场上的话，
攻击表示之间的战斗不给对方造成战斗伤害 -/
theorem State.fight_attack_calmed (s : State) (b : Attack) (a d : Monster) (hpos : d.pos = .attack)
    (hc : s.calmed .opp = true) : (s.fight b a d).opp.lp = s.opp.lp := by
  unfold State.fight
  simp only [hpos]
  split
  · rw [State.soaks_calmed _ _ _ hc, State.hurtBy_opp_lp', State.hurt_opp_lp, State.destroying_opp,
      (State.battleDestroy_opp ..).1]
    simp
  · split
    · rw [State.hurtBy_opp_lp', State.hurt_mine_opp, State.destroying_opp, (State.battleDestroy_opp ..).1]
    · split
      · rfl
      · rw [State.destroying_opp, State.destroying_opp, (State.battleDestroy_opp ..).1, (State.battleDestroy_opp ..).1]

/-- 灵魂障壁要自己场上有怪兽：没有怪兽的话直接攻击照样受到战斗伤害 -/
theorem State.calmed_noMonsters {s : State} {side : Side} (h : (s.player side).monsters = []) :
    s.calmed side = false := by
  simp [State.calmed, h]

/-- **盖放的卡不能发动**（`State.jammed`）：不管它的发动条件、对象怎么样 -/
theorem State.canActivate_jammed {s : State} {i : Nat} (h : s.jammed s.priority i = true) (c : Card)
    (t : Option Target) (d : List Nat) : s.canActivate false i c t d = false := by
  simp only [State.canActivate, h, Bool.not_true, Bool.or_self, Bool.and_false]

/-- **夜摄、炎舞-「玉衡」**（`ChainLimit.aimed`）：盖放的卡是连锁上最后一环的对象的话，不能对应它的发动来发动 -/
theorem State.jammed_aimed {s : State} {who : Side} {i : Nat} {c : SetCard} {l : Link} {ls : List Link}
    (hi : (s.player who).spellTraps[i]? = some c) (hs : s.chain = l :: ls) (hl : l.limit.aimed = true)
    (hr : Ref.hasCard l.ref c.id = true) : s.jammed who i = true := by
  simp [State.jammed, hi, hs, hl, hr]

/-- **拘束足、心镇壶的复制品**（`Effect.jam`）：结算之后，作为对象的还盖放着的卡这回合不能发动 -/
theorem State.resolve_jam_jammed {s : State} {who side : Side} {i : Nat} {c : SetCard} {fs : List FieldFilter}
    {ids : List Nat} (hi : (s.player side).spellTraps[i]? = some c) (hf : c.faceUp = false) (hc : c.id ∈ ids) :
    (s.resolve who (.jam fs) (some (.cards ids))).jammed side i = true := by
  have hx : ((s.resolve who (.jam fs) (some (.cards ids))).player side).spellTraps =
      ((s.player side).jamSets ids).spellTraps := by
    cases side <;> rfl
  have hj : ((s.resolve who (.jam fs) (some (.cards ids))).player side).spellTraps[i]? =
      some { c with jammed := true } := by
    rw [hx, Player.jamSets, List.getElem?_map, hi]
    simp [hf, hc]
  simp only [State.jammed, hj, Bool.true_or]

/-- 已经翻开（发动）了的卡不受影响 -/
theorem Player.jamSets_faceUp (p : Player) (ids : List Nat) (h : ∀ c ∈ p.spellTraps, c.faceUp = true) :
    p.jamSets ids = p := by
  have : (p.spellTraps.map fun c => if ids.contains c.id && !c.faceUp then { c with jammed := true } else c) =
      p.spellTraps := by
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
    simp [h c hc]
  unfold Player.jamSets
  rw [this]

/-- **电力军曹**（`Monster.jams`）：表侧表示在场上、效果没有无效的时候，它记着的盖放的卡不能发动 -/
theorem State.jamHeld_monster {s : State} {w : Side} {m : Monster} {id : Nat} (hm : m ∈ (s.player w).monsters)
    (hf : m.faceUp = true) (hb : m.muted = false) (hj : id ∈ m.jams) : s.jamHeld id = true := by
  have h : ((s.player w).monsters.any fun m => m.faceUp && !m.muted && m.jams.contains id) = true :=
    List.any_eq_true.2 ⟨m, hm, by simp [hf, hb, hj]⟩
  simp only [State.jamHeld, List.any_eq_true, Bool.or_eq_true]
  exact ⟨w, by cases w <;> simp, .inl (List.any_eq_true.1 h)⟩

/-- 没有卡让它不能发动、不是最后一环的对象的话，盖放的卡照样能发动 -/
theorem State.jammed_free {s : State} {who : Side} {i : Nat} {c : SetCard}
    (hi : (s.player who).spellTraps[i]? = some c) (hc : c.jammed = false) (hh : s.jamHeld c.id = false)
    (hl : ∀ l ∈ s.chain, l.limit.aimed = false) : s.jammed who i = false := by
  simp only [State.jammed, hi, hc, hh, Bool.or_self, Bool.false_or]
  split
  · rename_i l ls h
    simp [hl l (by rw [h]; exact List.mem_cons_self)]
  · rfl

/-- **土俵间际**：对象还表侧表示在场上的话，对方受到它的原本攻击力一半的伤害 -/
theorem State.resolve_halfHurt {s : State} {who side : Side} {f : MonsterFilter} {id : Nat} {m : Monster}
    (hm : s.findMon id = some (side, m)) (hf : m.faceUp = true) :
    s.resolve who (.halfHurt f) (some (.monster id)) =
      s.modifyPlayer who.other (·.damage (s.takes who.other (s.origAtkOf side m / 2))) := by
  simp only [State.resolve, hm, hf, ↓reduceIte]

/-- **阻碍番茄**（`GraveFx.oppTurn`）：墓地的这个效果自己的回合不能发动 -/
theorem State.graveOk_oppTurn {s : State} {g : GraveFx} (hg : g.oppTurn = true) (hw : s.priority = .mine) (i : Nat)
    (c : Card) (d : List Nat) : s.graveOk i c g d = false := by
  simp [State.graveOk, hg, hw]

/-- **急袭猛禽-战备**（`GraveFx.ifGrave`）：自己墓地没有那样的怪兽的话不能发动 -/
theorem State.graveOk_ifGrave {s : State} {g : GraveFx} {f : CardFilter} (hg : g.ifGrave = some f)
    (hn : ∀ x ∈ (s.player s.priority).grave, f.matches x.lying = false) (i : Nat) (c : Card) (d : List Nat) :
    s.graveOk i c g d = false := by
  have : ((s.player s.priority).grave.any (f.matches ·.lying)) = false := by simpa using hn
  simp [State.graveOk, hg, this]

/-! ## 怪兽的效果让局面变大：用掉的次数，离场了的和不受影响的怪兽 -/

/-- 「安全」的效果（破坏、抽卡、从卡组检索……）发动时不用掉 `Player.effectsLeft` -/
theorem Effect.units_of_safe {e : Effect} (h : e.safe = true) : e.units = 0 := by
  simp [Effect.units, Effect.growth_of_safe h]

/-- 几张卡一起回到手卡的效果（企鹅士兵 2 张、喷霞虫 3 张）：最多几张就用掉几次 -/
theorem Effect.units_bounceCards (fs : List FieldFilter) (up : Bool) :
    (Effect.bounceCards fs up).units = fs.length := by
  simp only [Effect.units, Effect.growth]
  omega

/-- 以墓地的卡为对象加入手卡、从墓地特殊召唤的怪兽效果，每次用掉 1 次 -/
theorem Effect.units_recover (f : CardFilter) (p : Pile) : (Effect.recover f p).units = 1 := by
  simp only [Effect.units, Effect.growth]
  split <;> rfl

private theorem Card.uses_le_sum {c : Card} {l : List Card} (h : c ∈ l) : c.uses ≤ (l.map Card.uses).sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- 开局时双方能用的次数是双方所有的卡加起来的，两边一样多（自己的卡可能到对方那里去） -/
theorem State.setup_effectsLeft (me opp : Player) (b : Bool) (who : Side) :
    ((State.setup me opp b).player who).effectsLeft = me.uses + opp.uses := by
  cases who <;> rfl

/-- **开局给的次数**：不管在手卡、卡组、墓地、除外状态还是额外卡组，每只有这样的效果的怪兽都让双方各多 16 次
（每次发动用掉 `MonsterSpec.units` 那么多），所以「次数用完了不能发动」在实际对局里不会发生 -/
theorem State.setup_enough {me opp : Player} {b : Bool} {who : Side} {c : Card} {spec : MonsterSpec}
    (hk : c.kind = .monster spec)
    (h : c ∈ me.hand ∨ c ∈ me.deck ∨ c ∈ me.grave ∨ c ∈ me.banished ∨ c ∈ me.extra) :
    16 * spec.units ≤ ((State.setup me opp b).player who).effectsLeft := by
  rw [State.setup_effectsLeft]
  have hc : 16 * spec.units ≤ c.uses := by simp only [Card.uses, hk]; omega
  have hp : c.uses ≤ me.uses := by
    simp only [Player.uses]
    rcases h with h | h | h | h | h <;> have := Card.uses_le_sum h <;> omega
  omega

/-- **离场了的怪兽不管**：作为对象的怪兽在连锁中离场了的话，一起回到手卡时跳过它，别的照样处理 -/
theorem State.bounceOf_gone (s t : State) (src : Option Source) (x : FieldFilter × Nat)
    (h1 : ∀ m ∈ t.me.monsters, m.id ≠ x.2) (h2 : ∀ m ∈ t.opp.monsters, m.id ≠ x.2) : s.bounceOf src t x = t := by
  have e1 : t.me.monsters.find? (fun m => m.id == x.2 && x.1.monsters &&
      (if m.faceUp then x.1.faceUp else x.1.faceDown) && !s.immune src .mine m) = none := by
    rw [List.find?_eq_none]
    intro m hm
    simp [h1 m hm]
  have e2 : t.opp.monsters.find? (fun m => m.id == x.2 && x.1.monsters &&
      (if m.faceUp then x.1.faceUp else x.1.faceDown) && !s.immune src .opp m) = none := by
    rw [List.find?_eq_none]
    intro m hm
    simp [h2 m hm]
  simp only [State.bounceOf, e1, e2]

/-- **不受影响的怪兽留在场上**：不受这个效果影响的怪兽（耳边风风鸟）可以作为对象，但是不会回到手卡 -/
theorem State.bounceOf_immune (s t : State) (src : Option Source) (x : FieldFilter × Nat)
    (h : ∀ side, ∀ m ∈ (t.player side).monsters, m.id = x.2 → s.immune src side m = true) :
    s.bounceOf src t x = t := by
  have e1 : t.me.monsters.find? (fun m => m.id == x.2 && x.1.monsters &&
      (if m.faceUp then x.1.faceUp else x.1.faceDown) && !s.immune src .mine m) = none := by
    rw [List.find?_eq_none]
    intro m hm hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    rw [h .mine m hm hc.1.1.1] at hc
    exact absurd hc.2 (by simp)
  have e2 : t.opp.monsters.find? (fun m => m.id == x.2 && x.1.monsters &&
      (if m.faceUp then x.1.faceUp else x.1.faceDown) && !s.immune src .opp m) = none := by
    rw [List.find?_eq_none]
    intro m hm hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    rw [h .opp m hm hc.1.1.1] at hc
    exact absurd hc.2 (by simp)
  simp only [State.bounceOf, e1, e2]

/-- 「仪式怪兽」的条件（占术姬 水晶球水精）只看是不是仪式怪兽，有没有别的效果都可以 -/
theorem SpecCond.ok_ritual (spec : MonsterSpec) : SpecCond.ritual.ok spec = spec.ritual := rfl

/-- 可以从墓地检索魔法陷阱卡的效果算 86（回到手卡的魔法陷阱卡在手卡里比怪兽卡多算 4），只检索怪兽的 82 -/
theorem Effect.growth_search_gy (f : CardFilter) (lock : Bool) :
    (Effect.search f lock true).growth = if f.sort == .monster then 82 else 86 := rfl

/-! ## 二重怪兽：再度召唤之前没有效果（`MonsterSpec.gemini`、`Monster.doze`、`Action.again`） -/

/-- **没有再度召唤的二重怪兽**（刚通常召唤、特殊召唤、翻开的二重怪兽，`Monster.doze`）当作没有效果的通常怪兽：
没有起动效果、诱发效果、诱发即时效果，但是效果没有被无效（`Monster.muted`） -/
theorem Monster.doze_gemini {m : Monster} (hg : m.spec.gemini = true) (hb : m.base = none) :
    m.doze.asleep = true ∧ m.doze.spec.normal = true ∧ m.doze.spec.ignition = none ∧ m.doze.spec.trigger = none ∧
      m.doze.spec.quick = none ∧ m.doze.muted = false ∧ m.doze.orig = m.spec := by
  have ho : m.doze.orig = m.spec := by rw [Monster.doze_orig]; simp [Monster.orig, hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ho⟩ <;>
    simp [Monster.doze, Monster.muted, MonsterSpec.dormant, MonsterSpec.strip, hg, hb]

/-- **再度召唤之后得到写着的效果**：变成卡上写的样子，不再是没有再度召唤的状态；表示形式不变，当作这回合召唤的怪兽 -/
theorem Monster.again_facts {m : Monster} (h : m.asleep = true) :
    m.again.spec = m.orig ∧ m.again.asleep = false ∧ m.again.muted = false ∧ m.again.pos = m.pos ∧
      m.again.summoned = true ∧ m.again.attacks = m.attacks := by
  simp [Monster.again, Monster.wake, Monster.muted, h]

/-- 没有再度召唤的二重怪兽表侧表示时是**通常怪兽**，里侧表示时不是（ygopro 的 `Auxiliary.EnableDualAttribute` 只看表侧表示） -/
theorem Monster.isType_normal_asleep {m : Monster} (h : m.asleep = true) (hn : m.spec.normal = true) :
    m.isType .normal = m.faceUp := by
  simp [Monster.isType, MonsterSpec.isType, h, hn]

/-- **墓地里的二重怪兽当作通常怪兽**：按条件选墓地的卡时它满足「通常怪兽」的条件（`SpecCond.plain`），也还是二重怪兽 -/
theorem Card.lying_gemini {c : Card} {spec : MonsterSpec} (hc : c.kind = .monster spec) (hg : spec.gemini = true) :
    c.lying.kind = .monster { spec with normal := true } ∧ c.lying.name = c.name := by
  simp [Card.lying, hc, hg]

/-- 不是二重怪兽的卡在墓地里就是卡上写的样子 -/
theorem Card.lying_eq {c : Card} (h : ∀ spec, c.kind = .monster spec → spec.gemini = false) : c.lying = c := by
  unfold Card.lying
  split
  · rename_i spec hc
    simp [h spec hc]
  · rfl

/-- **二重怪兽从手卡通常召唤出来时没有效果**：自己场上最后多了这只怪兽，是没有再度召唤的样子（当作通常怪兽） -/
theorem State.normalSummon_gemini {s x : State} {i : Nat} {ts : List Nat} {pos : Position} {c : Card}
    {spec : MonsterSpec} (h : s.normalSummon i ts pos = some x) (hc : s.me.hand[i]? = some c)
    (hk : c.kind = .monster spec) (hg : spec.gemini = true) :
    ∃ ms m, x.me.monsters = ms ++ [m] ∧ m.pos = pos ∧ m.name = c.name ∧ m.asleep = true ∧ m.spec = spec.dormant ∧
      m.orig = spec := by
  unfold State.normalSummon at h
  rw [hc] at h
  simp only [hk] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      split <;> (try split) <;>
        exact ⟨_, _, rfl, rfl, rfl, by simp [Monster.doze, hg], by simp [Monster.doze, hg],
          by rw [Monster.doze_orig]; rfl⟩
    · contradiction
  · contradiction

/-- **1 回合只有 1 次的通常召唤**：这回合通常召唤（盖放）过的话不能再度召唤 -/
theorem State.again_used {s : State} (h : s.me.normalSummoned = true) (i : Nat) : s.again i = none := by
  unfold State.again
  split <;> simp [h]

/-- 不是没有再度召唤的二重怪兽（别的怪兽、已经再度召唤过的、效果被无效的）不能再度召唤 -/
theorem State.again_awake {s : State} {i : Nat} {m : Monster} (hm : s.me.monsters[i]? = some m)
    (h : m.asleep = false) : s.again i = none := by
  simp [State.again, hm, h]

/-- 里侧表示的二重怪兽不能再度召唤 -/
theorem State.again_faceDown {s : State} {i : Nat} {m : Monster} (hm : s.me.monsters[i]? = some m)
    (h : m.faceUp = false) : s.again i = none := by
  simp [State.again, hm, h]

/-- 效果被无效的二重怪兽不能再度召唤：没有再度召唤的变成没有效果的效果怪兽（不是通常怪兽）；
再度召唤过的失去全部效果，发动的效果也不能发动（ygopro 的 `aux.IsDualState`） -/
theorem Monster.negate_gemini (m : Monster) :
    m.negate.asleep = false ∧ (m.asleep = true → m.negate.spec.normal = false) ∧
      (m.spec.gemini = true → m.negate.spec.ignition = none ∧ m.negate.spec.trigger = none ∧
        m.negate.spec.quick = none) := by
  refine ⟨rfl, fun h => by simp [Monster.negate, h], fun h => ?_⟩
  simp [Monster.negate, MonsterSpec.strip, h]

/-- **没有再度召唤的二重怪兽不能发动起动效果** -/
theorem State.ignite_dozing {s : State} {i : Nat} {m : Monster} (hm : s.me.monsters[i]? = some m.doze)
    (hg : m.spec.gemini = true) (hb : m.base = none) (ts : List Nat) (t : Option Target) : s.ignite i ts t = none := by
  simp [State.ignite, hm, (Monster.doze_gemini hg hb).2.2.1]

/-- **再度召唤的结果**（对方不能无效的时候）：第 `i` 只怪兽变成再度召唤的状态，别的怪兽不变，用掉这回合的通常召唤，
手卡和墓地不变（不用解放），打开召唤成功的窗口或者先处理「召唤成功时」的效果 -/
theorem State.again_me {s x : State} {i : Nat} (h : s.again i = some x) :
    x.me.monsters = updateAt Monster.again s.me.monsters i ∧ x.me.normalSummoned = true ∧ x.me.hand = s.me.hand ∧
      x.me.grave = s.me.grave := by
  obtain ⟨m, -, -, -, -, -, -, -, hx⟩ := State.again_spec h
  dsimp only at hx
  split at hx <;> subst hx <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **再度召唤当作通常召唤**：对方盖放着能无效通常召唤的卡（神之宣告）的话先打开召唤之际的窗口，对方先得到优先权 -/
theorem State.again_window {s x : State} {i : Nat} {m : Monster} (hm : s.me.monsters[i]? = some m)
    (hs : m.orig.sureSummon = false) (hn : s.negatable .again = true) (h : s.again i = some x) :
    x.window = some (.summoning [m.id] .again s.pending (m.again.fires .mine (.normalSummon []))) ∧
      x.priority = .opp := by
  obtain ⟨m', hm', -, -, -, -, ha, -, hx⟩ := State.again_spec h
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  have h1 : m.again.spec.sureSummon = false := by rw [(Monster.again_facts ha).1]; exact hs
  have h2 : ∀ f, (s.modifyPlayer .mine f).negatable .again false = true := fun _ => hn
  dsimp only at hx
  rw [h1, h2] at hx
  subst hx
  exact ⟨rfl, rfl⟩

/-- 再度召唤过的怪兽这回合不能手动改变表示形式（当作这回合召唤的怪兽） -/
theorem State.again_no_change {s x : State} {i : Nat} (h : s.again i = some x) : x.changePosition i = none := by
  obtain ⟨m, hm, -⟩ := State.again_spec h
  have hx := (State.again_me h).1
  have hi : x.me.monsters[i]? = some m.again := by rw [hx, getElem?_updateAt_self, hm]; rfl
  simp [State.changePosition, hi, Monster.again]

/-- **变成里侧表示的话变回没有再度召唤的样子**（月之书；ygopro 的 `EFFECT_DUAL_STATUS` 这时消失）：
再度召唤过的二重怪兽变成里侧守备表示之后要再召唤一次才有效果 -/
theorem Monster.turnSet_gemini {m : Monster} (hf : m.faceUp = true) (hc : m.spec.canTurnSet = true)
    (hg : m.spec.gemini = true) (hb : m.base = none) :
    m.turnSet.pos = .faceDown ∧ m.turnSet.asleep = true ∧ m.turnSet.spec = m.spec.dormant := by
  simp [Monster.turnSet, hf, hc, Monster.doze, hg, hb]

/-- **力量解放**（`Effect.rouse`）：自己场上要有表侧表示的、没有再度召唤的二重怪兽才能发动；不取对象，发动时记下它们 -/
theorem State.refFor_rouse {s : State} {who : Side} {t : Option Target} {r : Option Ref}
    (h : s.refFor who .rouse t = some r) :
    t = none ∧ r = some (.cards (((s.player who).monsters.filter fun m => m.asleep && m.faceUp).map (·.id))) ∧
      ∃ m ∈ (s.player who).monsters, m.asleep = true ∧ m.faceUp = true := by
  cases t with
  | some t => simp [State.refFor] at h
  | none =>
    simp only [State.refFor] at h
    split at h
    · contradiction
    · rename_i hne
      refine ⟨rfl, (Option.some.inj h).symm, ?_⟩
      cases hf : (s.player who).monsters.filter fun m => m.asleep && m.faceUp with
      | nil => exact absurd (by rw [hf]; rfl) hne
      | cons m ms =>
        have := List.mem_filter.1 (hf ▸ List.mem_cons_self : m ∈ (s.player who).monsters.filter _)
        exact ⟨m, this.1, by simpa using this.2⟩

theorem State.payCost_nil_banished (s : State) (i : Nat) (use : Monster → Monster) {why : Gone} :
    (s.payCost .mine i use [] why).me.banished = s.me.banished := by
  simp [State.payCost, State.toGrave, State.addPending, State.detach, State.dropSpellTraps, State.modifyPlayer,
    State.releaseWith, pickIdxs_nil, Side.other, Player.put, Player.bury, SetCard.attachedTo_nil]

theorem State.detachMats_nil_banished (s : State) (i : Nat) :
    (s.detachMats .mine i []).me.banished = s.me.banished := by
  unfold State.detachMats
  split <;> simp [State.modifyPlayer, Side.other, pickIdxs_nil]

/-- 代价是从墓地除外怪兽的起动效果，支付代价之后：选的卡从墓地除外，手卡不变 -/
theorem State.payIgn_banish {s : State} {i : Nat} {g : IgnAbility} {ts : List Nat} {n : Nat} {f : CardFilter}
    (hc : g.cost = .banish n f) :
    (s.payIgn i g ts).me.hand = s.me.hand ∧ (s.payIgn i g ts).me.grave = dropIdxs ts s.me.grave ∧
      (s.payIgn i g ts).me.banished = s.me.banished ++ pickIdxs ts s.me.grave := by
  unfold State.payIgn
  rw [hc]
  simp only [IgnCost.detachIdxs, IgnCost.tributeIdxs, IgnCost.handCost, IgnCost.why]
  have h1 := State.payCost_nil_hand (((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.banishGY n f 0).pay ts)).detachMats .mine i []) i g.use (why := .released)
  have h2 := State.detachMats_nil_hand ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.banishGY n f 0).pay ts)) i
  have h3 := State.payCost_nil_banished (((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.banishGY n f 0).pay ts)).detachMats .mine i []) i g.use (why := .released)
  have h4 := State.detachMats_nil_banished ((s.modifyPlayer .mine (·.spend g.units)).modifyPlayer .mine
    ((Cost.banishGY n f 0).pay ts)) i
  simp only [State.modifyPlayer, Player.swearOath] at h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1, h2.1]; rfl
  · rw [h1.2, h2.2]; rfl
  · rw [h3, h4]; rfl

/-- **从自己墓地除外怪兽作为代价的起动效果的发动**（未来侍「从自己墓地把 1 只怪兽除外」、宝石骑士·堇青）：
正好除外墓地里 `n` 张满足条件的卡（墓地里的二重怪兽当作通常怪兽，`Card.lying`），墓地不够就不能发动 -/
theorem State.step_ignite_banish {s s' : State} {i : Nat} {ts : List Nat} {t : Option Target} {m : Monster}
    {g : IgnAbility} {n : Nat} {f : CardFilter} (hm : s.me.monsters[i]? = some m)
    (hg : m.spec.ignition = some g) (hc : g.cost = .banish n f) (h : s.stepCore (.ignite i ts t) = some s') :
    ts.length = n ∧ n ≤ s.me.grave.length ∧ (∀ c ∈ pickIdxs ts s.me.grave, f.matches c.lying = true) ∧
      s'.me.hand = s.me.hand ∧ s'.me.grave = dropIdxs ts s.me.grave ∧
      s'.me.banished = s.me.banished ++ pickIdxs ts s.me.grave := by
  obtain ⟨-, -, -, hc'⟩ := State.stepCore_turn h rfl
  simp only [State.turnAction] at hc'
  obtain ⟨m1, g1, hm1, hg1, -, -, -, -, -, -, hok, -, hx, -⟩ := State.ignite_cond hc'
  rw [hm, Option.some.injEq] at hm1
  subst hm1
  rw [hg, Option.some.injEq] at hg1
  subst hg1
  rw [hc] at hok
  simp only [State.ignTributesOk, Cost.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hinc, hlen⟩, hall⟩, hf⟩, -⟩ := hok
  have hle := (mem_combos_range hinc (List.all_eq_true.2 hall)).2
  obtain ⟨hhand, hgrave, hban⟩ := State.payIgn_banish (s := s) (i := i) (ts := ts) hc
  exact ⟨hlen, hlen ▸ hle, hf, by rw [hx, hhand], by rw [hx, hgrave], by rw [hx, hban]⟩

/-! ## 召唤规则的一般条件和之后的限制、破坏这张卡以外的卡（暗黑武装龙、裁决之龙、五灵神……） -/

/-- **某些地方的卡有几张**（`ProcCond.count`）：`p` 说的地方满足条件的卡至少 `least` 张，有上限的话不超过它 -/
theorem State.procCond_count (s : State) (p : StatPer) (least : Nat) (most : Option Nat) :
    s.procCond (.count p least most) = true ↔
      least ≤ s.perCount .mine .nobody p ∧ ∀ n, most = some n → s.perCount .mine .nobody p ≤ n := by
  cases most <;> simp [State.procCond]

/-- **暗黑武装龙、五灵神**：「自己墓地的……怪兽正好 `n` 只的场合」。墓地里的二重怪兽当作通常怪兽（`Card.buried`） -/
theorem State.procCond_exactly (s : State) (f : CardFilter) (n : Nat) :
    s.procCond (.count { f := f, myGrave := true } n (some n)) = true ↔
      (s.me.grave.map Card.buried).countP f.matches = n := by
  rw [State.procCond_count]
  have : s.perCount .mine .nobody { f := f, myGrave := true } = (s.me.grave.map Card.buried).countP f.matches := by
    simp [State.perCount, State.player]
  rw [this]
  exact ⟨fun h => Nat.le_antisymm (h.2 n rfl) h.1, fun h => ⟨h ▸ Nat.le_refl _, fun k hk => by
    rw [h, Option.some.inj hk]; exact Nat.le_refl _⟩⟩

/-- **正好 `n` 只，多一只也不行**：条件成立的时候再有一只这样的怪兽送去墓地，条件就不成立了 -/
theorem State.procCond_exactly_over {s x : State} {f : CardFilter} {n : Nat} {c : Card}
    (h : s.procCond (.count { f := f, myGrave := true } n (some n)) = true) (hc : f.matches c.buried = true)
    (hx : x.me.grave = s.me.grave ++ [c]) :
    x.procCond (.count { f := f, myGrave := true } n (some n)) = false := by
  rw [State.procCond_exactly] at h
  rw [Bool.eq_false_iff, Ne, State.procCond_exactly, hx]
  simp only [List.map_append, List.countP_append, h, List.map_cons, List.map_nil, List.countP_cons_of_pos hc,
    List.countP_nil]
  omega

/-- 「……而且……」（`ProcCond.both`）、「……或者……」（`ProcCond.either`） -/
theorem State.procCond_both (s : State) (a b : ProcCond) :
    s.procCond (.both a b) = true ↔ s.procCond a = true ∧ s.procCond b = true := by
  simp [State.procCond]

theorem State.procCond_either (s : State) (a b : ProcCond) :
    s.procCond (.either a b) = true ↔ s.procCond a = true ∨ s.procCond b = true := by
  simp [State.procCond]

/-- **刚鬼 闪光斧踢蝎**：自己场上的怪兽全部是表侧表示的那种怪兽；没有怪兽的话也成立，有里侧表示的就不成立 -/
theorem State.procCond_onlyMine (s : State) (f : CardFilter) :
    s.procCond (.onlyMine f) = true ↔ ∀ m ∈ s.me.monsters, m.faceUp = true ∧ f.matches m.seen = true := by
  simp [State.procCond, List.all_eq_true]

/-- **条件不成立的话不能用召唤规则特殊召唤** -/
theorem State.procSummon_cond_false {s : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    {p : Proc} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hp : spec.proc = some p)
    (h : s.procCond p.cond = false) : s.procSummon i d cs = none := by
  simp [State.procSummon, hc, hk, hp, h]

/-- **卫星闪灵**：「2 星或者 2 阶的怪兽」（`SpecCond.levelRank`） -/
theorem SpecCond.ok_levelRank (n : Nat) (spec : MonsterSpec) :
    SpecCond.ok (.levelRank n) spec = true ↔ spec.level = n ∨ spec.rank = n := by
  simp [SpecCond.ok]

theorem State.payProc_oaths (s : State) (c : ProcCost) (cs : List Nat) :
    (s.payProc c cs).me.oaths = s.me.oaths := by
  cases c with
  | tribute f =>
    have h : ∀ t : State, t.missTiming.me.oaths = (t.player .mine).oaths := fun _ => rfl
    exact (h _).trans (State.payCost_oaths s .mine 0 id cs .mine)
  | send f =>
    have h : ∀ t : State, t.missTiming.me.oaths = (t.player .mine).oaths := fun _ => rfl
    exact (h _).trans (State.removeSpellTraps_oaths s .opp .mine _ _ _)
  | _ => rfl

theorem State.endSummon_oaths (b : Bool) (s0 t : State) (ids : List Nat) (kind : SumKind) (fires ps : List Pend)
    (ev : Event) : (if b then s0.beginSummon t ids kind fires else (t.addPending ps).openWindow ev).me.oaths =
      t.me.oaths := by
  cases b <;> rfl

/-- **召唤规则的特殊召唤之后的限制**（`Proc.oath`；超重武者 大草鞋-G、燃烧拳击手 练习拳手、剑式阴极雷火沸动机）：
这样特殊召唤之后誓约记了下来，这回合照着它限制（`Player.maySpecial_none`、`Oath.forbids`）；没有写的话不变。
召唤的条件（`State.procSummon_cond`）不看它，所以之前特殊召唤过别的怪兽也可以 -/
theorem State.procSummon_oath {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {c : Card} {spec : MonsterSpec}
    {p : Proc} (hc : s.me.hand[i]? = some c) (hk : c.kind = .monster spec) (hp : spec.proc = some p)
    (h : s.procSummon i d cs = some x) :
    x.me.oaths = if p.oath.any then s.me.oaths ++ [p.oath] else s.me.oaths := by
  unfold State.procSummon at h
  rw [hc] at h
  simp only [hk, hp] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rw [State.endSummon_oaths]
    show (State.payProc _ p.cost cs).me.oaths = _
    rw [State.payProc_oaths]
    rfl
  · contradiction

/-- **破坏这张卡以外的卡，不破坏自己**（`Sweep.others`；裁决之龙、终焉之王 迪米斯）：这一环记着的怪兽不在要破坏的里面 -/
theorem Sweep.strikes_self (w : Sweep) (hw : w.others = true) (own : Bool) (m : Monster) :
    w.strikes (some (.monster m.id)) own m = false := by
  simp [Sweep.strikes, hw]

/-- 这一环记着的就是发动效果的怪兽 -/
theorem TrigEffect.selfRef_sweep (w : Sweep) (hw : w.others = true) (id : Nat) (r : Option Ref) :
    (TrigEffect.sweep w).selfRef (some id) r = some (.monster id) := by
  simp [TrigEffect.selfRef, TrigEffect.aboutSelf, hw]

/-- **场上的其他卡全部破坏**：结算之后双方场上的怪兽只可能是发动效果的那只，魔法与陷阱区是空的 -/
theorem State.resolve_sweep_others (s : State) (who side : Side) (id : Nat) :
    (∀ m ∈ ((s.resolve who (.sweep { monsters := true, others := true }) (some (.monster id))).player side).monsters,
        m.id = id) ∧
      ((s.resolve who (.sweep { monsters := true, others := true }) (some (.monster id))).player side).spellTraps =
        [] := by
  constructor
  · intro m hm
    have h := State.resolve_sweep_monsters s who side _ _ m hm
    have h2 : id = m.id := by simpa [Sweep.strikes, Sweep.hitsMonster] using h
    exact h2.symm
  · refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
    have h := State.resolve_sweep_spellTraps s who side _ _ c hc
    cases hk : c.card.kind <;> simp [Sweep.hits, CardFilter.matches, Card.isMonster, hk] at h

/-- **场上没有其他卡的话不能发动**：双方场上只有它一张卡（魔法与陷阱区要破坏的卡是 0 张） -/
theorem State.ignite_sweepOthers_none (s : State) (i : Nat) (ts : List Nat) (t : Option Target) (m : Monster)
    (g : IgnAbility) (w : Sweep) (hm : s.me.monsters[i]? = some m) (hg : m.spec.ignition = some g)
    (he : g.effect = .trig (.sweep w)) (hw : w.others = true) (h1 : ∀ x ∈ s.me.monsters, x.id = m.id)
    (h2 : s.opp.monsters = []) (h3 : w.count s .mine = 0) : s.ignite i ts t = none := by
  have : s.selfOk m g.effect = false := by
    simp only [State.selfOk, he, hw, h2, h3, List.any_nil, Bool.or_false, Bool.not_true, Bool.false_or,
      Nat.lt_irrefl, decide_false]
    rw [List.any_eq_false]
    intro x hx
    simp [Sweep.strikes, hw, h1 x hx]
  simp [State.ignite, hm, hg, this]

/-! ## 等级变化（波动共鸣、骚骚虫、复制植物、光子卫星……；`Monster.lvs`、`SetStat.lv`） -/

/-- 等级没有变化过的怪兽：现在的等级就是卡上写的 -/
theorem Monster.level_nil {m : Monster} (h : m.lvs = []) : m.level = m.spec.level := by simp [Monster.level, h]

/-- 没有等级的怪兽（超量怪兽、连接怪兽）等级不变 -/
theorem Monster.relevel_noLevel {m : Monster} (h : m.spec.hasLevel = false) (o : Option LvOp) (own : Bool) :
    m.relevel o own = m := by simp [Monster.relevel, h]

/-- **等级最少是 1**：变化过的等级不会是 0 -/
theorem Monster.level_pos {m : Monster} (h : m.spec.hasLevel = true) (hl : m.lvs ≠ []) : 1 ≤ m.level := by
  have : m.lvs.isEmpty = false := by simpa using hl
  simp only [Monster.level, this, h, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  omega

/-- 再变化一次之后的等级：在变化之前的数值（中途可以不到 1）上算 -/
theorem Monster.relevel_level {m : Monster} (h : m.spec.hasLevel = true) (o : LvOp) (own : Bool) :
    (m.relevel (some o) own).level =
      max 1 (o.app (m.lvs.foldl (fun n x => x.1.app n) (m.spec.level : Int))).toNat := by
  simp [Monster.relevel, h, Monster.level, List.foldl_append]

/-- **「变成 `n` 星」**：不管之前上升下降了多少，等级就是 `n` -/
theorem Monster.relevel_to {m : Monster} (h : m.spec.hasLevel = true) {n : Nat} (hn : 1 ≤ n) (own : Bool) :
    (m.relevel (some (.to n)) own).level = n := by
  rw [Monster.relevel_level h]
  show max 1 ((n : Int)).toNat = n
  omega

/-- **「上升 `n` 星」**（骚骚虫）：没有变化过的怪兽的等级加上 `n` -/
theorem Monster.relevel_up {m : Monster} (h : m.spec.hasLevel = true) (hl : m.lvs = []) (h1 : 1 ≤ m.spec.level)
    (n : Nat) (own : Bool) : (m.relevel (some (.up n)) own).level = m.spec.level + n := by
  rw [Monster.relevel_level h, hl]
  show max 1 ((m.spec.level : Int) + n).toNat = _
  omega

/-- **「下降 `n` 星」**：没有变化过的怪兽的等级减去 `n`，最少是 1 -/
theorem Monster.relevel_down {m : Monster} (h : m.spec.hasLevel = true) (hl : m.lvs = []) (n : Nat) (own : Bool) :
    (m.relevel (some (.down n)) own).level = max 1 (m.spec.level - n) := by
  rw [Monster.relevel_level h, hl]
  show max 1 ((m.spec.level : Int) - n).toNat = _
  omega

/-- 等级变化不改变有没有等级 -/
@[simp] theorem Monster.relevel_spec (m : Monster) (o : Option LvOp) (own : Bool) :
    (m.relevel o own).spec = m.spec := by
  unfold Monster.relevel; split <;> rfl

/-- **先「变成 `n` 星」再上升**：照样加上去 -/
theorem Monster.relevel_to_up {m : Monster} (h : m.spec.hasLevel = true) (n k : Nat) (h1 : 1 ≤ n) (a b : Bool) :
    ((m.relevel (some (.to n)) a).relevel (some (.up k)) b).level = n + k := by
  rw [Monster.relevel_level (by simpa using h)]
  simp only [Monster.relevel, h, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  show max 1 ((n : Int) + k).toNat = _
  omega

/-- **下降到不到 1 之后再上升**：中途的数值不停在 1（ygopro 把上升下降加在一起，最后才看是不是不到 1） -/
theorem Monster.relevel_down_up {m : Monster} (h : m.spec.hasLevel = true) (hl : m.lvs = []) (n k : Nat) (a b : Bool) :
    ((m.relevel (some (.down n)) a).relevel (some (.up k)) b).level = max 1 (m.spec.level + k - n) := by
  rw [Monster.relevel_level (by simpa using h)]
  simp only [Monster.relevel, h, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hl]
  show max 1 ((m.spec.level : Int) - n + k).toNat = _
  omega

/-- **自己的效果给自己的等级变化在效果被无效时消失**（复制植物；ygopro 的 `RESET_DISABLE`） -/
theorem Monster.negate_relevel_own (m : Monster) (o : LvOp) : (m.relevel (some o) true).negate.lvs = m.negate.lvs := by
  simp only [Monster.negate, Monster.relevel]
  split <;> simp

/-- 别的卡给的等级变化在效果被无效之后还在 -/
theorem Monster.negate_relevel {m : Monster} (h : m.spec.hasLevel = true) (o : LvOp) :
    (m.relevel (some o) false).negate.lvs = m.negate.lvs ++ [(o, false)] := by
  simp [Monster.negate, Monster.relevel, h]

/-- 变成里侧守备表示的话等级的变化都没有了 -/
theorem Monster.turnSet_lvs (m : Monster) (h : (m.faceUp && m.spec.canTurnSet) = true) : m.turnSet.lvs = [] := by
  simp only [Monster.turnSet, h, ↓reduceIte, Monster.doze]

/-- 离场的话变回卡上写的等级：变成的卡和等级没有变化过一样 -/
theorem Monster.relevel_toCard (m : Monster) (o : Option LvOp) (own : Bool) : (m.relevel o own).toCard = m.toCard := by
  unfold Monster.relevel; split <;> rfl

/-- **按条件选卡时看现在的等级**（`Monster.seen`；仪式召唤解放场上的怪兽、数「……星怪兽」）：等级变化过的怪兽的等级是
`Monster.level` -/
theorem Monster.seen_level (m : Monster) (h : m.lvs ≠ []) (spec : MonsterSpec) (hk : m.seen.kind = .monster spec) :
    spec.level = m.level := by
  have : m.lvs.isEmpty = false := by simpa using h
  simp only [Monster.seen, this, Bool.false_eq_true, ↓reduceIte] at hk
  generalize (if m.asleep && m.faceUp then m.toCard.lying else m.toCard) = c at hk
  unfold Card.atLevel at hk
  split at hk
  · simp only [CardKind.monster.injEq] at hk
    exact hk ▸ rfl
  · rename_i hn
    exact absurd hk (hn spec)

/-- **只改变等级的效果**（骚骚虫、波动共鸣）：对象表侧表示的话等级这样变化一次（不是它自己的效果给的），别的都不变 -/
theorem State.setMon_level (s : State) (who side : Side) (w : SetWho) (o : LvOp) (mv : Bool) (m : Monster)
    (h : m.faceUp = true) :
    s.setMon who side { who := w, val := .same, atk := false, lv := some (.op o), lvMoves := mv } m =
      m.relevel (some o) false := by
  have h1 : (m.plus 0 false) = m := rfl
  simp only [State.setMon, h, SetStat.needsDef, State.setVals, LvVal.op?, Option.bind_some]
  simp [Monster.negateIf, h1]
  unfold Monster.relevel
  split <;> rfl

/-- **变成对象现在的等级**（复制植物、幻木龙）：自己的等级变成对象现在的等级 -/
theorem State.setSelf_level (s : State) (side : Side) (w : SetWho) (own : Bool) (m x : Monster) (hx : x.faceUp = true)
    (hl : x.spec.hasLevel = true) (hm : 1 ≤ m.level) :
    (s.setSelf side { who := w, val := .same, atk := false, copy := true, own, lv := some .same } m x).level =
      m.level := by
  simp only [State.setSelf, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, LvVal.self?, Option.bind_some]
  exact Monster.relevel_to hl hm own

/-- **两只的等级都变成合计**（光子卫星、行列怪兽 枪之香车）：发动的怪兽已经不在场上的话什么也不变 -/
theorem State.setBoth_gone (s : State) (z : SetStat) (t : Nat) (m : Monster) (x : Nat) (h : s.findMon x = none) :
    s.setBoth z t m x = s := by simp [State.setBoth, h]

/-- 两只里有一只变成里侧表示的话什么也不变 -/
theorem State.setBoth_faceDown (s : State) (z : SetStat) (t : Nat) (m y : Monster) (side : Side) (x : Nat)
    (hy : s.findMon x = some (side, y)) (h : (m.faceUp && y.faceUp) = false) : s.setBoth z t m x = s := by
  simp only [State.setBoth, hy, h, Bool.false_eq_true, ↓reduceIte]

/-- **「变成 `k` 星」不能以现在就是 `k` 星的怪兽为对象**（波动共鸣；`SetStat.lvMoves`） -/
theorem State.setHits_level (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (m : Monster)
    (hz : z.lvMoves = true) (hv : z.lv = some (.op (.to m.level))) : s.setHits who side z f m = false := by
  simp [State.setHits, hz, hv, LvVal.moves]

/-! ## 把自己特殊召唤的效果（`Rise`） -/

/-- 发动了把自己特殊召唤的效果的话，那是自己的第 `i` 张手卡（`g` 为真时是墓地的第 `i` 张卡）、写着这样的效果的怪兽，
条件和代价都满足（`State.riseOk`） -/
theorem State.rise_card {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.rise g i t d = some x) :
    ∃ c spec r, s.me.riserCard g i = some c ∧ c.kind = .monster spec ∧ spec.rise = some r ∧
      s.riseOk g i c r d = true := by
  unfold State.rise at h
  split at h
  · contradiction
  · rename_i c hc
    split at h
    · rename_i spec hk
      split at h
      · contradiction
      · rename_i r hr
        split at h
        · rename_i hok
          exact ⟨c, spec, r, hc, hk, hr, hok⟩
        · contradiction
    · contradiction

/-- **能发动的条件**：自己的主要阶段、开放状态下，这张卡能从那里发动（手卡、墓地），条件成立，这回合还没有用过
（「1 回合只能使用 1 次」的），这回合能特殊召唤这张卡，代价付得起（选的时候不算这张卡） -/
theorem State.riseOk_spec {s : State} {g : Bool} {i : Nat} {c : Card} {r : Rise} {d : List Nat}
    (h : s.riseOk g i c r d = true) :
    s.isMain = true ∧ s.isOpen = true ∧ (if g then r.grave else r.hand) = true ∧ s.procCond r.cond = true ∧
      (r.once = true → s.used.contains (.mine, c.name, .rise) = false) ∧ s.maySpecial .mine c .effect = true ∧
      r.cost.ok (s.me.without g i) d = true := by
  simp only [State.riseOk, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, h6⟩, -⟩, -⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, fun hr => h5.resolve_left (by simp [hr]), h6, h7⟩

/-- **这个卡名的这个效果 1 回合只能使用 1 次**：用过之后这回合不能再发动同名卡的 -/
theorem State.riseOk_used (s : State) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) (hr : r.once = true)
    (hu : s.used.contains (.mine, c.name, .rise) = true) : s.riseOk g i c r d = false := by
  cases h : s.riseOk g i c r d with
  | false => rfl
  | true => rw [(State.riseOk_spec h).2.2.2.2.1 hr] at hu; contradiction

/-- **不能特殊召唤的回合不能发动**（发动过「这回合不能特殊召唤」的卡，或者对方有虚无魔人） -/
theorem State.riseOk_noSpecial (s : State) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat)
    (h : s.maySpecial .mine c .effect = false) : s.riseOk g i c r d = false := by
  cases h1 : s.riseOk g i c r d with
  | false => rfl
  | true => rw [(State.riseOk_spec h1).2.2.2.2.2.1] at h; contradiction

/-- 支付代价不改变自己的怪兽（`Rise` 的代价都是手卡、卡组、墓地的卡，不碰场上的卡） -/
theorem Player.risePaid_monsters (p : Player) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) :
    (p.risePaid g i c r d).monsters = p.monsters := by
  have h : ∀ (k : Cost) (q : Player), (k.pay d q).monsters = q.monsters := fun k q => by cases k <;> rfl
  cases g <;> exact h _ _

/-- **发动之后这张卡还在手卡、墓地里**：不是代价，结算时才特殊召唤 -/
theorem Player.risePaid_mem (p : Player) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) :
    c ∈ if g then (p.risePaid g i c r d).grave else (p.risePaid g i c r d).hand := by
  cases g <;> simp [Player.risePaid, Player.putBack]

/-- **1 张手卡放回卡组最上面**（僵尸带菌者、锋利小鬼·剪刀）：那张卡离开手卡，成为卡组的第一张 -/
theorem Cost.pay_top (n : Nat) (f : CardFilter) (d : List Nat) (p : Player) :
    ((Cost.bottom n f true).pay d p).deck = pickIdxs d p.hand ++ p.deck ∧
      ((Cost.bottom n f true).pay d p).hand = dropIdxs d p.hand ∧
      ((Cost.bottom n f true).pay d p).grave = p.grave := ⟨rfl, rfl, rfl⟩

/-- 特殊召唤出来的怪兽：攻击表示，或者写着的守备表示；带着「这回合不能攻击」「离场的场合除外」；算特殊召唤过 -/
theorem Riser.monster_facts (x : Riser) (spec : MonsterSpec) (id : Nat) :
    (x.monster spec id).pos = (if x.rise.dfn then .defense else .attack) ∧
      (x.monster spec id).limit = x.rise.lim ∧ (x.monster spec id).outcast = x.rise.ban ∧
      (x.monster spec id).summoned = true ∧ (x.monster spec id).name = x.card.name ∧ (x.monster spec id).id = id := by
  unfold Riser.monster Monster.doze
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **把自己特殊召唤**：能特殊召唤的话，自己的场上多了这只怪兽（最后面），对方的怪兽不变 -/
theorem State.riseUp_monsters (s : State) (who : Side) (x : Riser) (spec : MonsterSpec)
    (h : s.canRise who x = true) (hk : x.card.kind = .monster spec) :
    ((s.riseUp who x).player who).monsters = (s.player who).monsters ++ [x.monster spec s.nextId] ∧
      ((s.riseUp who x).player who.other).monsters = (s.player who.other).monsters := by
  have h1 : (s.riserAt who x).isSome = true := by
    simp only [State.canRise, Bool.and_eq_true] at h
    exact h.1.1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h1
  have hr : ∀ p : Player, (p.release x j).monsters = p.monsters := fun p => by
    unfold Player.release
    split <;> rfl
  simp only [State.riseUp, hj, hk, h, ↓reduceIte]
  cases who <;> exact ⟨congrArg (· ++ _) (hr _), rfl⟩

/-- **已经不在手卡、墓地的话不特殊召唤**（被对方除外了，手卡被换掉了……） -/
theorem State.riseUp_gone (s : State) (who : Side) (x : Riser) (h : s.canRise who x = false) : s.riseUp who x = s := by
  unfold State.riseUp
  split
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- 还在原来的地方才能特殊召唤：手卡里还有这张卡 -/
theorem State.canRise_hand (s : State) (who : Side) (x : Riser) (hx : x.place = .hand)
    (h : x.card ∉ (s.player who).hand) : s.canRise who x = false := by
  simp [State.canRise, State.riserAt, hx, h]

/-- 主要怪兽区放不下的话不能特殊召唤 -/
theorem State.canRise_full (s : State) (who : Side) (x : Riser)
    (h : placeOk who (s.player who).monsters (s.player who.other).monsters false false .main = false) :
    s.canRise who x = false := by simp [State.canRise, h]

/-- **发动被无效**（神之通告、技能抽取以外的反击陷阱）：手卡的这张卡被破坏，送去墓地；墓地的这张卡留在墓地。
不特殊召唤，誓约也不记 -/
theorem State.riseBody_negated (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser)
    (h : s.gameOver = false) (hn : pos ∈ neg) : s.riseBody neg pos l x = (s.riseOff l.who x, neg) := by
  simp [State.riseBody, h, hn]

theorem State.riseOff_hand (s : State) (who : Side) (x : Riser) (hx : x.place = .hand)
    (h : x.card ∈ (s.player who).hand) :
    ((s.riseOff who x).player who).hand = (s.player who).hand.erase x.card ∧
      ((s.riseOff who x).player who).grave = (s.player who).grave ++ [x.card] := by
  simp only [State.riseOff, hx, beq_self_eq_true, List.contains_iff_mem.2 h, Bool.and_self, ↓reduceIte]
  cases who <;> exact ⟨rfl, rfl⟩

theorem State.riseOff_grave (s : State) (who : Side) (x : Riser) (hx : x.place ≠ .hand) : s.riseOff who x = s := by
  simp [State.riseOff, hx]

/-- **不能特殊召唤的话后面的效果也不处理**（科技属 齿轮僵尸、斩机 加武）；「这回合不能……」照样记下来 -/
theorem State.riseBody_cannot (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser)
    (h : s.gameOver = false) (hn : pos ∉ neg) (hf : x.rise.first = false) (hc : s.canRise l.who x = false) :
    s.riseBody neg pos l x = (s.modifyPlayer l.who (·.swearOath x.rise.oath), neg) := by
  simp [State.riseBody, h, hn, hf, hc]

/-- **「把……，那样做的话特殊召唤」**（魔力猎犬、缓存猫娃L2、成长的鳞茎）：先处理的效果什么都没做的话不特殊召唤 -/
theorem State.riseBody_first (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser)
    (h : s.gameOver = false) (hn : pos ∉ neg) (hf : x.rise.first = true) (hs : (s.resolveBody neg pos l).1 = s) :
    s.riseBody neg pos l x = (s.modifyPlayer l.who (·.swearOath x.rise.oath), neg) := by
  simp [State.riseBody, h, hn, hf, hs]

/-- **「这回合自己不能……」**：效果处理了的话就记下来，没有特殊召唤成功也一样 -/
theorem State.riseBody_oath (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser)
    (h : s.gameOver = false) (hn : pos ∉ neg) (ho : x.rise.oath.any = true) :
    x.rise.oath ∈ ((s.riseBody neg pos l x).1.player l.who).oaths := by
  have h1 : ∀ (t : State) (w : Side), x.rise.oath ∈ ((t.modifyPlayer w (·.swearOath x.rise.oath)).player w).oaths := by
    intro t w
    rw [State.player_modifyPlayer]
    simp [Player.swearOath, ho]
  simp only [State.riseBody, h, hn, Bool.false_eq_true, ↓reduceIte]
  exact h1 _ _

/-! ### 从场上离开的场合除外 -/

/-- 「离场的场合除外」的怪兽离场时不算送去墓地（「送去墓地时」的效果不诱发） -/
theorem Monster.goesToGrave_outcast (m : Monster) (h : m.outcast = true) : m.goesToGrave = false := by
  simp [Monster.goesToGrave, h]

/-- 离场的卡带着记号；带着记号的卡不能用效果特殊召唤（已经除外了） -/
theorem Monster.toCard_outcast (m : Monster) :
    m.toCard.outcast = m.outcast ∧ (m.outcast = true → m.toCard.canSpecial = false) :=
  ⟨rfl, fun h => by simp [Monster.toCard, Card.canSpecial, h]⟩

/-- **带着记号的卡除外**：之后墓地、手卡、卡组里都没有带着记号的卡，它们到了除外的卡里 -/
theorem Player.outcast_clean (p : Player) :
    (∀ c ∈ p.outcast.grave ++ p.outcast.hand ++ p.outcast.deck, c.outcast = false) ∧
      ∀ c ∈ p.grave, c.outcast = true → c.settled ∈ p.outcast.banished := by
  unfold Player.outcast
  split
  · rename_i h
    simp only [List.all_eq_true, Bool.not_eq_true'] at h
    refine ⟨h, fun c hc ho => ?_⟩
    rw [h c (by simp [hc])] at ho
    contradiction
  · refine ⟨fun c hc => ?_, fun c hc ho => ?_⟩
    · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true'] at hc
      rcases hc with (hc | hc) | hc <;> exact hc.2
    · refine List.mem_append_right _ (List.mem_map_of_mem ?_)
      simp [hc, ho]

/-- 没有带着记号的卡的话什么也不变 -/
theorem Player.outcast_none (p : Player) (h : ∀ c ∈ p.grave ++ p.hand ++ p.deck, c.outcast = false) :
    p.outcast = p := by
  have h1 : (p.grave ++ p.hand ++ p.deck).all (!·.outcast) = true := by
    simp only [List.all_eq_true, Bool.not_eq_true']
    exact h
  simp only [Player.outcast, h1, ↓reduceIte]

/-- **每个动作之后**，双方的墓地、手卡、卡组里都没有「离场的场合除外」的卡（`State.adjust`） -/
theorem State.step_outcast {s x : State} {a : Action} (h : s.step a = some x) (w : Side) :
    ∀ c ∈ (x.player w).grave ++ (x.player w).hand ++ (x.player w).deck, c.outcast = false := by
  have h1 : ∀ t : State, ∀ c ∈ (t.outcast.player w).grave ++ (t.outcast.player w).hand ++ (t.outcast.player w).deck,
      c.outcast = false := fun t => by
    cases w <;> exact (Player.outcast_clean _).1
  unfold State.step at h
  split at h
  · contradiction
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold State.adjust
    dsimp only
    split
    · have h2 : ∀ (u : State) (b : Bool), (u.openTriggers b).player w = u.player w := fun u b => by
        unfold State.openTriggers
        cases w <;> (repeat' split) <;> rfl
      rw [h2]
      exact h1 _
    · exact h1 _

/-- 变成里侧表示的话不再是「离场的场合除外」的（ygopro 的 `RESETS_REDIRECT`） -/
theorem Monster.turnSet_outcast (m : Monster) (h : m.faceUp = true) (hs : m.spec.canTurnSet = true) :
    m.turnSet.outcast = false := by
  simp only [Monster.turnSet, h, hs, Bool.and_self, ↓reduceIte]
  rfl

end YuGiOh

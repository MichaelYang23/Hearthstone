import YuGiOh.Puzzles.P001
import YuGiOh.Puzzles.P026
import YuGiOh.Puzzles.P051
import YuGiOh.Puzzles.P076
import YuGiOh.Puzzles.P101
import YuGiOh.Puzzles.P126
import YuGiOh.Puzzles.P151
import YuGiOh.Puzzles.P176
import YuGiOh.Puzzles.P201
import YuGiOh.Puzzles.P226
import YuGiOh.Puzzles.P251
import YuGiOh.Puzzles.P276
import YuGiOh.Puzzles.P301
import YuGiOh.Puzzles.P326
import YuGiOh.Puzzles.P351
import YuGiOh.Puzzles.P376
import YuGiOh.Puzzles.P401
import YuGiOh.Puzzles.P426
import YuGiOh.Puzzles.P451
import YuGiOh.Puzzles.P476
import YuGiOh.Puzzles.P501
import YuGiOh.Puzzles.P526
import YuGiOh.Puzzles.P551
import YuGiOh.Puzzles.P576
import YuGiOh.Puzzles.P601
import YuGiOh.Puzzles.P626
import YuGiOh.Puzzles.P651
import YuGiOh.Puzzles.P676
import YuGiOh.Puzzles.P701
import YuGiOh.Puzzles.P726
import YuGiOh.Puzzles.P751
import YuGiOh.Puzzles.P776
import YuGiOh.Puzzles.P801
import YuGiOh.Puzzles.P826
import YuGiOh.Puzzles.P851
import YuGiOh.Puzzles.P876
import YuGiOh.Puzzles.P901
import YuGiOh.Puzzles.P926
import YuGiOh.Puzzles.P951
import YuGiOh.Puzzles.P976
import YuGiOh.Puzzles.P1001
import YuGiOh.Puzzles.P1026

/-!
# 游戏王：用真实卡牌出的残局

每个残局都是「这回合能不能赢」的问题，卡全部来自 `RealCards.lean`（由真实卡牌数据生成）。
对手可以用盖放的陷阱卡、速攻魔法和手卡里的手坑响应，所以「能赢」的意思是 `State.Wins`：
**无论对手怎么应对**，回合玩家都有办法让对手的基本分变成 0。

结论用 `win_search`、`no_win_search`（`YuGiOh/SplitSearch.lean`）证明：编译时先搜一遍，再由 Lean 的内核检查。「能赢」检查
必胜的打法对对手的每一种应对都赢；「赢不了」检查回合玩家的每一个合法的动作，对手都有办法不输。
检查的办法已经证明过是对的（`State.wins_of_cert`、`State.not_wins_of_cert`），所以

* `p.Wins` 的意思是「有必胜的打法」，
* `¬ p.Wins` 的意思是「**无论回合玩家怎么打，对手都有办法不输**」，不是「我们试过的打法都不行」。

动作里的编号都从 0 开始：`.summon 0 []` 是通常召唤第 0 张手卡、不解放；
`.activate 1 (some (.monster .mine 0))` 是发动第 1 张手卡，对象是自己的第 0 只怪兽；
`.activateSet 0 none` 是发动魔法与陷阱区里的第 0 张卡。注意每用掉一张卡，后面的编号都会往前移一位。
一串动作里双方的动作写在一起：每打开一个响应窗口，双方都要表态，不连锁就写 `.pass`。

残局按编号每 25 道放一个文件（`YuGiOh/Puzzles/P001.lean` 是残局 1～25，`P026.lean` 是 26～50……），这样可以同时编译；
新的残局加在最后一个文件里，满 25 道就开一个新文件。几个文件都要用的定义在 `YuGiOh/Puzzles/Common.lean`。
-/

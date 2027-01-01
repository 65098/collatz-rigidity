# 不变二染色的逐位方差（纸笔）

[FloorZeroOne.criterion](../../External/FloorZeroOne.lean) 将全称收敛化为期限内未见 1 的二值标签在无界一列二倍壳上的方差趋零。[FloorGap.uniform](../../External/FloorGap.lean) 说明其与真反例标签相差比例趋零。无需预设自然密度存在。

在第 h 壳，记 a(r,u) 为模 2^r 余 u 的标签均值。令 B(h,r) 为各 u 下 a(r+1,u) 与 a(r+1,u+2^r) 的差的平方的平均再除以四。两组等大，故 B 是下一层均值平方的平均减去本层均值平方的平均。对 0≤r<h 求和得总方差。替换 ε 比例标签，任意连续层段之和改变至多 4ε（两端均值平方各付 2ε）。

对反例标签，[FuseShift.boundary](../../External/FuseShift.lean) 取 H=⌊√h⌋ 给壳内相邻异色边数至多 O(2^h/√h)。按连续 2^s 项分块，混色块数不超过该边数，故任意两列均值差至多 O(2^s/√h)。取 s=⌊log₂(h)/3⌋，前 s 层总方差 O(h^(-1/3))，有限标签相应为 o(1)。

待证的一个充分条件是沿无界一列 h，对 s≤r<h 有 B(h,r)≤C/(1+r)^(1+δ)+e(h,r)，其中 δ>0 固定且误差绝对值之和趋零。仅固定模数混合不够。壳的上半区指示前 h−1 位全无信息，最后一位承担 1/4 方差。此例仅说明量词缺口，并非不变染色。

## 已编译的加强

[FloorInvariant.criterion](../../External/FloorInvariant.lean) 对任一在所有正整数处不变的谓词 P，任意晚的壳达到任意小的方差，当且仅当 P 常值。未证明任意此种 P 都达到小方差。

[FloorBits.total、segment、stable](../../External/FloorBits.lean) 已验证上述恒等式，并将替换 ε 比例标签的误差从 4ε 改进为 2ε。[FloorBitsGap.uniform](../../External/FloorBitsGap.lean) 对所有层段、所有不短于期限的时钟同时有效。

[FloorDefect](../../External/FloorDefect.lean) 在原映射取 P(x) 表示轨道经过 5。恰在 5 一处破坏不变性。经过 5 和经过 85 的两类不交，因为 5 和 85 下一步分别到 8 和 128，之后只经过 2 的幂。两类各占充分晚的每个壳的固定正比例，故逐位总方差保持正下界。两类全都收敛，此例只检验删去一处等式的代价。

## 从对数位数推进到任意次线性位数

[FloorShift.invariant](../../External/FloorShiftEarly.lean) 已编译。对从 32 起不变的标签，令 $a_s$ 为各余类的比例，$p_h$ 为壳总比例。当 $s\le R^2,\ H^2+50R^2+5\le h,\ H>0$ 时，
$$
 2^{-s}\sum_u |a_s(u)-p_h|\le (K+51+256R)/H+2^{1+s-h}.
$$
这里 K 由已证的合流时间界给出，不依赖 h。将余类测试函数平移所有 $0\le c<2^s$，在整个壳上使用平移合流界，再对 c 平均。每个起点恰访问每个余类一次。无须对每个余类的例外集合取并。

以下是推论。前 s 位总能量等于 $a_s$ 的方差，至多为左侧。取 $R=\lceil\sqrt{s}\rceil,\ H=\lfloor\sqrt{h/2}\rfloor$，则对 $s=o(h)$，前 s 位总能量为 $O(\sqrt{(1+s)/h})$。有限反例标签加统一的 $o(1)$ 误差。因此若存在反例，存在固定整数 $A,C>0$ 使所有充分大的 h 和任意合格时钟 D 满足
$$
 \sum_{\lfloor h/A\rfloor\le r<h}B_{h,r}(f_{h,D})\ge 1/C .
$$
只须先把 A 取到使低位上界小于总方差下界的四分之一，再取 h 足够大。对经过 5 的标签，这种高位持续现象无条件发生。

## 不再需要可和主项

写 $M_h=\max_{0\le r<h}(r+1)B_{h,r}(f_{h,D_h})$。上式推出有反例时 $M_h\ge 1/[C(1+\log(2A))]$，因为对该段求和，调和权重之和至多 $1+\log(2A)$。所以只需沿一列壳证明 $M_h\to0$，允许临界 $o(1/(r+1))$ 而不需要固定的额外负幂。此为充分条件，未证明其必要性。

更精确的等价目标是对每个固定整数 $A\ge 2$，高段和的下极限为零。或者对每个 A，都能在任意晚的壳上找到一个只读最低 $\lfloor h/A\rfloor$ 位的二值预测器，其预测有限标签的错误率任意小。给定余类内概率 a，最优错误率 $\min(a,1-a)$ 介于 $a(1-a)$ 与 $2a(1-a)$ 之间，而高段和正是 $a(1-a)$ 的平均。两种形式若全体收敛都由常值预测器实现。禁止以已知反例颜色来条件化再声称两类首落分布重叠，见二号的单点对照（工作区笔记 Q2_首落再生的条件障碍与单点改边对照.md）。

## 验证进展

[FloorBitsTail.obstruction](../../External/FloorBitsTail.lean) 已将上面关于 A,C 的必要条件完整编译，使用 [FloorShift.sharp](../../External/FloorShift.lean) 主项常数 2 的版本。[FloorEnergy.criterion](../../External/FloorEnergy.lean) 已将总能量判据编译。单层必要条件也可用简单平均得到较小常数，至少一层 B 不小于 1/(Ch)，该层 (r+1)B 不小于 1/(AC)。

[FixedPascalSum.decayTsum](../../External/FixedPascalSum.lean) 已编译，按固定总指数 S 分组的原始字符系数的模可以对全部 S 求和，仍有同一个常数乘 n 的负 6409 次幂。它处理的是逆向词概率，尚未控制上面的真实颜色方差。

[FloorBitsTail.witness](../../External/FloorBitsWitness.lean) 已编译单层必要条件。[FloorBitsInt.criterion](../../External/FloorBitsInt.lean) 已编译对应的整数等价判据，允许在选出的每个 h 自行加长 D。反方向在已知全体收敛时直接选足以验证整个壳的 D，因此不能据此断言固定最短期限下单层最大值也必趋零。

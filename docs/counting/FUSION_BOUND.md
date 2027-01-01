# 仿射族同步合流与终点倒数和

## 两个无条件定理

记 $T(x)$ 为偶数取 $x/2$、奇数取 $(3x+1)/2$ 的快捷映射，$G(x)$ 表示轨道到达 1。

[uniform](../../External/FuseUniform.lean) 证明存在由 [width](../../External/FuseSchedule.lean) 定义的自然数函数 $r(t)\to\infty$，对每个 $\epsilon>0$，充分大的 $t$ 以及所有自然数 $x,N$ 满足 $N\ge 2^t$ 时，有
$$
\#\{y\in[x,x+N):\exists\,0\le h,c<r(t),\ T^t y\ne T^t(3^h y+c)\}
\le\epsilon N .
$$
每个保留的 $y$ 上，整个有限族在同一个时刻合流。$r(t)$ 由有限分支递推和阈值选择给出，未得到显式增长速度。

特别地，[boundary](../../External/FuseUniform.lean) 无条件证明
$$
\forall\epsilon>0\ \exists L\ \forall x,N\in\mathbb N,\quad
N\ge L\ \Longrightarrow\
\#\{y\in[x,x+N): G(y)\ne G(y+1)\}\le\epsilon N .
$$
这里比较的是收敛标签。这个上界与两种标签均有正密度在逻辑上可以相容。即使边界比例趋零，其沿二倍区间的级数仍可能发散。[TurnSeries](../../External/TurnSeries.lean) 的可和性前提依然待证。

## 证明的主要步骤

状态递推和有限吸收字参考工作区对 355 号稿的 C89 复核（工作区笔记 355_C89融合复核.md）。这里用势函数和最大值原理证明定性极限，未假定文稿中的概率尾界或永久分歧渐近公式。

1. [FuseState](../../External/FuseState.lean) 对有向轨道对写 $Y=3^h X+c$，其中 $h\ge0$，$c$ 允许为负。按 $X$ 的奇偶分成 lo 与 hi 两支。$h=0$、$c$ 奇且 $X$ 奇时交换两臂。[FuseStep.update](../../External/FuseStep.lean) 证明两支的符号和系数均与实际迭代相符。
2. 在 $h>0$ 定义 $d(h,c)$ 为同时整除 $c$ 和 $3^h-1$ 的最大二幂指数，$h=0$ 时取零。$c$ 偶、$h>0$ 时两支深度之和至多 $2d(h,c)-1$。这控制了奇步数差不变的时段。
3. 取 $p=99/100$、$a=4/7$，定义
$$
V(h,c)=h+10^6(300-(h+300)p^h)+a^h\sqrt{|c|}+2p^h d(h,c).
$$
[外部漂移界](../../External/FuseDrift.lean) 证明在有限集合 $h=0,\ \sqrt{|c|}\le10^7$ 之外，两支的 $V$ 之和不超过 $2V$。所有有界的下水平集均有限。[FuseReach.all](../../External/FuseReach.lean) 证明从每个状态都存在一条有限分支路径到 $(0,0)$。
4. [FuseMaximum.vanish](../../External/FuseMaximum.lean) 对有上界的次调和函数使用 $f-\epsilon V$ 的最大值原理。若 $f(0,0)=0$ 且 $f\le1$，则 $f\le0$。[FuseLimit.limit](../../External/FuseLimit.lean) 将其应用于尚未吸收的分支比例的单调极限。只知道每个状态都有一条吸收路径，本身不足以推出这个极限。
5. [FuseCount.count](../../External/FuseCount.lean) 用奇斜率仿射整数列按指标奇偶分解，得到任意长 $2^t$ 的整数段上未合流数的上界。再用有限并、分段计数和 [FuseSchedule](../../External/FuseSchedule.lean) 的对角选择得到任意大区间的结论。无须假定单条整数轨道的奇偶序列随机。

## 对实际终点倒数和的改进

沿用[跨深度原像计数](../density/RESIDUE_HARMONIC.md) 的参数，取 $k^2+k\le n$，$M\le k$。用统一高度 $I$，令 $Y_I$ 为此前的跨深度去重终点集。记 $\mathcal H_I=\sum_{y\in Y_I}1/y$。

[fixed](../../External/FuseStatic.lean) 已证明 $Y_I$ 恰为 $Y_0$ 中在高度 $I$ 内未认证的点。关键是中央带内一个余类对应唯一实际终点，因而在相同高度下原像要么一起保留，要么一起删除。该等式没有推广到各深度不同高度的情形。

设 $F_k=[0,r(k))^2\cap\mathbb N^2$，$q_k$ 为各标签在第 $k$ 步尚未吸收的分支比例之和。[vanishes](../../External/FuseSchedule.lean) 证明 $q_k\to0$。[FuseMass.upper](../../External/FuseMass.lean) 无条件证明任意高度下未同步的终点倒数和至多
$$
4(2M+2)(k+1)q_k.
$$
该结果先在每个 $[3^s/2,3^s)$ 上估计再相加，允许终点集由原像筛选自适应选出，无须额外分布假设。

对任意自然数预算函数 $J(y,h,c)$，令 $U_J$ 为 $Y_0$ 中同时满足以下条件的点。

* 所有 $(h,c)\in F_k$ 满足 $T^k(3^h y+c)=T^k y$。
* 对所有这些 $(h,c)$，起点 $3^h y+c$ 都无法在高度 $J(y,h,c)$ 内认证到达 1。

记 $W_J=\sum_{y\in U_J}1/y$。[FuseSieve.bound](../../External/FuseSieve.lean) 证明对每组固定的尺度和筛选参数，都存在一个高度阈值，超过后对全部 $J$ 有
$$
\mathcal H_I\le W_J+4(2M+2)(k+1)q_k.
$$
该高度阈值通过有限集上的收敛点取得，没有给出有效估算。若固定 $M$，新增误差为 $o(k+1)$。共用尾部意味着各标签强相关，不能把多个未认证条件的比例直接相乘。

## 精确缺口

[FuseGoal.Bound](../../External/FuseGoal.lean) 要求对每个 $D,C$，先固定满足 $\mathrm{Good}(16C+1,M,Q,m)$ 的 $M,Q,m$，再对任意下限 $L$ 找到 $k>L,\ k^2+k\le n\le2k^2$ 和一组 $J$，使
$$
8(16C+1)3^m\,W_J < k+1 .
$$
criterion 已证明等价性。当前没有证明这个小常数上界。新结果排除了未同步部分承担线性倒数和的可能，保留了成片同步且整族未认证的部分。不能仅凭同步推出其中任一点收敛。

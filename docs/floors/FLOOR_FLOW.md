# 永久最低点分布及逐类出口的精确收支

12 月 29 日。T 为快捷步，S 为奇步。记 $m(x)=\min_{i\ge0}T^ix$，$M=\{b>0:m(b)=b\}$，$u(x)=\mathrm{StreamEdge.mass}(x)$，$z(x)=\sum_{Tw=x}u(w)-u(x)$，$\kappa=\log(4/3)/2$。本文把 [FLOOR_SPECTRUM](FLOOR_SPECTRUM.md) 的整类上界移到同一类内部。下文用的自然密度不需要外部论文。

## 1. 从完全不变到有限例外

Lean 入口为 [EventualDensity](../../External/EventualDensity.lean)、[EventualFloorFlow](../../External/EventualFloorFlow.lean)、[EventualMinimumSeries](../../External/EventualMinimumSeries.lean)、[EventualDistribution](../../External/EventualDistribution.lean)。已覆盖自然密度、有限出口修正、永久最低点质量的 19/20 次幂可和及全变差收敛。以下最低点图的重排及第 4 节属于纸笔推论。

若对充分大的 x 有 $1_P(Tx)=1_P(x)$，则
$$
 \kappa d(P)=\sum_{x\in P}z(x)-\sum_{x\ge1}u(x)(1_P(Tx)-1_P(x)). \tag{1}
$$
第一项绝对可和，第二项有限。[EventualScale](../../External/EventualScale.lean) 在每个固定时长 t 只额外舍去有限初段，保留整数倍平滑性。[EventualNet](../../External/EventualNet.lean) 在有限区间收支中保留全部例外边，得到修正调和极限；[EventualCore](../../External/EventualCore.lean) 由任意子列的极限唯一性给出自然密度。直接把完全不变谓词的 net 作为密度会漏掉第二项。

取完全不变集 G（可取单个类），令 $P_{G,N}=\{x\in G:m(x)\ge N\}$。因 $m(x)=\min(x,m(Tx))$，当 $x\ge N$ 时例外消失。记 $R(b)=m(Tb)$，对 $b\in M$ 有 $b\le R(b)\le(3b+1)/2$。于是
$$
 \kappa d(P_{G,N})=\sum_{x\in P_{G,N}} z(x)
       -\sum_{\substack{b\in G\cap M\\ b<N\le R(b)}}u(b). \tag{2}
$$
出口只能在 $[(2N-1)/3,N)$。每条出口边只计其起点，沿一条轨道此前所有访问该点的来源不随之重复收费。

对 $N=2^L$，$L\ge64$，[EventualOdd](../../External/EventualOdd.lean) 将 (2) 左边上界压到 $15\kappa U_L$，$U_L=\mathrm{ShellInput.cost}(L)/\mathrm{saved}$。这个上界适用于包含小根的 G。它约束的是该类中**从未进入低区的起点**。已经到达小根、后来穿过高处的来源在 (2) 左侧不再出现。

## 2. 压缩到最低点图

记 $\mu_b=d\{x:m(x)=b\}$，$B_b=\sum_{m(x)=b}z(x)$。由 (1) 每个这样的密度存在。对任意一组最低点先截断至 N，余项上自然密度不超过 $d(P_{\mathbb N^+,N})\to0$。因此任意最低点集合都有自然密度，等于对应原子质量之和；对可随取样上限变化的集合，误差也一致趋零，因为有限头部的绝对误差和趋零。即经验分布在全变差下收敛，不需要逐点判别整条轨道是否发散。

对 $b\in M$，由 (1) 或 (2) 在 b 与 b+1 处作差，
$$
 \boxed{\kappa\mu_b=B_b+u(b)-\sum_{c\in M:R(c)=b}u(c).} \tag{3}
$$
若 $R(b)=b$，两处自身权重抵消。反之 $R(b)>b$。最低点固定恰表示它在周期上，因为 $m(Tb)=b$ 保证存在返回。注意一条最后进入周期的轨道也可能先有多个严格上升的最低点。

对 $R(b)>b$，收集所有能到 b 的最低点 $D_b$。它们全都不大于 b。由 (3) 在 $D_b$ 求和，恰有一条边离开，得
$$
 \kappa \sum_{c\in D_b}\mu_c=\sum_{c\in D_b}B_c+u(b). \tag{4}
$$
这是已经继承的质量。即使 $u(b)\to0$，右侧的累计输入仍可不消失。

事实上 $\{x:m(x)\in D_b\}=\mathrm{Hits}(b)$。若 x 访问 b，b 此后不再下降，故 x 的首次最低点在访问 b 时或更早。每当最低点小于 b 时，下一最低点必在当前点之后、抵达 b 以前或当时出现，故 R 的迭代必到 b。反向由 R 的定义。对周期最低点没有出口，(4) 省去 u(b)。

## 3. 有限深度的真实流量

[ShellFloorStream](../../External/ShellFloorStream.lean) 已证明对 $j+k\le h,\ k\ge64$，
$$
 \sum_{y\in M,\ y\ge2^h} v_j(y)\le (j+1) U_k,
 \qquad v_j(y)=\rho_j(y)/y. \tag{5}
$$
从有限集放开即可。因为到达 y 后不会再下降，任何 j 步前驱在这 j 步内即达到自己的永久最低点。每步最多放大两倍，故该最低点至少为 $2^{h-j}$。按首次最低点时钟分组即可用共用预算。

在第 h 壳，$u=v_{\lfloor h/4\rfloor+2}$。从 (5) 可得 $\sum_{b\in M}u(b)<\infty$，以及高区总量 $O((1+h)^7(1.93183/2)^{3h/4})$。因此 (3) 对任一有界测试函数的求和合法。令 $w$ 非负、单调不减且有界，则
$$
 \sum_{b\in M}w(b)B_b=\kappa\sum_{b\in M}w(b)\mu_b+
 \sum_{b\in M}u(b)(w(R(b))-w(b)).
$$
两项皆非负，无法靠不同最低点的符号抵消把右侧压低。特别取 $w(b)=\min(b,X)$，逐根的 $1/b$ 新来源要求左侧至少达到相应的对数成本，见二号的去根结果（工作区笔记 Q2_永久最低点的去根下界与逐类窗口判据.md）。左侧是先按永久最低点分组的 z，不可将 weight 直接换成每个原始 x 的高度。


## 4. 保持临界指数的较短逆时钟

以下为纸笔加强。沿用[三段计数](FLOOR_BALLOT.md)，令 $a=\log_3 2,\ \alpha=H_2(a),\ \theta=\log(a/(1-a))$。对 $j\le ah$ 有
$$
 \boxed{\sum_{y\in M,\ y\ge2^h} v_j(y)
 \ll (j+1)(1+h)^{3/2}2^{-(1-\alpha)h}.} \tag{6}
$$
相对 (5) 避免了用 $h-j$ 代替 h。使用 [RecordTree.bound](../../External/RecordTree.lean) 归约为任意有限奇来源 b，满足 $S^j b=y\ge2^h$ 且 $m(y)=y$。在全长 j 上以 L=h 用 [NearSplit](../../External/NearSplit.lean) 选切点 z，不要求 y 首达。按切点和切点前深度分组，每个 z 至多 j+1 组。由 [NearGap.actual](../../External/NearGapMass.lean) 和权重不增，每组加权质量至多 $4\,\mathrm{NearMix.C}\,h^3/z$。

若 z 位于 k 壳且 $k\ge h$，直接使用全前缀计数的高区倒数和 $O((1+h)^{-3/2}2^{-(1-\alpha)h})$。要点在 $k<h$。令 q 为 z 前 k 个快捷输入的奇数数目。若到 y 的剩余快捷时长不超过 k，则 $2^h\le T^k z<2\cdot 3^q$。否则尚余至多 j−q 个奇步，此时 $T^k z<2\cdot3^q$，又每次奇步使 $x+1$ 至多放大 $3/2$，偶步不增，故
$$
 2^h\le y+1\le 2\cdot3^q(3/2)^{j-q}.
$$
两种情形都给 $q\ge ah-1$，第二种用到了 $1-a\log_2(3/2)=a$。特别 $k\ge ah-1$。
写 $s=h-k$，则全前缀条件给固定下障碍 $-3a$，末值 $W_k=q-ak\ge as-1$。在三段计数中只保留超出该末值的区间，按几何尾求和，k 壳倒数和至多
$$
 C(1+h)^{-3/2}2^{-(1-\alpha)k}(1+s)e^{-\theta as}.
$$
因为 $\theta a>(1-\alpha)\log 2$（差为 $\log(1/(2(1-a)))>0$），对全部 s 求和仍为所需高区量级。乘前段费用即得 (6)。

因此对 $0\le t<1-\alpha$，有 $\sum_{b\in M}b^t u(b)<\infty$，再结合 (2)、(3) 以及最低点的密度尾估计，得 $\sum_{b\in M} b^t|B_b|<\infty$。这里 (2) 的临界指数版可按 [FLOOR_BALLOT](FLOOR_BALLOT.md) 直接对 $m(x)\ge N$ 应用，因其对 $x\mapsto 2x$ 完全不变且自然密度已由 (1) 保证。对分量切开后仍是同一总预算。这个指数还远小于二号所需的高度一次权重。另见三号独立得到的有符号分解（工作区笔记 Q3_CELL_RAY.md）。

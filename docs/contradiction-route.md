# 从一个假想反例到有限图上的数量问题

**截至 2027 年 1 月 1 日，猜想仍未证成。** 我们能证明，一个反例会在所有充分大的尺度上留下正比例的痕迹。现在有几种方法在有限时间或有限图里读出这些痕迹。剩下的工作是从独立的算术估计出发，证明其中一种痕迹不可能维持。以下按数学依赖梳理，外部输入和项目推论分列，不作学术优先权判断。

## 1. 反证法为什么可以从密度入手

采用快捷映射 $T$，偶数减半，奇数取 $(3x+1)/2$。令 $E$ 为永远不到达 1 的正整数，$B(N)=|E\cap[1,N)|$。若 $x\in E$，所有最终走到 $x$ 的正整数都属于 $E$。所以哪怕只找到一个反例，也可以应用 [Lech Mazur 的前驱正下密度定理](../ThirdParty/Mazur/README.md)。

[项目接口](../External/Density.lean)对接普通步和快捷步，给出 $E\ne\varnothing\Rightarrow\exists c,N_0,\ \forall N\ge N_0,\ N\le cB(N)$，另有二倍区间版本。于是只需证明

$$
\forall C,L\in\mathbb N,\quad\exists N>L,\quad C B(N)<N.
$$

[DensityTargets.criterion](../External/DensityTargets.lean) 证明它与猜想等价。先指定倍数，再找任意晚的一个好尺度即可。这个论证同时覆盖进入非平凡周期和轨道永不重复两种情况。没有使用反例集的对数密度为零这一假设。

## 2. 怎样把无限时间的反例变成有限观测

| 观察对象 | 已取得的结论 | 还缺什么 |
| --- | --- | --- |
| 相邻两点是否收敛 | [TurnSeries](../External/TurnSeries.lean) 证明有反例就迫使状态变化的归一化计数级数发散。[残余筛选](../External/StripPreEdge.lean) 将可和的来源剥离。 | 剩余部分的可和上界。 |
| 同一批起点能否连续通过测试 | [GuardArmStrip](../External/GuardArmStrip.lean) 在每个固定正起点上最终识别有向边界。[FinalGoal](../External/FinalGoal.lean) 将猜想转为一次次有限测试。 | 找到统一常数，在任意晚的时间之后找到总质量不超过它的窗口。逐点稳定无法直接控制随时间增大的起点范围。 |
| 首次落点与总用时 | [PooledCriterion.control](../External/PooledCriterion.lean) 在规定高度和 $n\ge2^{40}$ 下，把受限来源的比例压到跨层去重配对均值的 1412 倍以内。[StreamLanding.full](../External/StreamLanding.lean) 还控制首次落入指定小集合或永不落入低区的来源。 | 必须证明真实坏落点或相应的加权支持足够小。允许任意指定小集合，并不能证明坏落点本身构成小集合。 |
| 有限时间内尚未到达 1 的起点 | [MinDensity.residual](../External/MinDensity.lean) 证明按指定时限测试时，最终收敛但误判超时的比例趋零。 | 真正反例始终超时，仍要控制总超时比例。 |

具体地，[持续测试](../External/GuardArmLayers.lean)要求每个 $t\in[T,T+L]$ 都有 $T^t(x)\le2$ 且 $8O(T^t(x+1),9t)\ge37t+20$，这里上标表示快捷映射的迭代，$O$ 统计奇输入次数。[计量函数](../External/GuardArmMeter.lean)对各二倍区间分别归一化再求和。可随起始时钟选择窗口长度，只有总预算必须固定。

一项重要的纠错见 [DensityFloor](../External/DensityFloor.lean)。旧平方窗口的统一上限在晚期已经低于所有中心终点。排除的是这个过强的估计，不能把它的失败算成对反例的排除。

## 3. 密度实际上等于什么

[ScaleLimit.density](../External/ScaleLimit.lean) 对完全不变的集合给出自然密度公式。取 [StreamEdge](../External/StreamEdge.lean) 的三进权重 $\mu$，令

$$
q(y)=\sum_{T(x)=y}\mu(x)-\mu(y),\qquad F=\sum_{y\in E}q(y).
$$

[NetSum](../External/NetSum.lean) 处理可和性。[ScaleBad.exactRate 和 finiteRate](../External/ScaleBad.lean) 给出同一极限

$$
\lim_{N\to\infty}\frac{B(N)}N
=\lim_{N\to\infty}\frac{\#\{1\le x<N:\ x\text{ 未通过规定时限测试}\}}N
=\frac{2F}{\log(4/3)}.
$$

内部边的流入和流出成对消去。无限集合上若把两组可能发散的和直接相减，就会丢掉边界项。[有限图推导](density/NET_DENSITY.md) 保留了这个差额。[NetGoal](../External/NetGoal.lean) 构造只需有限信息的 $U_k$，从 $k=1$ 起单调下降至 $F$。上界越来越精确，极限仍可能严格为正。证明 $F=0$ 仍是完整的猜想。

## 4. 一个可以独立陈述的整数计数目标

保留顶点 $0,\ldots,2M-1$ 及两端都在范围内的边 $x\to T(x)$。忽略方向，去掉包含 0 或 1 的分量。在剩余的单个分量上取最大值，空族取零。

- $P(M)$ 统计分量在 $[M,2M)$ 中的点数的最大值。
- $J(M)$ 统计分量在整个图中满足 $y\equiv2\pmod6$ 的点数的最大值。这些点在完整图中兼有奇、偶前驱，截断后可能只保留一条入边。

[ScaleGoal.sandwich、forced 和 criterion](../External/ScaleGoal.lean) 给出对任意自然数 $r$ 成立的双侧估计

$$
J(M)\le P(M)\le r(J(M)+1)+\left\lfloor\frac{2M}{3^r}\right\rfloor.
$$

先固定大 $r$，再选大 $M$，就能从小的 $J(M)/M$ 推出小的 $P(M)/M$。有一个反例就会迫使每个充分大的 $M$ 上 $J(M)\ge M/D$，其中 $D$ 固定。因此 **独立证明 $\liminf_{M\to\infty}J(M)/M=0$ 就足够**。这里只数最大单个分量，不能把不同分量的点数相加来替代它。截断图中暂未连到 1 的点也可能在更大图中连回 1。

## 5. 为什么多次观察仍未产生矛盾

沿单条轨道，[FloorRayTest](../External/FloorRayTest.lean) 区分最终重复与永不重复。固定合流类，考察未来最低点至少为 $N$ 的部分，将净量乘 $N$。若轨道重复，该量最终为零。若轨道单射，充分高时有统一正下界。这为逃逸提供了专门检验，无法单独排除非平凡周期。

在[永久最低点和净流量](floors/FLOOR_FLOW.md)之外，我们也在工作笔记中研究过最小出口容量、同步旁支、排序增量和多截面净输出。这里不将笔记中的全部极限提升为 Lean 定理。关键障碍是同一份质量能依次穿过许多截面，只有证明新增来源真正互异、代价不可回收，或独立给出小出口，才能与有限预算冲突。

## 6. 两篇论文给主线留下了什么

[第一篇](../PaperI/README.md) 在指定高度条件和起点与 6 互素时证明同终点逆树的二重乘积唯一性。允许 3 的倍数后，显式族给出碰撞。这里的反例针对乘积唯一性，和考拉兹反例无关。

[第二篇](../PaperII/README.md) 描述保留集任意阶乘积相等的条件。高目标、宽带极限下，原树乘法秩占比趋于 $2/3$，不同子集乘积数的归一化二进对数趋于严格介于 $2/3$ 与 1 的常数。两者均使用按原树大小加权的平均绝对误差。

[低位补证](low-bits.md) 对全部原始起终点对等权。固定位数后，所有奇剩余类测试同时趋于均匀，不需要带宽增长。更强的 [uniform_selected](../PaperII/lean/LowBitUniform.lean) 允许每个深度任意选择一批完整逆树。只要保留的起终点对占比至少为固定的 $δ>0$，误差上界至多放大为原上界的 $1/δ$ 倍。

这给出了和反证法直接相连的选择办法。由于 $E$ 完全不变，按反例终点选取时，同一棵树的起点全是反例。还需要两座桥。

1. 从整数中的正下密度，推出这些树在指定高目标窗口中占正比例的起终点对，至少沿某列深度如此。目标要与 6 互素，且树大小不一。
2. 证明这种选择必须在某个固定的低位测试上保持可见偏差，或者找到其他与均匀性冲突的约束。完全不变性本身没有给出这个偏差。

即使第一步成立，两个不变类都各自低位均匀在逻辑上仍然相容。有限截断图的单个分量还需额外处理越界后返回的路径，不能直接视为完整逆树的并。

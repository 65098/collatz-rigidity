# 从有限时限的奇数计数到短区间方差

2026-12-28。新模块依赖本地[定量合流](FUSION_RATE.md)和已接入的密度定理。Banthia 的外部证明没有作为公理或依赖导入。文中关于固定参数的推论与[公开上界核查](../density/DENSITY_COMPARISON.md)互补。

## 可以单独研究的有限不等式

令 $C$ 为普通映射，$T$ 为奇步合并一次除二的快捷映射。固定正整数 $D$。对任意正整数 $d$ 和任意自然数 $L$，寻找自然数 $J,B,r,N$，满足
$$
 B\ge12304dD,\qquad r,N\ge L,\qquad N\ge2^{51(Br)^2}.
$$
记 $W=2^{r^2}$，$M=NW$。把 $[M,2M)$ 分成 $N$ 个互不相交的整数区间 $I_i=[W(N+i),W(N+i+1))$，其中 $0\le i<N$。记
$$
 F_i=\#\{x\in I_i:\exists t\le J+1,\ T^t(x)=1\},\quad
 p_i=F_i/W,\quad \bar p=\frac1N\sum_i p_i.
$$

[GridOdd.sufficient](../../External/GridOdd.lean) 证明，若下列两式能在**同一组参数**上同时满足，就能推出全部正整数收敛。

1. 在 $2M/3<x<2M$ 中，至少 $\lfloor 2M/D\rfloor$ 个奇数在 $J$ 个普通步内到达 1。
2. 命中比例的总体方差满足
   $$
   \frac1N\sum_i(p_i-\bar p)^2 < \frac{1}{8dD^2}.
   $$

Lean 使用整数式 $d(2D)^2\sum_{i,j}(F_i-F_j)^2<M^2$，两者由平方展开等价。这里的和取有序对。高度只需取 2，全部命中都是有限检查。$d,L$ 的全称量词依然需要数学证明。

对于 $D=2^{414806}$，按 [Banthia 的声明](https://github.com/anotb/collatz-density-local/blob/main/Solution.lean)可取 $J=\lfloor10.42818\ln(2M)\rfloor$ 满足第一项，或选更晚的共同截止时间。此处放掉第二种时限，并利用对数的单调性。这一步是源码对照，未在本地导入或编译上游证明。公开计数没有同时给出第二项。固定 $D$ 后，若能证明每个固定的合格 $B$ 下，取 $N=2^{51(Br)^2}$ 和上述 $J$ 时方差下极限为零，就足够了。这是一个较强的充分条件。

[GridOdd.clock、shell、mean](../../External/GridOdd.lean) 把第一项转换为 $\bar p\ge1/D$（$M\ge D$）。普通映射每步的状态等于某个不更晚的快捷步状态或其两倍，命中 1 时只能为前者。将 $x<M$ 的入选奇数映到 $2x$，其余保持不变。两组由奇偶性分开，且全部落在目标区间。增加的一步用于消去倍增。建立均值无需知道哪些起点永远不收敛。

## 不等式如何闭合

记 $k_i$ 是 $I_i$ 内永远不到达 1 的点数。下述常数未优化。对充分大的 $r$、$B\ge2$ 和上述长度条件，[GridAverage.mixed](../../External/GridAverage.lean) 给出无条件估计
$$
  B\sum_i k_i(W-k_i)\le3076NW^2.
$$
同一估计对编号 $N+i$ 换成任意非负起点、正奇数步长的等差数列仍成立。对每行编号 $y$，[GridRate](../../External/GridRate.lean) 与 [GridColumn](../../External/GridColumn.lean) 先把 $2^{r^2}y+v$ 的收敛状态与 $3^{\lfloor r^2/2\rfloor}y$ 比较，再用奇步数的二阶矩把所有 $v$ 上的平均偏差控制在 $r$ 内。总错误数不超过 $3076NW/B$。没有假设同一行内各点独立。

若反例存在，[GridCriterion.necessary](../../External/GridCriterion.lean) 给出固定正整数 $d$ 和门槛 $L$，在 $B\ge12304d$、$r,N\ge L$ 及同一长度条件下，$k_i/W$ 的总体方差至少为 $1/(4d)$。证明将整个区间的异类配对数拆为行内混合项和行间平方差项，见 [GridSpread](../../External/GridSpread.lean)。这一结论涉及真实收敛状态。

改用有限证书。令 $F_i$ 也可以是限定时间内到达任意已证收敛区间 $[1,m)$ 的起点数。对正整数 $q$，记 $U=\sum_i(W-qF_i)_+$，其中正部在每个区间内单独截断。由 $F_i\le W-k_i$，[GridVisit.upper](../../External/GridVisit.lean) 证明
$$
 \frac{\sum_i k_i}{M}\le \frac{3076q}{B}+\frac{U}{M}.
$$
若有反例，整体反例比例最终至少为某个 $1/d$。选 $B\ge6152dq$ 则 $2dU\ge M$。另一方面，当 $q\sum_i F_i\ge2M$ 时，[GridMoment.estimate](../../External/GridMoment.lean) 给出
$$
 2MU\le q^2\sum_{i,j}(F_i-F_j)^2.
$$
合并即得 $d q^2\sum_{i,j}(F_i-F_j)^2\ge M^2$。取 $q=2D$ 就与待证方差上界严格冲突。该论证没有交换有限时限与无穷时限，也没有令最小反例趋向无穷。

**剩余问题**　均值只涉及单个起点。平方项还要控制同一个短区间里两个起点在有限时限内同时命中的频率。固定模数上的极限、全区间计数或同刻合流的上界都未在此给出这种控制。特别地，行内混合小与行间方差大可以同时成立。以上不是完整证明。

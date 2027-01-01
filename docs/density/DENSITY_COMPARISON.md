# 公开上界与本地落点估计

2026-12-28。核查公开源码和本地推论。Banthia 项目尚未导入本工程。下文引用的两个外部计数结论以显式假设出现。没有为其增设公理。

## 从局部奇数计数到全体正整数

[Solution.lean](https://github.com/anotb/collatz-density-local/blob/main/Solution.lean) 的 localized_positive_density 取 $D=2^{414806}$，计数区间为 $N/3<x<N$，仅计奇数，还带有两种时限。放掉时限和加速映射要求，保留普通轨道到达 1，得到 [OddInput](../../External/DescentTransfer.lean)。[项目说明](https://github.com/anotb/collatz-density) 对 $2^{180300}$ 仍标作待 Lean 检验。

令 $O(N)$、$F(N)$ 分别数 $0<x<N$ 中收敛的奇数和所有收敛数。两次不交并给出
$$
O(N)\ge O(\lfloor N/3\rfloor)+\lfloor N/D\rfloor,\qquad
F(N)\ge O(N)+F(\lfloor N/2\rfloor).
$$
第二式把较小起点乘以 2，全部产物为偶数。对任意 $0\le c<3/2$，第一式推出存在常数 $J$ 使 $DO(N)\ge cN-J$。对每个 $0\le r<3$ 取 $c=(r+3)/4$，第二式推出存在常数 $K$ 使 $DF(N)\ge rN-K$。两次归纳中常数吸收小规模项，大规模时由严格斜率差抵消取整误差。见 [oddBound 与 prefixBound](../../External/LocalDensityGain.lean)。

因而 $\overline d(E)\le 1-3/D$。这比直接只数一次区间所得的下界多出三倍的收敛量。倍增后的轨道无需满足原论文时限。[global](../../External/DescentTransfer.lean) 以任意正误差和最终不等式表述，不需要先假设自然密度存在。此处没有声称文献尚未使用过此推论。

## 固定截断

[Results.lean](https://github.com/anotb/collatz-density-local/blob/main/Level/Descent/Results.lean) 的 fixed_cutoff 使用普通映射 $C$，从时刻零开始。若所有小于 $m$ 的正整数均收敛，则任一反例的所有普通迭代值均至少为 $m$。这对非平凡环和逃逸均适用。令 $B=m-1$，对每个 $X$ 都有
$$
m\,\mathrm{badPrefix}(X)^{312}\le(2^{41}X)^{312}.
$$
取正根并取上极限即得 $2^{41}m^{-1/312}$，当且仅当 $m>2^{12792}$ 时该表达式严格小于 1。[cutoff](../../External/DescentTransfer.lean) 证明上述整数不等式。[compatible](../../External/DescentTransfer.lean) 将其与 $X\le c\,\mathrm{badPrefix}(X)$（$X>0$）合并得到 $m\le (2^{41}c)^{312}$。[已接入的正下密度定理](../../External/Density.lean) 没有给出足以产生矛盾的统一小常数 $c$。

[Visits.lean](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Thresholds/Visits.lean) 给出普通轨道曾严格低于固定阈值的比例。若所有低于对应阈值的正整数都已知收敛，则阈值为 $2^{386},2^{565},2^{640}$ 时，反例自然上密度分别严格小于 48.595%、0.099%、0.0329%。[Bařina 项目记录](https://pcbarina.fit.vut.cz/) 覆盖 $2^{71}$，未达这些阈值。

同一 Results.lean 的 first_landing 给出对每个固定 $B,b$ 的首落频率。按首落点 $1\le b\le B$ 分解，收敛起点的频率是所有收敛 $b$ 对应频率之和，因为到达 1 必先进入此区间且首落点唯一。甚至 $B=b=1$ 就能得到收敛集合自然密度在所有固定等差数列上相同。它没有给出移动高度及变化时间联合事件的一致估计。此段为文献推论，未接入本地证明。

## 本地两个不同的均值

[PooledCriterion](../../External/PooledCriterion.lean) 在 $26n\le b\le48n$ 逐层统计落点与时间对，同一高度内跨中心奇步层去重，每层除以 $2^b$ 再取均值。反例存在将迫使所有充分大的 $n$ 和合格的共同 $H$ 上，该均值有统一正下界。允许沿子序列取小值是待证目标。

[NearSites](../../External/NearSites.lean) 另取 $2\le k\le5n$，对 $100n-2k\le b\le100n-k$，从 [origin](../../External/PooledSource.lean) 中每个起点的前 $20k$ 步取首次进入 $[0,2^b]$ 的落点。每层只按落点去重。令 $U$ 是各层落点数除以 $2^b$ 后的均值。若 $H\ge2$，这些落点均不能在高度 $H$ 内认证到达 1。未认证允许未来越过 $H$ 后收敛。

[StoppedVariance.maximal](../../External/StoppedVariance.lean) 证明任意长度为 $2^{100n}$ 的起点区间中，前 $20k$ 步某时出现 $|2O_i-i|\ge R$ 的比例至多为 $20k/R^2$。余下起点中，固定层和落点的低误差首次落地时间至多有 $10R+50$ 种。[control](../../External/NearSites.lean) 给出当 $R\le k$ 时，保留下来的 origin 数除以 $2^{100n}$ 至多为 $706(10R+50)U$。

[NearCriterion.necessary](../../External/NearCriterion.lean) 因此证明，若有反例，存在 $C,L$ 使每个 $L<k\le5n$ 和每个 $H$ 均有 $C(\lfloor\sqrt{k}\rfloor+1)U\ge1$。使该乘积沿适当子序列任意小仍是待证上界。两个均值的高度区间不重叠，不能把第二个时间因子直接移植给第一个均值。

# 短窗口中逐层去重落点的统一下界

## 结论与缺口

沿用 [NearSites.sites](../../External/NearSites.lean) 的集合，记为 $S(n,H,k,b)$。令 $d=100n$。在 $[2^d,2^{d+1})$ 中，[origin](../../External/PooledSource.lean) 保留前 $d$ 步奇步数处于 bands 中、第 $d$ 步终点在高度 $H$ 内未认证且不在 blocked 中的起点。对每个起点，取前 $20k$ 个快捷步内第一次进入 $[0,2^b]$ 时落在 $[2^{b-1},2^b]$ 的值。同一落点只计一次，忽略时间和起点重数。$H\ge2$ 时 [miss](../../External/NearSites.lean) 保证所有这些值在高度 $H$ 内未认证。未认证的点仍可能在越过 $H$ 后到达 1。

[SyracuseCriterion.necessary](../../External/SyracuseCriterion.lean) 已证明

$$
E\ne\varnothing\quad\Longrightarrow\quad
\exists D,L\in\mathbb N\;\forall n,k\in\mathbb N,\quad
L<k,\quad k^2+k\le n\quad\Longrightarrow\quad
\forall H\in\mathbb N\;\forall b\in[100n-2k,100n-k],\quad
2^b\le D\,|S(n,H,k,b)|.
$$

常数可依赖于反例下密度证据，独立于 $n,k,H,b$。该范围中已消除 [NearCriterion](../../External/NearCriterion.lean) 的平方根损失，并由平均下界加强为逐层下界。旧结果允许 $k\le5n$，其余范围仍需旧估计。

现在只需对任意 $D,L$ 找到一组满足上述尺度约束的 $n,k$，一个 $H\ge2$ 和一层 $b$ 使 $D|S|<2^b$。[sufficient](../../External/SyracuseCriterion.lean) 已把这个待证命题接至反例下密度为零。当前没有得到这个稀疏性上界。选很大的 $H$ 也不能直接排除真实反例。

## 核心不等式

1. 固定总步数 $t$ 和二进余类 $v<2^t$。令 $s=O_t(v)$，则 $T^t(v+2^t q)=T^t v+3^s q$。同一余类中的像为单射。距离起点高度 $h$ 的落点若可达，则 $2^h3^s\le2^t<8\cdot2^h3^s$，所以每对 $(t,v)$ 最多对应三个 $h$。令 $W_{k,h}(z)$ 计数 $0\le t\le20k$ 中满足此不等式且 $z\equiv T^t v\pmod{3^s}$ 的 $(t,v)$。见 [NearColumns](../../External/NearColumns.lean) 和 [ColumnKernel](../../External/ColumnKernel.lean)。
2. [SyracuseBalance](../../External/SyracuseBalance.lean) 与 [SyracusePair](../../External/SyracusePair.lean) 把外部 Syracuse 概率 $P_s$ 的几何间隔递推与二进余类的两种延伸对齐。[SyracuseOccupation.bound](../../External/SyracuseOccupation.lean) 对每个 $s,z$ 和有限时钟上限 $T$ 证明
   $$
   \sum_{t<T}2^{-t}\#\{v<2^t:O_t(v)=s,\ T^t v\equiv z\pmod{3^s}\}\le 2P_s(z).
   $$
   因而 [SyracusePool.point](../../External/SyracusePool.lean) 控制所有距离的合计权重
   $$
   \sum_{h=0}^{2k}2^{-h}W_{k,h}(z)\le48\sum_{s=0}^{20k}3^sP_s(z\bmod 3^s).
   $$
3. 令 $C$ 为已接入外部工程中 explicitSyracuseMixing_six 的常数。对每个 $m\ge1$、$3^s\le2^b$ 和 $S\subseteq[0,2^b]$，[SyracuseSmooth.smooth](../../External/SyracuseSmooth.lean) 给出
   $$
   \sum_{z\in S}3^sP_s(z\bmod3^s)\le3^m|S|+2\cdot2^b C/m^6.
   $$
   使用了工程锁定的 Erdos1135.ND.PositiveDensity 证明，不依赖 Banthia 的外部计数假设。
4. 固定一个 $b$。对 $0\le j\le\lfloor k/200\rfloor$，从第 $100(n-j)$ 层的起点 $x$ 出发，映射到第 $100n$ 层的 $2^{100j}x$。前置偶步不改变原来的首落点。条件 $k^2+k\le n$ 使得收紧奇步偏差后仍能进入原来的 bands。前 $19k$ 步保证下降，余下时间容纳前置偶步。详见 [SyracuseLift](../../External/SyracuseLift.lean) 和 [SyracuseReach](../../External/SyracuseReach.lean)。各层对应的距离 $100(n-j)-b$ 两两不同。
5. 反例存在时，取 [shellDensity](../../External/Density.lean) 给出的乘数 $c$。充分大的允许尺度上，每个起点区间都有至少 $1/(16c)$ 的比例可供计数。[SyracuseWindow.uniform](../../External/SyracuseWindow.lean) 对原集合 $S(n,H,k,b)$ 得到
   $$
   1\le3072000c\left(3^m\frac{|S|}{2^b}+\frac{2C}{m^6}\right).
   $$
   先按 $c,C$ 固定 $m$ 使误差项贡献不超过 $1/2$，即可取 $D=6144000c\,3^m$。这个常数只用于存在性论证。

## 适用范围

单个距离的 [ColumnExcess.control](../../External/ColumnExcess.lean) 仍含重叠误差。[ColumnMoment.bounded](../../External/ColumnMoment.lean) 给出 960 的统一上界，无法推出统一可积性。上述逐层结果利用多个起点尺度共用同一落点集合，避免了对单个距离作这种假设。[ColumnCriterion](../../External/ColumnCriterion.lean) 在较宽范围另给出等差数列中高占用余类的必要条件。

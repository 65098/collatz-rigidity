# 同壳真实首落的对数放大

2026-12-29。有限构造已由 [BalanceLanding.constructTimed](../../External/BalanceLanding.lean) 证明，以下渐近解释为纸笔推论。改进一号反例（工作区笔记 Q1_偶落点反链与逐子集线性界的反例.md）的幂次。针对任意首落名单传递，不能由此断言存在考拉兹反例。

固定整数 $m\ge1$。令 $H_0=0$，$H_j$ 为使 $2^{H_j}\ge3^j$ 的最小整数，$e_j=H_j-H_{j-1}\in\{1,2\}$。严格有
$$3^j+1\le2^{H_j}<2\cdot3^j\quad (1\le j\le m).$$
从 w 逆读该词，$z_0=w,\ z_j=(2^{e_j}z_{j-1}-1)/3$。指定 $z_m\equiv1\bmod 3$ 并要求整数，等价于一个模 $3^{m+1}$ 的 w 剩余类，因总分子中 w 的系数为 $2^{H_m}$。从最终整除性逐步模 3 检查即得各前缀合法。加上 w 奇得到模 $2\cdot3^{m+1}$ 一类。各中间点为三进单位，否则不能继续逆推。

令 $Y=2^k\ge100(m+1)9^m$。取该类位于 $[Y-Y/(4\cdot3^m),Y)$ 的所有 w 为 E。则 $p=|E|/Y$ 在 $1/(48\cdot9^m)$ 和 $1/(12\cdot9^m)$ 之间。令 $a_j=3^j2^{-H_j}$，则
$$a_j z_j=w-\tfrac13\sum_{l=1}^j a_l,\qquad \tfrac12<a_j\le1-\tfrac1{2\cdot3^m}.$$
因此 $Y\le z_j<2Y$。从 $z_j$ 正向到 w 的最后奇步若经过偶点，末个偶点为 $2w\ge Y$。所有其他中间偶点也不小于 Y。故 $z_j$ 首次严格穿越 Y 时落在 w，时钟恰为 $H_j$。

每个 w 和 j 对应不同起点，因为首次穿越值和时钟都唯一。于是
$$\frac{\#\{Y\le b<2Y:\ b\text{ 奇单位，首次低于 }Y\text{ 落在 }E\}}Y\ge mp\gg p\log(1/p).$$
所有源都在紧邻门槛的同一个壳，期限不超过 $2m$。仅此已排除任何对 h 一致的 $C p(1+\log(1/p))^\theta + o_{k\to\infty}(1)$ 上界，其中 $\theta<1$。先固定 m 再令 k 增大。若要控制任意远的某些源壳，可再用一号分支法，分歧指数取 3 至 8，与原 e 不同。临近壳结论完全不需要联合混合。

若有人提出任意 $u\le k$ 下的 $C(u^\theta p+2^{-cu})$，取 $u=\lceil A m\rceil$ 且 $cA>\log_2 9$，则同样迫使 $\theta\ge1$。当前 [FloorNull.split](../../External/FloorNull.lean) 对应幂次 4。

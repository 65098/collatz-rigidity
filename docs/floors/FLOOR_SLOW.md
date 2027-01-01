# 真实出口附近的慢记录和高度代价

## 文献边界

* [Long I 定理 4.1 的证明与推论 4.2](https://hexagonmath.org/pdf/2612.09277v1#page=10) 对永久最低点 b 为奇三进单位时已经给出 $\mu_b\gg1/b$。证明中取 $v=b$，非周期常数为 $5/(63L)$，周期为 $25/(336L)$，$L=\kappa/\eta_{\rm Long}$。这里用到作者定义的精确下确界，不能用工程中任选的正下界替换等式中的常数。二号的逐点复核（工作区笔记 Q2_Long逐根明示常数与慢记录离干分账.md） 处理低点污染。
* [Plasma 严格首访定义](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/strict_arrivals.tex#L20-L27) 保证到达目标之前始终更高。结合[访客比例证明](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1204-L1246)，目标本身若是永久最低点，严格来访者也具有该最低点。因此本地逐根下界保留独立形式化价值，不主张首创。
* [Long II 定理 8.1 及 §9](https://hexagonmath.org/pdf/2612.09278v1#page=11) 给出停止森林容量的上界，且提出全局加权和除以对数下极限为零的充分条件。其慢记录是到达未来最低点之前的点。最后一次低于 N 的出口 a 自身满足 $m(a)=a$，记录长度为零，不能充当该慢记录。
* [Plasma 不同映像](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L973-L991) 支持本地 [条件排序判据](../overview/PUBLIC_COVERAGE.md) 的外部前提。最低点全体密度的幂次上界与逐类净输入之间有出口修正。另一个独立目标可以直接用最低点密度，见下文。
* [第 376 篇](https://rstation.ai/problems/collatz/papers/376) 的定理 1、2 明列外部算术输入。其短块结论可用于出口后的不下降段。给定任意有限长度 k，取 $x_i=3^i2^{k-i}t-1$，$0\le i<k$，$9\mid t$。按中国剩余定理可令各位置有独占一次素因子，而每个位置依然只有一个更小的奇父，详见三号（工作区笔记 Q3_376_EXIT.md）。该例只检验有限条件。
* [第 1 篇 v3](https://rstation.ai/problems/collatz/papers/1) 的保护词表明同深度逆搜可以完全失败。推论 7 和命题 17 支持延长共同未来与改变两侧深度，但构造族没有覆盖任意最小反例。若要用这一思路同时排除非平凡周期和逃逸，需针对每个可能的最小反例排除所有深度上的保护。

## 逐类最低点与有限高度

设 $G=G_x$ 是与 x 合流的类，$D(N)=\sum_{b\in G,N\le b<2N}b\mu_b$。由 [FloorGoodDensity.uniform](../../External/FloorGoodDensity.lean) 有绝对常数 $c>0$，若 x 轨道无重复，则每个整数 $N>x$ 上 $D(N)\ge c$。否则 D 最终恒零。这给出一个可以绕开出口修正的目标。若能证明每个类某个 $N>x$ 上 $Nd(G\cap H_N)<c/2$，则 $D(N)\le 2Nd(G\cap H_N)<c$。这和用净输入上界是不同的充分条件，均待证明。

[FloorPrefixForest](../../External/FloorPrefixForest.lean) 把任意奇单位 $z\le X$ 作为首次进入低区的目标。固定 X 时这些来源按 z 不交，因此 [FloorPrefixUnit](../../External/FloorPrefixUnit.lean) 给同一个永久最低点 b 的奇单位前缀数 $\ll X\mu_b$。当 b 是奇单位永久最低点时，[FloorPrefixOdd](../../External/FloorPrefixOdd.lean) 将非单位奇数 z 变成 $4z+1$，保留同一后继，且因 $z\ne b$ 保留最低点。[FloorPrefixAll](../../External/FloorPrefixAll.lean) 汇总二幂倍数后得到
$$
 \#\{1\le z\le X:m(z)=b\}\le C X\mu_b.
$$
此论证需要 b 的单位条件。若存在三倍数永久最低点，其所有来访者只有二幂倍数，零密度却含根。上述前缀界也可由 Plasma 严格来访者在同一二倍壳至多重叠十六次的论证推出，使用时必须保留严格首访。

## 从两个截面找到慢记录（组合推导为纸笔）

无重复轨道，$N>2x+1$，a 和 b 分别为最后低于 N 和 $2N$ 的点。从 a 到 b 用 j 个奇步，$X=\max_{1\le i\le j} S^i a$。沿用 [FLOOR_RAY](FLOOR_RAY.md) 的 $B(N)=N\,\mathrm{net}(G\cap H_N)$。若 $B(2N)\le 2\eta$，则 $j>\mathrm{depth}(b)\gg\log N$。这条上界假设尚未证明。各中间奇点互异，最低点介于 N 和 b 之间，属于同一合流类。由 [FloorRayPeak.bound](../../External/FloorRayPeak.lean) 有 $Nj\le CXD(N)$，因此
$$
 \boxed{ B(2N)>2\eta\quad\text{或}\quad (X/N)D(N)\gg\log N.}
$$
若 D 有界且第二种情况成立，峰值至少为 $N\log N$ 的常数倍。X 包含离开 $2N$ 后再次返回的高峰。

从 a 到 b 经历 q 次相邻后缀最低点更替。每个新最低点落在 $[N,2N)$，故 $1\le q\le D(N)/c$。至少一段从旧最低点 p 的下一奇点到新最低点 v 的奇步数 J 满足
$$ J+1\ge j/q\ge c j/D(N). $$
p 是高度 $p+1$ 的出口，$v=m(Tp)$。若 $J\ge59$，[FloorSlowExit.record](../../External/FloorSlowExit.lean) 取 $z=S^r(Sp)$，$r<59$，使
$$
 m(z)=v,\quad v<z<3v/2,\quad S^i z\ge 2^{-i/100}z\quad(0\le i\le J-r).
$$
首次到 v 的时长为 $J-r$，相对高度自动满足 Long 的多项式限制。整数证明最小化 $2^r(S^r(Sp))^{100}$，用 $3^{100}<2^{159}$ 限制 r。若 $B(2N)\le2\eta$ 且 $D(N)=o(\log N)$，就得到到达时间趋于无穷、相对高度小于 3/2 的慢记录。高峰和慢记录未必在同一段。

仍允许偶尔高升后回落，或所有窗口保持昂贵出口。Long 的慢记录总和是容量上界的一部分，找到记录本身不产生额外下界，不能对共享后段重复计费。非平凡周期仍需另证。

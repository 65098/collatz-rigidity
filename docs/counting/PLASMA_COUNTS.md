# 相邻门槛谱、对数误差与首次合流

2026-12-29。公开稿对照和纸笔推论。外部渐近定理未作为 Lean 公理。

[Plasma AI §30，Two scales for the counts](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1599-L1640) 取 $\kappa=\ln(4/3)/2$，正奇起点 $x\le8^n$，正奇终点 $y\le3^n$，包含 1。时钟 $j=n,n+1$ 共用截断。每条路径权 $1/(\kappa x)$。记 $K_n$ 为后行超过 t 的格数减前行相应格数，$K_n^\circ$ 只取恰在第 j 次奇返回首访 y 的路径。极限 $K(t)=\#\{G\text{ 逃逸}:d_G>t\}$，$d_G$ 为分量自然密度。

* 首访表在整个正半轴作 $L^1$ 收敛。由降序排列补零后的逐秩绝对差之和等于门槛计数绝对差的积分，立即得到插入密度序列的排序公式。
* 全到达表在每个固定有界门槛区间作此收敛，$\int |K_n|\to1$。按 $t/n$ 观察还能读出周期分量密度与奇周期长度之比。
* 二号同窗公式（工作区笔记 Q2_同窗排序的精确增量.md） 用所有正奇起点，终点取旧周期 $y<2\cdot3^n$。比较时把本地表除以 $\kappa$。每条路径还乘 $p_j(x)=\prod_{h<j}w(S^h x)$，$w(z)=3z/(3z+1)$。本地谱为 $R_\kappa(t)=\#\{G:b_G/\kappa>t\}$。

## Wang 能量对门槛谱的约束

用 [Wang 定理 1.1、式 (4)–(5)](https://hexagonmath.org/pdf/2612.09500v1#page=3) 的能量
$$
E_G=\sup_{x\in G}\sum_{j\ge0}-\log w(S^jx),\qquad \sum_{G\text{ 逃逸}} E_G<\infty .
$$
每条逃逸分量历史都有 $e^{-E_G}\le p_j(x)\le1$。故逐终点、逐深度，$e^{-E_G} M_j(y)\le v_j(y)\le M_j(y)$，其中 $M_j$ 为无起点截断、无折损的调和和。先沿同一条逃逸主干固定整数相位取极限，再把相位送向后方平台，使用 [Plasma 分量极限](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1681-L1694) 及本地相位公式（工作区笔记 Q3_LEDGER_LIMIT.md），两种相位原点可相差固定整数。得到
$$
e^{-E_G}d_G\le b_G/\kappa\le d_G .
$$
对每个正 t，超门槛的类有限。把非负区间指标逐类积分，得到
$$
\boxed{\int_0^\infty (K(t)-R_\kappa(t))\,\frac{dt}{t}
=\sum_G\log(\kappa d_G/b_G)\le\sum_G E_G<\infty .}
$$
特别地，$u\downarrow0$ 时，在 $[u,2u]$ 上两种极限计数不相等的长度为 $o(u)$，因为差是非负整数，长度至多 $2u\int_u^{2u}(K-R_\kappa)dt/t$。若把本地归一化有限表的计数差记作 $R_{\kappa,n}$，应用两边各自的局部 $L^1$ 收敛，得
$$
\lim_{u\downarrow0}\limsup_{n\to\infty}
\frac{|\{t\in[u,2u]:K_n^\circ(t)\ne R_{\kappa,n}(t)\}|}{u}=0.
$$
不能任意指定 $u=u_n$，除非另证两项局部误差均为 $o(u_n)$。若只有一个逃逸分量，两计数在足够小的正门槛都为 1，完全符合此界。

二号的校正公式（工作区笔记 Q2_Plasma首访与三进同窗差额.md） 进一步给出 $\Delta_G=\kappa d_G-b_G=\sum_{z\in G}d(z)/(3z+1)$，其中 $d(z)=\lim_j v_j(z)$。对正密度逃逸类，差严格为正。把它和上面的对数估计、[UnitUniform.floor](../../External/UnitUniform.lean) 合用，得到
$$
\frac{\eta}{\kappa}\sum_G \frac1{d_G}\sum_{z\in G,\ 3\nmid z}\frac1{z(3z+1)}
\le\sum_G\frac{\Delta_G}{\kappa d_G}
\le\sum_G\log(\kappa d_G/b_G)\le\sum_G E_G .
$$
第二步用 $1-u\le-\log u$。该不等式同时控制许多小密度类的相对损失。对单个逃逸类，左侧仍然可以有限。

## 平方差可改为全空间新合流

[Plasma 二次判据](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1741-L1793) 使用全到达表。先去掉终点截断，令 $C_n$ 为上述起点中有序对 $(x,z)$ 满足
$$
S^nx\ne S^nz,\qquad S^{n+1}x=S^{n+1}z
$$
时的 $1/(xz)$ 总和。这就是两行未归一化平方和之差，见 [PlasmaMerge.harmonic_step](../../External/PlasmaMerge.lean)。同起点集必不可少。不同步相交不能计入。

对任意有限正奇起点集和 $y+1\ge6(3/2)^j$，未归一化行质量至多 $(5/2)^j/y$。按 j 归纳，父点 $z=(2^e y-1)/3$ 满足 $z+1\ge2(y+1)/3$，且 $1/z\le(5/4)3/(2^e y)$。合法 e 仅有一种奇偶性，$\sum_e3/2^e\le2$。对 $n\ge5$、$y>3^n$、$j=n,n+1$ 条件满足。两行总质量各为 $O(n)$，故由[外圈误差](../../External/PlasmaOuter.lean)，截断误差为 $O(n(5/6)^n)$。使用 Plasma 原文的渐近输入，
$$
\lim_n C_n/(2\kappa^2 n)=\sum_{G\ \mathrm{周期}}d_G^2/k_G=m_K .
$$
$k_G$ 为奇周期长度。$m_K=1$ 等价于全体收敛。非负性只给下界零，达到 1 仍要求独立的锐下界。此式与三进周期碰撞能量是不同量。

三号的非周期平方差（工作区笔记 Q3_PLASMA_QUADRATIC.md） 指出非周期目标可能贡献常数级的差，即使除以 n 会消失。低点熵（工作区笔记 Q3_ENTROPY_TRANSFER.md） 给 $|Y_H|\ll2^{\alpha H}/\sqrt H$。取 $2^{\alpha H}=O(n)$ 时低点数为 $o(n)$，然而两个 $o(n)$ 的计数之差不必为 $o(1)$，仍需控制高端和低端的净过门槛次数。一个固定正门槛上持续增加一个位置就与现有估计相容。

## 编译范围

[PlasmaRatio.finite](../../External/PlasmaRatio.lean) 已证明有限类的相对损失、对数损失和能量比较，上述逐分量夹逼为显式前提。[PlasmaLarge.error](../../External/PlasmaLarge.lean) 已证明任意有限奇起点集 U 在 n≥5 的外圈平方增量误差上界为 $(5/2)(5/6)^n\sum_{x\in U}1/x$。这两个有限定理没有导入外部稿件的极限结论。

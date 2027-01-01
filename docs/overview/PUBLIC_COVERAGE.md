# 公开定理的覆盖范围与剩余问题

12 月 29 日复核。以下按预印稿原命题作数学输入，不作学术优先权认证。“可推出”包含下面的桥接论证。

## 1. 最低点、分数矩和密度

[Plasma 的 Distinct images](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L973-L991) 给 $s_0=0.9082961851\ldots$，任意 $s>s_0$ 有固定 k，使长度 $2^h$ 的任意正整数区间在 $kh$ 步后只有至多 $2^{sh}$ 个不同的二元组 $(T^{kh}z,J_{kh}(z))$，对充分大的 h 成立。k 和起始阈值通常不可有效给出。$J_i$ 计前 i 步的奇输入。

[Minima and first visits](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L2163-L2239) 用前向最低点 $M(x)=\min_i T^ix$，不同于访问 y 的最小来源 $m_y$。它对所有 X 给 $\#\{1\le x\le X:M(x)\ge m\}\ll_g X m^{-g}$，$0<g<1-s_0$。若有最小反例 m，同样控制反例前缀比例。Freund 的 0.08947 在此处由 Plasma 引述，未单独复核其证书。

取 $s_0<s<1$。该证明的 floor_barrier 给第 h 壳中 $M(b)=b$ 的点数 $O_s(2^{sh})$。令 $\mu_b$ 为永久最低点 b 的质量，$\lambda_b$ 为以 b 为最小成员的合流类质量。类最小值不超过轨道最低点，正质量标签均满足 $M(b)=b$。两种质量 $w_b$ 的壳总量均为 $O_s(2^{-(1-s)h})$。按壳凹性，
$$
 \sum_{2^h\le b<2^{h+1}} b^t w_b^p\ll 2^{(s+t-p)h}.
$$
对 $0<p\le1,\ t\ge0,\ p-t>s_0$ 均可和。对有限 X 的经验质量也一致成立。由此两种 19/20 次幂可和及最低点集合在 $\alpha=H_2(1/\log_2 3)$ 处的倒数可和都被更强的公开估计覆盖。本地 [ShellClassSeries](../../External/ShellClassSeries.lean)、[EventualMinimumSeries](../../External/EventualMinimumSeries.lean) 保留独立形式化价值。

## 2. 主干首次接入的加强版

取任意正奇 x，快捷轨道无重复，奇步主干 $y_i=S^ix$。第 i 行只计首次进入这条奇主干恰在 $y_i$ 的奇来源。令 $a_i$ 为每行任选一个奇步深度的未折损来源倒数和上确界。另一种 $a_i$ 取正深度奇单位互不可达有限反链的倒数和上确界。可推得
$$
 \sup_x\sum_i a_i^p<\infty\quad(s_0<p\le 1),\qquad
 \sup_x a_{(R)}=O_p(R^{-1/p}).
$$
特别 R 个不同位置均达到 m 时，$R^{11}m^{10}\to0$ 一致成立。选 $s_0<p<10/11$ 即可。以下不把单个目标的首访上界误当成逐行可加的上界。

### 2.1 真正需要补的有限步骤

任取 $s_0<u<s<p$，取公开定理在 u 处的 k。取足够大的固定 L 使 $u+k/L<s$。对 h 壳的每个合格切点 z，观察至 $H=kh$。若到主干的最后一段尚未走完，则直至 H 有 $R_j=2^j3^{-J_j}\le W=2^{\lceil H/L\rceil}$。若在 r≤H 接到主干，则同一界到 r 成立。见 [ShellSlope.bounded](../../External/ShellSlope.lean)。

按 $r'=\min(r,H)$ 和 $(T^Hz,J_H)$ 分组。当 $r'<H$，主干无重复，从相同 H 时刻的终点后退固定步数在该主干上至多一个值，故 $T^{r'}z$ 固定。减去共同后段的奇步数，$J_{r'}$ 也固定。当 $r'=H$ 两者已给出。由仿射展开，同组 z 落在长度至多 HW 的区间。因此
$$
 \#U\le(H+1)(HW+1)\#\{(T^Hz,J_H(z)):z\in U\}
 \ll 2^{sh}.
$$
常数不随主干变化。[PlasmaCut.sharp](../../External/PlasmaCut.lean) 已证明本地候选集合的有限式，[PlasmaRank.bound](../../External/PlasmaRank.lean) 对显式外部前提给出底数 1.8775 的特例。外部映像数命题本身未在本地 Lean 核验。

### 2.2 每个切点只付一次

形式化状态：[PlasmaEnvelope](../../External/PlasmaEnvelope.lean) 与 [PlasmaRank.antichainLimit、finiteLimit](../../External/PlasmaRankLimit.lean) 已编译。前提 Distinct 是存在固定正整数 k，使充分大 h 时二倍壳上的映像数不超过 $1.877^h$。原文取 $s=109/120$ 即可，$s_0<s$ 的比较取自原文常数，Lean 对十进近似值和 $2^{109}<1.877^{120}$ 作了核验。Lean 的结论是从这个前提到 $R^{11}m^{10}\to0$，没有引入新公理。一般 p 的可和性及下述纯文献路线为纸笔论证。

本地路线使用 [NearShare](../../External/NearShare.lean)。切点 z 决定唯一的首次接入行以及剩余奇步时长。每行选一个深度后，切前深度固定，故每个 z 只付 $O_L(1/z)$。无重复路径有统一保留率，未折损版本只差固定因子。反链由 [EntryAntichain](../../External/EntryAntichain.lean) 同步新来源，保留固定比例，无需原反链同深。

也可只采用公开论文的工具并补回推步骤。用 [Plasma 记录切法](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L2240-L2356)，将每条路在首次进入奇主干之前或当时的 $\log_2 R_i-i/L$ 首个最大值处切开。切点可以是偶数。后段直到首次奇接入满足 §2.1 的限制。前段有记录性质。每个 z 决定首次奇接入位置，且奇输入数 q 固定；快捷时长 t 可变。原稿 2284–2301 行的卷积上界同时给
$$
 \sum_{t\ge0}L_z(t,q)\ll_L1,
 \qquad\text{因为}\quad\sum_{t\ge q}2^{-t}\binom tq=2.
$$
实际前段无重复，故每个 z 的倒数和仍为 $O_L(1/z)$。反链也可用 [Long 的深层极限与有限修正](https://hexagonmath.org/pdf/2612.09277v1#page=2)，取相邻两点首次进入树。第 i 行（i≥1）的根外奇单位反链容量至多为该树对数密度乘 $\kappa/\eta$，该树按奇时钟的倒数层极限为该密度乘 $\kappa$。第零行用单根树。详见双点树核对（工作区笔记 Q2_Long双点树与永久最低点的加权容量.md）。

最后每行费用由其所有合格切点倒数和控制，各行的 z 不交。用 $p\le1$ 的次可加性，全部行的 p 次幂和至多常数乘 $\sum_h 2^{(s-p)h}$，与 x 无关。这个归约保留了原量词，不能把每个时钟当成不同位置。

## 3. 保留整数坐标的全表也可由公开结果推导

记 $M_n$ 为全部奇来源的 n 步奇映射倒数表，$H_n$ 只留 $x<2^n$，$u$ 取本地深度，$a=\log_2(3/2)$，$B$ 为 S 的无折损推送，$V_n=\kappa\sum_G\lambda_G\sum_{j<n}\delta_{S^jc_G}$。以下另证[本地全表](../density/HARMONIC_FULL.md)的结论。不从无标签排序反推坐标。

**来源分解。** 取 [Source decomposition](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L65-L101) 的频率 0。把 $\sum_{i+j<n}B^j\psi_i(0)$ 改成 $\sum_{j<n}B^j\Psi$，在全部坐标上的一范数误差至多 $\sum_i i\|\psi_i(0)\|_1<\infty$。由[公开通量公式](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L212-L242)，每个类的 $\Psi$ 总和是 $\kappa\lambda_G$。每个固定输入与本类最小奇点的前 n 步访问向量之差除 n 趋零，因为两者异时相交。除 n 后差至多 2，按 $|\Psi|$ 支配收敛。于是
$$
 \|M_n-\mathsf U_n-V_n\|_1=o(n).
$$
只对差取范数。$\mathsf U_n$ 与 $M_n$ 各自的总量都无限。

对 $y\le3^n$，$\mathsf U_n(y)=\Pi_{\lceil\log_3 y\rceil}(y)/y$。与本地 $u(y)$ 之差在这个窗内总计 $O(1)$。[逐三进位差估计](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L123-L146) 表明，第 i 个差只需在 $3^{i-1}<y<16^{i}$ 间的 $O(i)$ 个二倍壳上支付，其他方向的深度差仅影响有界小点。每壳付 $O_A(i^{-A})$。因此 $\sum_{y<Y}u(y)=\tfrac12\log Y+O(1)$，也可直接按本地 16 倍带完整周期求和。

**缩小来源截断。** 固定 $0<\epsilon<a/3$，取 $Y=2^{(a-\epsilon)n}$。对每个 $n\le l<3n$，在 $[2^l,2^{l+1})$ 上除去一致 $o(1)$ 比例，前 $t=\lfloor(2+\epsilon/2)n\rfloor$ 个快捷步有至少 n+1 个奇输入。理由是[公开公平游走耦合](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p01_one_random_start/fair_walk_coupling.tex#L45-L82) 取 $v=l+1,r=n/5$，公平游走到 t 的平均高度始终至少 $n-(1-\log_2(3)/2)t>n/2$。二项偏差并合界保证大概率未触 r，且公平奇数数目超过 n 一个正比于 n 的量。耦合误差 $O(n^{1/4})$，从初段限到上半壳只多常数因子。对奇起点，第 n 次奇步返回点时钟因此不超过 t，有 $S^n x\ge3^nx/2^t>Y$。按壳求和，向 $y<Y$ 贡献的遗漏质量为 $o(n)$。$l\ge3n$ 的遗漏由[原稿尾估计](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1647-L1662)给指数小量。

**补齐整个坐标空间。** $S^jc+1\le(3/2)^j(c+1)$。故 $V_n$ 落在 $y\ge Y$ 的质量至多 $O(\epsilon n)+o(n)$，先取有限类再由密度总和 1 放开即可。$H_n$ 和 $V_n+1_{y<2^{an}}u$ 两者总质量均为 $n\log2/2+O(1)$。后者在 $y\ge Y$ 的质量为 $O(\epsilon n)+o(n)$，前者由低区比较得同界。放开 ε 得
$$
 \boxed{\|H_n-V_n-1_{y<2^{an}}u\|_1=o(n).}
$$
因此原文的门槛定理单独不够，但同一工程中其余公开定理连用足够。该桥接属于本次纸笔推导，未由 Lean 核验。

## 4. 其他候选如何定性

* [最高位方差](../counting/PLASMA_ERASURE.md) 的固定 d 公式只用[宏观平移](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/shifts_and_residues.tex#L17-L38)的二点边缘和有限方差分解。[单点修正](../../External/FloorShadowDefect.lean) 的 every 限定命中 5 的指示，$r<h$，加项只在 $h\ge2,r=h-1$ 出现。[公开 Walsh 章节](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/spectral_sample.tex#L1-L41) 也使用命中 5。精确有限修正没有由渐近独立自动推出。
* [最小残差](../density/PROFILE_RESIDUAL.md) 的无约束部分是有限关联矩阵的像空间计算。每个连通块内各点差向量沿路径相加即可实现任意零和调整，故最小一范数为块总量绝对值之和。极限再用绝对可和与分量通量公式。需另证的是在非负且受限的真实边上仍可达到同一值。本地笔记已给按树转送和截流的纸笔构造，未审定优先权。
* [最低点与有限例外](../floors/FLOOR_FLOW.md)、[移动时钟](../clocks/LATE_HEIGHT.md) 给出了本地形式化接口。公开文献已有[有限缺陷标记和倾斜停时](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p01_one_random_start/landing_law_and_densities.tex#L1-L38)，倾斜最低点不能直接当作普通最低点。
* [有限窗判据](../../External/EventualLateLimit.lean) 分离逃逸与周期。固定 N 先送壳高到无穷再送 N 到无穷，读出逃逸密度；固定 N=2 读出全部反例密度。判据没有证明任一极限为零。

## 5. 后续选题

对每项结果分别记录原文同一结论、可推导性、排除的候选结构、与最终上界的差距。降低改进 0.05 附近全体平均指数的优先级。固定一个逃逸候选类 G，检验逐类窗口（工作区笔记 Q2_永久最低点的去根下界与逐类窗口判据.md）的 $\liminf_N \sum_{b\in G,\ N<b\le2N} b\mu_b=0$。所有上述全局估计仍容许几何间隔的 $1/b$ 原子。该目标只能处理逃逸，非平凡周期需单独处理。

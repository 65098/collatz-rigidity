# 补偿起点与到达 1 的前驱之间的跨尺度协方差

2026-12-29。纸笔推导，未形式化，未证明猜想。沿用 [WORD_BALANCE](WORD_BALANCE.md) 中的补偿定义。下面的负项属于二阶统计量。给出它与实际计数的换算，避免双重扣除。

## 1. 移动尺度上的有限筛选

取 $N=2^n$。在圆 $0\le u<1$ 上用 Lebesgue 概率，令 $x_n(u)=\lfloor 2^{n+u}\rfloor$，$G_n(u)$ 指示 $x_n(u)$ 的普通轨道达到 1，$g=d(G)$。自然密度存在，分部求和给出 $\int G_n\to g$。[Mazur](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) 保证 $g>0$。记 $A_n$ 为在 $8(n+1)$ 个普通步以内达到 1 的指示函数。由 [MinDensity.delayed](../../External/MinDensity.lean) 和 $10.42818\ln 2<8$ 得 $\|A_n-G_n\|_2=o(1)$，因为壳内每个整数权重至多 $1/(N\ln2)$。以下所有渐近结论都可以用有限时钟 $A$ 替换 $G$。

定义对称频带与正交投影
$$
S_n=\{k\in\mathbb Z:0<|k|\le 2^{n-\sqrt n/4},\
\|k\log_2 3\|_{\mathbb R/\mathbb Z}\le n^{-1/4}/8\},\qquad \Pi_n=\operatorname{Proj}_{S_n}.
$$
只保留 $o(N)$ 个频率。下列两条界对所有充分大 $n$ 成立，隐常数依赖本地定量合流常数。
$$
\|(I-\Pi_n)(G_n-\bar G_n)\|_2^2=O(n^{-1/4}),\qquad
\sup_{0\le r\le n^{1/3}}\|G_{n+r}-G_n\|_2^2=O(n^{-1/6}). \tag{1}
$$
$r$ 取整数。证明如下。

* [FuseShift](../../External/FuseShift.lean) 对任何相邻位移给出壳区间内的变色比例 $O(n^{-1/2})$。圆旋转 $u\mapsto u+\log_2 3$ 把 $x=\lfloor2^{n+u}\rfloor$ 变成 $y$，使 $2^d y$ 与 $3x$ 的距离至多 3，$d=1,2$。用 $G(x)=G(2x)$、$G(2x+1)=G(3x+2)$ 和有界条相邻边得到旋转一步的平方差积分 $O(n^{-1/2})$，见已有逐边估计（工作区笔记 AC_壳层旋转与边界幂次下界.md）。因标签二值，旋转 $j$ 步的平方差至多 $O(j/\sqrt n)$。平均 $1\le j\le\lceil16n^{1/4}\rceil$，几何和给出所有不满足频率距离条件的模态乘子 $\mathrm{avg}_j|1-e^{2\pi i k j\log_2 3}|^2\ge1$。Parseval 给出其总能量 $O(n^{-1/4})$。
* 取 $h=2^{-n+\sqrt n/2}$。平均圆平移 $0\le v\le h$。回绕段费用至多 $h$，其余对应整数位移 $0\le c\le 4Nh$。从 $(u,v)$ 换成 $(2^{n+u},2^{n+u+v})$ 后每对整数权重至多 $1/(N^2h(\ln2)^2)$。用 FuseShift.uniform，取 $R=\lceil n^{1/4}\rceil,H=\lfloor\sqrt n/2\rfloor$，有 $c\le2^{R^2}$、$H^2+50R^2\le n$。每个位移的坏点至多 $O(Nn^{-1/4})$，求和得平均平方差 $O(n^{-1/4})$。频率超过截止值时 $|k|h\ge2^{\sqrt n/4}$，平移平均乘子至少 1，给出高频界。
* 对跨尺度，写 $x_{n+r}=2^r x_n+v$，$0\le v<2^r$。快捷走 $r$ 步恰到 $3^{O_r(v)}x_n+T^r(v)$，且 $T^r(v)\le 4^r$，例如用 $T(z)+1\le2(z+1)$。对每个固定 $v$ 用 FuseShift.uniform，取 $R=\lceil n^{1/3}\rceil,H=\lfloor\sqrt n/2\rfloor$，每个坏点对 $(x_n,v)$ 的积分权重至多 $1/(2^rN\ln2)$。求和得第二式。所有调用的 $H^2+50R^2\le n$ 都是渐近条件，有限小样本不适用。

## 2. 把补偿起点折回同一圆

设 $B$ 为新图不含 1 的分量，$Q$ 是其中前 $s$ 步仍在旧图且不属于最大旧子分量的旧连接点。定义
$$
Z_n(u)=(\ln2)2^u\sum_{l=0}^n2^{-l}\mathbf1_Q(x_{n-l}(u)),\quad
q_n=\int Z_n=|Q|/N,\qquad 0\le Z_n\le4\ln2 .
$$
等式由变量代换精确成立。若 $B$ 含固定反例，则每个 $Q$ 中的点永远避开 1。此时
$$
\int Z_n G_{n+r}=O(n^{-1/6})\qquad(0\le r\le\tfrac12 n^{1/3}).
$$
确实每个 $l\le n^{1/3}/4$ 的乘积受 $|G_{n-l}-G_{n+r}|$ 控制，由 (1) 和二值性即可，其余几何尾可忽略。对任意剩余分量也有同样结论加 $o(1)$，误差对分量一致。由 [RimMatch.remote](../../External/RimMatch.lean) 避开固定低点的分量 $j(B)/N$ 可任意小，其余由 [RimAnchor.badAnchors](../../External/RimAnchor.lean) 对充分大图必含真实反例。

因此从 (1) 和 Cauchy–Schwarz 得到
$$
\boxed{\langle\Pi_n Z_n,\Pi_n A_{n+r}\rangle=-q_n g+o(1).}\tag{2}
$$
对最大剩余分量，前一笔记给出 $q_n\to D_s\rho_*$，故右端是 $-D_s\rho_*g+o(1)$。若无剩余分量令 $Q$ 为空。内积取实函数的圆积分。原始未中心化配对趋于零，中心化的负号就是扣除均值乘积，不能把它第二次从 $|Q|$ 里扣去。

## 3. 真实的上界改进与达到等号的障碍

取任何 $0\le C_n\le G_n$，可以只用一部分已认证点。记 $a_n=\int C_n$、$R_n=\|\Pi_n C_n\|_2^2$。由 $\int C_n G_n=a_n$ 和 (1)，
$$
a_n(1-\bar G_n)\le\sqrt{R_n\bar G_n(1-\bar G_n)}+O(n^{-1/8}).
$$
若 $\liminf a_n>0$，平方整理（$g=1$ 时直接成立）得
$$
d(E)\le 1-\limsup_n\frac{a_n^2}{a_n^2+R_n}.
$$
有限分式对只数 $C_n$ 的改进恰为 $a_n(\int C_n^2-a_n^2-R_n+a_n-\int C_n^2)/(a_n^2+R_n)$。即增益为 $a_n[a_n(1-a_n)-R_n]/(a_n^2+R_n)\ge0$。例如只取限时成功的偶数，因相邻标签几乎相同，其低频部分近似 $G_n/2$。严格地，壳内偶点掩码减半的原函数一致为 $O(1/N)$，对任意单位带限测试 $v$，先把 $G_n$ 替换为 $\bar G_n+\Pi_nG_n$，再对乘积与掩码分部积分，导数的 $L^1$ 范数为 $O(2^{n-\sqrt n/4})$。故 $a_n\to g/2,R_n\to g(1-g)/4$，该界恢复了全部 $g$。改进相对部分证书真实存在，但不超过真实收敛率。

特别地，完整限时证书给出
$$
\boxed{\sum_{k\in S_n}|\widehat A_n(k)|^2\to g(1-g).}\tag{3}
$$
若最小反例为 $m$，[Banthia 的 meet_above](https://github.com/anotb/collatz-density-local/blob/main/Level/Descent/Results.lean) 在门槛 1 给出 $1-g\ge 1/(2^{3746232315}\lfloor(3m+1)/2\rfloor)$。这也是 (3) 除以 $g$ 后必须达到的下界。这个外部定量结论仍未导入 Lean。(3) 由 (1) 直接推出，不依赖它。要独立证明 (3) 左端下极限为零，仍需在频带内部获得抵消。

## 4. 用已知收敛的两个分支作对照

普通轨道首次进入 $[1,5]$ 恰落 4 或 5 的两支 $F_4,F_5$ 互斥，而且两支都收敛。Banthia 的 first_landing 给出 $p_4,p_5>0$，另有零密度的首落 3 分支（起点为 3 的二倍幂倍数）。对两支分别使用 (1) 也成立。因为高于 5 时标签沿快捷步不变，所有用于合流的轨道在 $j\le n/2$ 步内不低于 $2^{n-j}$，可直接应用 [FuseUniform.finite](../../External/FuseUniform.lean) 与 [FuseWarm.wide](../../External/FuseWarm.lean) 的等时相遇界。跨尺度先走 $r$ 步的比较也始终在高处。限时首落与无限首落只差 $o(N)$，由 MinDensity.delayed。于是
$$
\langle\Pi_n F_{4,n+r},\Pi_n F_{5,n}\rangle\to-p_4p_5.
$$
这给出不依赖反例存在的对照。两支都能永久保持正质量，同时有严格负的跨尺度协方差。仅凭协方差符号无法推出其中一支消失。

[experiments/compensation_cross.py](../../experiments/compensation_cross.py) 以每段的精确积分公式和浮点数检查有限时钟下的 4、5 分支。小尺度未必接近渐近值。未在计算中假设任何反例存在。

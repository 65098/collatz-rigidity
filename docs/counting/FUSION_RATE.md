# 定量合流、早期时钟的限制和局部收敛比例

沿用[仿射族同步](FUSION_BOUND.md)的快捷映射 $T$。记 $G(y)$ 为轨道到达 1，$E$ 为正整数中不满足 $G$ 的点。下述常数来自证明，未作数值优化。所有上界均不假定存在反例。

## 同步失败的正确数量级

取正整数 $H$，令 $t=H^2$、$N=2^t$。令 $F_t(x)$ 计数 $x\le y<x+N$ 中满足 $T^t(y)\ne T^t(y+1)$ 的整数。[FuseSharp.both](../../External/FuseSharp.lean) 证明存在绝对常数 $K$，对全部 $H>0$ 和 $x\ge N$ 有
$$
\frac{2}{9H}\le \frac{F_t(x)}{N}\le\frac{K}{H}.
$$
[diverge](../../External/FuseSharp.lean) 因而证明 $\sum_{t\ge0}2^{-t} F_t(2^t)$ 发散。取平方时刻子级数已经足够。

[实际标签变化数](../../External/FuseShift.lean) 在任意 $[x,x+L)$ 中至多为 $K(L+2^{H^2})/H$。同一时刻未相遇的两个起点仍然可能都收敛。上面的下界不适用于标签变化数。在 [TurnSeries](../../External/TurnSeries.lean) 中若直接以该早期时钟的全部未合流数替换真实边界，所得上界不可和。要取得可和估计，必须继续排除那些早期分离但最终同色的起点，或改变所用的估计。

### 为什么能得到两侧界

* [FuseDelay](../../External/FuseDelay.lean) 利用 $v_2(3^h-1)\le3+v_2(h)$（$h>0$）和 $v_2(H!)\le H$ 估计奇步数差停留在同一层的时间代价。记 $D_i=3+v_2(i)$，这里 Lean 对 $i=0$ 取 $v_2(0)=0$。费用 $b_i=2+2D_i+2D_{i+2}$ 满足 $\sum_{i<H}b_i\le22H$。
* [FuseCharge](../../External/FuseCharge.lean) 在已有势函数 $HV$ 上加 $\sum_{i<H}\min(h,i+1)b_i+2d(h,c)$。离散二阶差分恰好支付跨层费用。有限小集合上的误差由 [FuseTime](../../External/FuseTime.lean) 的有限时段未吸收比例之和支付。由此得前 $H^2$ 步未吸收比例之和为 $O(H)$，利用单调性除以 $H^2$。常数中有限时段 $T_0$ 的存在由此前的定性收敛推出，未计算其大小。
* [FuseCubic](../../External/FuseCubic.lean) 取相邻两轨道的奇步数差绝对值 $d$，剩余时钟 $j$，使用 $\max(0,(L^2-3j)d-d^3)$。对相差 $2^i$ 的两个起点，第 $i+1$ 步的有符号差要么都不变，要么分别增加和减少 1。该函数的两支平均至少等于上一步的值。第一步差恒为 1。取 $L=3H$，在 $x\ge 2^t$ 的区间内，同终点迫使奇步数相等，得到下界。

## 平移范围扩展到起点规模的固定正次幂

令 $K_0=300000000+5000000T_0$。对 $h\le R$、$0\le c\le 2^{R^2}$，[FuseWarm.wide](../../External/FuseWarm.lean) 证明从仿射状态 $(h,c)$ 出发，在时刻 $H^2+50R^2$ 的未吸收分支比例至多
$$
(K_0+51+256R)/H .
$$
这里用额外的 $50R^2$ 步消化初始偏移。归一化平方根误差的条件均值至多为原值的 $49/50$ 加 1，奇步数差的二阶矩每步至多增加 1。

令 $B>0$，$R\ge K_0+51$，$N\ge 2^{(B^2+50)R^2}$。取任意非空集合
$$
A\subseteq\{0,\ldots,R\}\times\{0,\ldots,2^{R^2}\},\qquad
g_A(y)=\#\{(h,c)\in A:G(3^hy+c)\}.
$$
对 $q\ge1$ 记 $P=\{y\in[x,x+N):qg_A(y)<|A|\}$。[FuseLocal.upper](../../External/FuseLocal.lean) 给出
$$
\frac{\#(E\cap[x,x+N))}{N}\le\frac{|P|}{N}+\frac{514q}{B}.
$$
证明先逐个平移估计标签不同的个数，再对 $A$ 求和，最后除以 $|A|$。$A$ 可以随尺度变化，在同一计数区间内固定。该结论不保证整个大族同时合流。

### 存在反例时的两种窗口

1. [FuseBlocks.many](../../External/FuseBlocks.lean) 给出 $d>0$ 和 $R_0$。对每个 $q\ge1$ 和 $R\ge R_0$，取 $B=1028dq$，$N=2^{(B^2+50)R^2}$，$W=2^{R^2}=N^{1/(B^2+50)}$。则 $[N,2N)$ 中至少 $N/(2d)$ 个起点 $y$ 满足 $[y,y+W)$ 内收敛数少于 $W/q$。$d$ 可依赖反例密度下界，独立于 $q,R$。增大 $q$ 会缩小窗口指数。
2. [FuseChain.necessary](../../External/FuseChain.lean) 给出固定 $b,d>0$。对充分大的 $H$，取 $N=2^{H^2}$。至少 $N/(2d)$ 个起点 $y\in[N,2N)$ 满足 $[y,y+\lfloor H/b\rfloor]$ 中每个整数都是反例，并且这些轨道在第 $H^2$ 步全部相遇。这里按左端点计数，窗口可以重叠。

两条结论的长度和强度不同。第一条允许少数收敛数。第二条完全排除收敛数，但窗口仅有平方根对数长度。

## 如何用于终点倒数和

沿用 [FuseSieve](../../External/FuseSieve.lean) 的 $W_I$ 和三进层 $s$。各层可单独选非空 $A_s$，范围同上。在原来的有限筛选之后，进一步要求 $q$ 倍的已认证成员数严格小于 $|A_s|$。成员的认证高度可以依赖 $y,h,c$。令筛选后倒数和为 $Z$，以 [screened](../../External/FuseCover.lean) 的定义为准。

如果 $M\le k$、$k^2+k\le n$、$(B^2+50)R^2\le49n$，$R$ 达到上述阈值且旧同步族含 $(0,0)$，则对任意预选的两组认证预算，[FuseCover.upper](../../External/FuseCover.lean) 给出某个统一高度 $I\ge2$，满足
$$
W_I\le Z+\frac{1028q(2M+2)}{B}(k+1).
$$
该 $I$ 经有限稳定性取得，未给出有效上界。误差项可先选大 $B$ 压小，相应地需缩小允许的平移范围。

[FuseBlocks.sufficient](../../External/FuseBlocks.lean) 可直接用短区间的认证比例推出全体收敛。[FusePower.sufficient](../../External/FusePower.lean) 给出了只在筛选后终点上要求认证比例的另一条充分路线。两者都需要新的局部收敛下界。全局收敛正下密度本身不能排除大量短区间缺少收敛数。以上计算没有证明考拉兹猜想。

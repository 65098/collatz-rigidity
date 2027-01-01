# 由首次落点到更小终点的未认证计数

记 $T$ 为快捷映射，偶数除以二，奇数取 $(3x+1)/2$。$O_i(x)$ 数前 $i$ 步的奇步。$E$ 是正整数中从不到达 1 的集合。[Safe](../../Snapshot/HeightGain.lean) 表示有一段从起点到 1 的轨道，包含起点在内的每个值都不超过认证高度。所有参数是自然数。

## 新的上界

按下文构造固定的落点集合 $W\subset[2^{b-1},2^b]$。记
$$
L_H=\{z\in W:\neg\mathrm{Safe}(H,z)\},\qquad
R_J=\{z\in W:T^b z\le 2^{b-\lfloor b/8\rfloor+1},\
                 \neg\mathrm{Safe}(J,T^b z)\}.
$$
[FluxRemainder.rest](../../External/FluxRemainder.lean) 按 $z$ 去重。多个 $z$ 进入同一个 $y=T^b z$ 时，每个 $z$ 都要计入。

取任意正整数 $A$ 和 $H\ge2A\,2^b$。由 [upper](../../External/FluxRemainder.lean) 及以下两项有限计数，对于 $J\le H$ 有
$$
\frac{|L_H|}{2^b}\le \frac{|R_J|}{2^b}+\frac1A+\left(\frac{225}{226}\right)^b .
$$

* [FluxExcursion.maximal](../../External/FluxExcursion.lean) 在 $1\le z\le 2^b$ 中估计曾有 $3^{O_i(z)}\ge A\,2^i$ 的点，时间限于 $0\le i\le b$。按相差 $2^t$ 的两条分支配对，达到阈值后截停，例外点数乘 $A$ 至多 $2^b$。其余点的整个前缀都在高度 $2A\,2^b$ 内。
* [FluxDescent.tail](../../External/FluxDescent.lean) 对 $s=O_b(z)$ 求和 $5^s4^{b-s}$ 得 $9^b$。满足 $20s\ge11b$ 的点数乘 $113^b$ 至多 $225^b$。对其余点，down 给出上述更小终点阈值。

[scaled](../../External/FluxRemainder.lean) 直接证明 $b\ge225A$ 时 $A|L_H|\le A|R_H|+2\cdot2^b$。sufficient 中用认证高度的单调性换成 $R_J$。取 $A=16C+1$，可自由选择 $J$，再增大 $H$。reverse 还给出 $J\ge2$ 时 $R_J\subseteq L_J$。

**待证上界**　[FluxRemainder.Bound](../../External/FluxRemainder.lean) 要求
$$
\forall D,C,L\ \exists n,k,\quad L<k,\quad k^2+k\le n,\quad
\exists b\in[100n-2k,100n-k],\quad b\ge225(16C+1),\quad
\exists J,\quad 8C|R_J|<2^b.
$$
criterion 已证明它与全体正整数收敛等价。即使终点的取值范围指数缩小，仍需控制各个未认证终点的原像数。两个误差界本身推不出待证式。

## 固定集合 W 怎么选

沿用[短窗口](../clocks/SYRACUSE_WINDOW.md) 中的起点 origin 和首次落点集合 $S(n,H,k,b)$。下文 $k>0$，$k^2+k\le n$，$100n-2k\le b\le100n-k$。先在任意 $H$ 定义筛选，最后用 $H=0$ 固定 $W$。

1. 对 $0\le j\le\lfloor k/200\rfloor$，令 $h_j=100(n-j)-b$。[row](../../External/LandingFlux.lean) 取 $x\in\mathrm{origin}(n-j,H)$，要求 $2^{100j}x\in\mathrm{origin}(n,H)$，每个 $i\le20k$ 有 $|2O_i(x)-i|<\lfloor k/4\rfloor$，首次进入 $[0,2^b]$ 时的落点为 $z$，时间 $t\le19k$，$O_t(x)=s$，$8s\ge k$。记 $F_s(z)=\sum_j 2^{-h_j}|\mathrm{row}_{j,s,z}|$。
2. 保留 $z\in S$、$0\le s\le20k$ 且 $1\le D F_s(z)$、$F_s(z)\le D$ 的对。令 $r=(4CD+1)(\lfloor\sqrt{k}\rfloor+1)$。[busy](../../External/FluxPeak.lean) 还要求存在同一个 $j,t$，该行中恰在 $t$ 首落且每个 $i\le20k$ 有 $|2O_i(x)-i|<r$ 的起点数乘 $2D(2r+1)$ 至少为 $2^{h_j}$。
3. [selected](../../External/FluxSites.lean) 保留使 $4C$ 乘以合格 $s$ 的种数至少为 $20k+1$ 的落点。这些点不被 3 整除。$W=\mathrm{selected}(n,k,0,b,D,C)$。

## 为什么保留这些落点

[FluxFloor.necessary](../../External/FluxFloor.lean) 从反例正下密度推出存在固定正整数 $c$，对充分大的 $k$、所有允许的 $n,H,b$ 有
$$
(20k+1)2^b \le c\sum_{s=0}^{20k}\sum_{z\in S} F_s(z).
$$
[FluxPrice.point](../../External/FluxPrice.lean) 给出 $F_s(z)\le48\cdot3^s P_s(z\bmod3^s)$。利用三进分布混合，对 $m\ge1,\ D\ge96\cdot3^m$，[FluxTrim.upper](../../External/FluxTrim.lean) 给出同一双重和的上界
$$
(D^{-1}+192 C_{\rm mix}/m^6)(20k+1)2^b+D\,\#\{(s,z):z\in S,\ s\le20k,\ 1\le D F_s(z),\ F_s(z)\le D\}.
$$
[FluxLoss.budget](../../External/FluxLoss.lean) 给出偏差达到 $r$ 的总损失至多为 $(\lfloor k/200\rfloor+1)20k\,2^b/r^2$。余下的固定 $s,z$ 只允许 $|t-2s|\le r$，且每个 $t$ 至多对应一个非空的 $j$，见 [FluxClock](../../External/FluxClock.lean)。据此得到 [FluxGoal.necessary](../../External/FluxGoal.lean) 的逐层下界。

[FluxHeight.stable](../../External/FluxHeight.lean) 证明对真实反例 $z$，改变 $H$ 不影响入选。固定尺度后，selected 与 $L_H$ 在足够大的 $H$ 都稳定到 $W\cap E$。稳定高度未给出有效估计。$L_H$ 单调递减，证明中无须假设 selected 单调。

[FluxCertificate.lower](../../External/FluxCertificate.lean) 证明若 $E$ 非空，则存在 $D,C,L$，对所有上述允许的 $n,k,b$ 且 $k>L$、每个 $H$ 都有 $2^b\le4C|L_H|$。

**低高度障碍**　即使不假定存在反例，[FluxObstruction.denseLow](../../External/FluxObstruction.lean) 仍给出一组固定参数，使 $H<3^{49(n-k)}$ 时 selected 满足同样的正比例下界。[heightWall](../../External/FluxCertificate.lean) 对 $H<2^{b-1}$ 时的 $L_H$ 得到正比例下界。两条高度限制不同。仅靠首次落点的形状或低高度未认证无法证明目标。

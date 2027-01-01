# 跨深度原像计数与实际终点的倒数和

## 直接上界

沿用 [Flux 上界](../counting/FLUX_BOUNDS.md) 中的快捷映射 $T$、落点集 $W_b$、未认证集合 $L_{H,b}$ 与 $R_{J_b,b}$。这里 $R_{J_b,b}$ 仍按不同的 $z$ 计数，即便 $T^b z$ 相同也不会提前合并。

令 $k>0$、$k^2+k\le n\le2k^2$，深度集合 $B=[100n-2k,100n-k]\cap\mathbb N$。门槛 $D,C$ 用于选取 $W_b$。对正整数 $A,c$ 取 $225A\le k$，选取下文满足 Good 的 $M,Q,m$，要求 $M\le k$。各深度的小终点可以分别用高度 $J_b$ 认证，取 $H\ge 2A\,2^{100n-k}$ 且对所有 $b\in B$ 有 $H\ge J_b$。

[ResidueAverage.upper](../../External/ResidueAverage.lean) 证明至少一层 $b\in B$ 满足
$$
\frac{|L_{H,b}|}{2^b}\le \frac2A+\frac2{2^k}+\frac1{2c}
  +\frac{2\cdot3^m}{k+1}\,\mathcal H,\qquad
\mathcal H=\sum_{y\in Y}\frac1y .
$$
$Y$ 只含符合下述筛选条件的实际终点。每个整数 $y$ 在全部深度合并后最多计一次。对固定参数，右侧没有额外的随 $k$ 增长的原像重数因子。系数 $3^m$ 可能极大，改变 $c$ 后必须重新选择参数。

## 构造可核对的有限集合

令 $A_b=\{z\in R_{J_b,b}:z+2\cdot2^{b-k}\le2^b\}$，记 $O_b(z)$ 为前 $b$ 步奇步数。取
$$
S=[50n-(M+1)k,50n+Mk]\cap\mathbb N,\qquad
F_s(r)=\sum_{b\in B}\frac{\#\{z\in A_b:O_b(z)=s,\ T^b z\equiv r\pmod{3^s}\}}{2^b}.
$$
对每个 $s\in S$，取 $0\le r<3^s$ 中满足
$$
1\le Q\,3^s F_s(r),\qquad 3^s F_s(r)\le4\cdot3^m
$$
的代表元放入 $Y$。见 [ResidueClip.kept](../../External/ResidueClip.lean) 和 [ResidueImage.pool](../../External/ResidueImage.lean)。

* 对 $s=O_b(z)\ge2k$，把时钟分成 $b-k$ 和 $k$ 两段，前段至少有 $k$ 个奇步。[ResidueDecode.upper](../../External/ResidueDecode.lean) 证明 $2^b T^b z < 3^s(z+2\cdot2^{b-k})$。去掉顶部最多 $2\cdot2^{b-k}$ 个点后，结合 $z\ge2^{b-1}$ 得 $3^s/2\le T^b z<3^s$。在上述参数下每个 $s\in S$ 都满足 $s\ge2k$。
* 因此 $r=T^b z$，不同 $s$ 的区间互不相交。[exactValue 与 witness](../../External/ResidueImage.lean) 还保证对每个入选 $r$，至少一层 $b$ 有不低于 $2^b/(Q(k+1)3^s)$ 个对应原像，且该终点不超过 $2^{b-\lfloor b/8\rfloor+1}$，在 $J_b$ 内未认证。未认证仍然允许越过认证高度后收敛。

## 为何能消去原像重数的尺度损失

[ResidueLoad.price](../../External/ResidueLoad.lean) 对任意 $A_b\subset[1,2^b]$、任意有限深度集合证明 $F_s(r)\le2P_s(r)$。先用 $z\bmod 2^b$ 单射地计入二进余类，再用 [SyracuseOccupation.bound](../../External/SyracuseOccupation.lean) 一次控制所有深度的和。对固定 $s$ 的所有 $r$，[ResidueClip.excess](../../External/ResidueClip.lean) 给出
$$
F_s(r)\le 2\cdot3^{m-s}+2f_s(r),\quad f_s(r)\ge0,\quad
\sum_r f_s(r)\le \operatorname{err}(m)=C_{\rm mix}/m^6 .
$$
过低的质量合计至多 $1/Q$，过高时该项可由 $4f_s(r)$ 支付。中间项保留 $2\cdot 3^{m-s}$ 的主项。[ResidueBand.row](../../External/ResidueBand.lean) 以方差界给出单层奇步数超出 $S$ 的比例至多 $200/M^2$。利用 $|S|\le(2M+2)(k+1)$，记
$$
\epsilon=\frac{200}{M^2}+(2M+2)\left(\frac1Q+4\operatorname{err}(m)\right),\qquad
U=\sum_{b\in B}\frac{|A_b|}{2^b}.
$$
[cleanTotal](../../External/ResidueAverage.lean) 和 [reverse](../../External/ResidueReverse.lean) 合起来给出
$$
\frac{\mathcal H}{2Q}\le U\le(k+1)\epsilon+2\cdot3^m\mathcal H .
$$
[ResidueBudget.Good](../../External/ResidueBudget.lean) 要求 $M,Q,m$ 为正，$2c\epsilon\le1$。choose 证明取 $M=800c$、$Q=8c(2M+2)$ 后存在合适的 $m$，均独立于 $k,n,D,C,J$。最后取 $U$ 中比例最小的一层，加回顶部误差并应用 [FluxRemainder.scaled](../../External/FluxRemainder.lean)，即得开头的上界。

## 尚未证明的命题

[ResidueHarmonic.Bound](../../External/ResidueHarmonic.lean) 要求对所有自然数 $D,C,L$，存在 $M,Q,m$ 满足 $\mathrm{Good}(16C+1,M,Q,m)$，并存在
$$
k>L,\quad k\ge M,\quad k\ge225(16C+1),\quad
k^2+k\le n\le 2k^2,\quad J:\mathbb N\to\mathbb N
$$
使
$$
4(16C+1)\,3^m\,\mathcal H < k+1 .
$$
criterion 证明了等价性。在反向归约中假定全体收敛后才可用有限性选出让 $Y$ 为空的高度。单靠 $y\in[3^s/2,3^s)$ 只能得到每个 $s$ 的倒数和有界，允许合计与 $k$ 同阶，仍不足以给出要求的小常数。

# 全前缀约束给出的临界熵估计

12 月 29 日。[跨最低点统一估计](FLOOR_SPECTRUM.md)的纸笔加强。下面只使用本地切点与质量估计，另给出概率计数的证明。记
$$
 a=1/\log_2 3,\quad \alpha=H_2(a)=0.949955527\ldots,\quad
 \theta=\log(a/(1-a)),\quad R=2^\alpha .
$$
这里 H₂ 用二为底，未标底的 log 用自然底。对 h 壳 $[2^h,2^{h+1})$ 内的 z 写 $W_i=O(z,i)-ai$，其中 O 为快捷步的奇输入数。

## 一、短段走完后还要继续检查

对 [ShellFloor](../../External/ShellFloor.lean) 中的切点 z，快段到 y，且 $m(y)=y$。对每个 $i\le h$，
$$
 2^i\le 2\cdot 2^{\lceil i/L\rceil}3^{O(z,i)}. \tag{1}
$$
若快段未走完，直接用 [ShellSlope.bounded](../../External/ShellSlope.lean)。若提前到达，在到达时刻用同一界和仿射展开下界得 $z\le 2^{\lceil i/L\rceil}y$，且以后 $T^i z\ge y$。仿射展开给 $2^i T^i z\le 3^{O(z,i)}(z+2^i)\le 2z3^{O(z,i)}$，故 (1) 成立。若 z 本身是永久最低点，则无需宽度因子。因而所有前缀均有 $W_i\ge -A$，可取 $A=a(2+h/L)$，对最低点可取 $A=a$。

这一步已在 [ShellFloor.prefix 与 minimum](../../External/ShellFloorPrefix.lean) 中形式化。以下计数和临界指数仍是纸笔推导。

## 二、固定障碍下的计数

每个壳中长度 h 的奇偶词恰好各出现一次。给每位赋独立 Bernoulli(a) 分布，任一词的概率为 $R^{-h}\exp(\theta W_h)$。对 A≥0 有
$$
 \#\{\min_{i\le h}W_i\ge-A\}
 \ \ll\ R^h(1+h)^{-3/2}(1+A)e^{\theta A}. \tag{2}
$$

先证明中心步长为 Bernoulli(a)−a 或其相反数的游走从 x≥0 出发，n 步不低于零的概率 $p_n(x)\ll(1+x)/\sqrt{n+1}$。二项分布最大点概率由 Stirling 界至多 $C/\sqrt{n+1}$，任一长 u 的区间概率至多 $C(u+1)/\sqrt{n+1}$。停在首次为负或 n，均值仍为 x，因为每步是否执行由先前信息决定。越界超调至多 1，故存活者终值的未归一化期望至多 x+1。按终值是否超过 $\delta\sqrt n$ 分开，低终值部分先要求存活至中点，再用后半程反集中。于是
$$
 p_n(x)\le (1+x)/(\delta\sqrt n)
 + C'(\delta+n^{-1/2})p_{\lfloor n/2\rfloor}(x).
$$
取固定小 δ、大 n 使第二项系数小于 1/4，再归纳即得，有限小 n 统一增大常数。

将 h 步分为三个近等长独立段。按 $A+W_h\in[k,k+1)$ 分组，k 为非负整数。首段从 A 不越界，末段反向取负从 k+1 也必须不越界，概率分别至多 $C(A+1)/\sqrt h$ 和 $C(k+2)/\sqrt h$。给定首末段，中段总和须落在长 1 的区间，另付 $C/\sqrt h$。换回计数乘 $R^h e^{\theta(A-k)}$，求和得到 (2)。h<3 由常数覆盖。

## 三、两种结果

永久最低点集合 M 满足
$$
 \#(M\cap[2^h,2^{h+1}))\ll R^h(1+h)^{-3/2},\qquad
 \boxed{\sum_{b\in M} b^{-\alpha}<\infty}.
$$
这也适用于全类最小成员。这里能取到精确临界指数。

对切点取 $A=a(2+h/L)$，从 h=L 开始把 (2) 乘 $2^{-h}$ 求和。对足够大 L，$(R/2)e^{\theta a/L}$ 一致小于 1，故总和至多 $C(1+L)^{-3/2}(R/2)^L$。回到 [ShellFloorFirst.share](../../External/ShellFloorFirst.lean)，逆段费用是 $4\,\mathrm{NearMix.C}\,L^3$。沿用[密度推导](FLOOR_SPECTRUM.md)，对正元素全都至少为 $2^L$ 的完全不变集 P 得
$$
 \boxed{d(P)\ll (1+L)^{3/2}2^{-(1-\alpha)L}.}
$$
若最小反例为 m，则反例密度为 $O((1+\log m)^{3/2}m^{-(1-\alpha)})$。常数仍在，固定反例的 m 不能随观察规模增大。

合并支撑计数和尾质量，对 $0<p\le1$，第 h 壳的 $\sum c_G^t\lambda_G^p$ 为
$O((1+h)^{3p-3/2}2^{-(p-t-\alpha)h})$。所以 $p-t>\alpha$ 足够。不能由此声称 $\sum\lambda_G^\alpha$ 有限，因为逆段仍有三次幂费用。

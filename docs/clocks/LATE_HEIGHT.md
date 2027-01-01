# 移动晚期观察与单时刻高度

12 月 29 日。T 为快捷步，$\Pr_h$ 在 $[2^h,2^{h+1})$ 均匀取起点 x。$m(x)$ 是未来最低点，$\mathcal E$ 表示无重复轨道的起点集，只包含逃逸，不包括非平凡周期。$\delta=d(\mathcal E)$ 由不变集密度律存在。

## 1. 固定时钟与移动时钟

固定 N 的有限窗及后续 N 趋于无穷的极限见 [EventualLateLaw](../../External/EventualLateLaw.lean) 与 [EventualLateLimit](../../External/EventualLateLimit.lean)。第 2、3 节为纸笔研究。

令 $P_N=\{x:m(x)\ge N\}$，$L_N=\{x:\exists t,\ T^t x\in P_N\}$。固定 t，$P_N(T^t x)$ 和 $P_N(x)$ 只在 $x<2^t N$ 可能不同。对任何固定 N，
$$
 \lim_{t\to\infty}\lim_{h\to\infty}\Pr_h(m(T^t x)\ge N)=d(P_N).
$$
若 $t_h\ge5(h+1)$，则
$$
 \lim_{h\to\infty}\Pr_h(m(T^{t_h}x)\ge N)=d(L_N).
$$
因为 [MinDensity.joint](../../External/MinDensity.lean) 和 [EventualLate.uniform](../../External/EventualLate.lean) 保证典型 x 在 $4.82(h+1)$ 步内达到永久最低点。该点若低于 N，则只剩下有限多个固定轨道需要检查，能最终离开低区的轨道均有共同的最后离开期限。其余轨道反复访问低区，必然最终成环，因此把最低点观测改为 $t_h$ 到 $t_h+h$ 的有限窗仍然成立。这里 N 先固定，不能据此把 N 直接换成任意增长函数。

$L_N$ 恰为逃逸类和周期最小值不小于 N 的类之并。由全部类的质量和为 1，得 $d(L_N)\downarrow\delta$。而 $d(P_N)\to0$，故两种取极限的差在 N 增大时趋向逃逸密度。对 N=2，二者都等于反例集，差恒为零。

更精确地令 $c=2\ln2/\ln(4/3)$。若 $0\le t_h\le(c-\epsilon)h$，由 MinDrift.close，典型起点尚未首次达到永久最低点。故 m 的分布在全变差意义下与初始分布相同，允许任意移动门槛。晚期的 5 在纸笔上可换为 $c+\epsilon$。

## 2. 单个时刻的高度，门槛可移动

设 $t_h\ge(c+\epsilon)h$ 是预定时刻，$Y_h\to\infty$。若 $Y_h=o(\sqrt h)$，则用一号的首落日期反集中（工作区笔记 Q1_末段自选时钟的反集中与首穿正态界.md）作纸笔输入，可得
$$
 \boxed{\Pr_h(T^{t_h}x\ge Y_h)\longrightarrow\delta.} \tag{1}
$$
固定 B>1。除去 $m(x)\ge B$ 和不满足 ready 的起点，其余均在 $t_h-\Omega(h)$ 之前首次进入 $[1,B)$。若该落点最终入环，有限多个此类落点有统一的轨道上界，充分大 h 时不可能达到 $Y_h$。若落点 b 的后续轨道逃逸，则 $T^{t_h}x<Y_h$ 强制首落日期属于
$$
 D_b=\{t_h-i:i\ge0,\ T^i b<Y_h\}\cap\mathbb N.
$$
该名单只看落点和预定时刻，未读首落日期。无重复直接给 $|D_b|\le Y_h$，反集中估计给 $O((Y_h+\log h)/\sqrt h)$，对全部落点一起成立。先送 h 再送 B，由永久最低点尾界得 (1)。这不适用于看完整条轨道后为每个起点单独挑选观测日期。

还能放宽 Y 的增长率。对无重复轨道，将其中小于 $2^l$ 的所有正整数记为 A。把它们向前平移 l 步，像互异。像小于 $2^{l-1}$ 的至多为轨道在这个更小区间中的点数。对其余点，由 $T^l z\le 2\cdot 3^{O(z,l)}$ 得奇步数至少 $a(l-2)$，$a=\log_3 2$。用完整二进周期计数，二项尾与首项相差有界倍数，Stirling 界给 $O(2^{\alpha l}/\sqrt{1+l})$，$\alpha=H_2(a)$。逐壳递推仍是同一量级。因此 (1) 只需要
$$
 Y_h^\alpha/\sqrt{1+\log Y_h}=o(\sqrt h).
$$
特别 $Y_h=h^{1/(2\alpha)}$ 也可。这是对已有路径计数（工作区笔记 Q2_固定奇目标无折损首访与线性桶极限.md）保留二项局部因子的应用。

## 3. 不依赖首落反集中的版本

取任意 $w_h\to\infty$。若 $Y_h\to\infty$ 且 $Y_h^\alpha/\sqrt{1+\log Y_h}=o(w_h)$，则
$$
 \frac1{w_h}\sum_{i<w_h}\Pr_h(T^{t_h+i}x\ge Y_h)\to\delta.
$$
这里甚至允许对每个起点自行选择足够晚的起始时刻。逃逸轨道一生中低于门槛的总次数由上一段控制，最终入环的点仍按固定 B 处理。仅需 $Y_h=o(w_h)$ 时不必用二项尾，互异性就够了。

这几条极限都识别同一个量，尚缺独立的趋零上界。周期分量不计入 $\delta$，排除逃逸后仍须排除非平凡周期。


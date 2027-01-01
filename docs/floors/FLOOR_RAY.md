# 逐类出口和永久离开的速度

沿用 [FLOOR_FLOW](FLOOR_FLOW.md)。固定正整数 x，G 为其合流类。记
$$
 P_N=G\cap\{m\ge N\},\qquad B(N)=N\operatorname{net}(P_N)
 =\kappa N d(P_N)+N\sum_{b\in G,\ b<N\le m(Tb)}u(b).
$$
B(N) 与单个原子净输入不同。对数以 2 为底。[FloorRayExit](../../External/FloorRayExit.lean)、[FloorRayBudget](../../External/FloorRayBudget.lean)、[FloorRayTest](../../External/FloorRayTest.lean) 给出
$$
 x\text{ 最终周期}\iff \exists N>2x+1,\ B(N)<\eta
 \iff B(N)\to0 .
$$
无重复时最后一次低于 N 的点 b 是三进单位，$u(b)\ge\eta/b$。周期时大 N 上集合为空。net 用到无限集合，尚无有限计算证书。周期可为任意周期。

## 分块后的速度代价（纸笔）

假定轨道无重复。取 $2^j>2x+1$，记 $t_j$ 为最后一次低于 $2^j$ 的快捷时刻，$b_j=T^{t_j}x$，$s_j$ 为此前的奇步数。由出口位置 $(2^{j+1}-1)/3\le b_j<2^j$。故 $b_j$ 为奇单位，$t_j$ 严格递增且 $S^{s_j-s_l}b_l=b_j$（$l\le j$）。若 $s_j-s_l\le d_j=\lfloor(\log b_j)/4\rfloor+2$，由 [UnitUniform.triangle](../../External/UnitUniform.lean) 和 [FloorRaySpeed](../../External/FloorRaySpeed.lean) 给
$$
 B(2^j)\ge A_j:=2^j u(b_j)\ge 2^j\eta/b_l>\eta\,2^{j-l}. \tag{1}
$$
若同一个 b 有多个祖先，(1) 仅取一个祖先。

令 $L=\lceil H/2\rceil$ 足够大，$r=H-L+1$，$w=\lfloor H/8\rfloor$。按 $\lfloor(s_j-s_L)/w\rfloor$ 对 $L\le j\le H$ 分组，组数 $K\le 1+(s_H-s_L)/w$。同组最小下标 l 到 j 的奇步数小于 w，且 $w\le d_j$。故大小为 n 的组付出至少 $n(n-1)/2$ 的对数代价。柯西不等式给
$$
 \boxed{\left(1+\frac2r\sum_{j=L}^H\log(A_j/\eta)\right)
 \left(1+\frac{s_H-s_L}{w}\right)\ge r.} \tag{2}
$$
同理可只取区间内任意非空子集，把 r 换成子集大小并限制求和，第二因子不变。

* 若正比例的层满足 $B(2^j)=O(1)$，则 $t_H-t_L\ge s_H-s_L\gg H^2$。只要求这些层上 $B(2^j)\le H^C$ 时仍得 $\gg H^2/\log H$。
* 若 $t_H-t_L=O(H)$，则某个固定正比例的层满足 $2^j u(b_j)\ge 2^{cH}$。确实组数有界，最大一组的后半段即够。这个推论约束永久离开，不能换成最大高度的首次到达。
* 仅有 $d(P_N)$ 的上界不足以代替出口上界。现有条件仍允许以二次或更长时钟缓慢离开，也没有证明低代价层占正比例。

## 逐根保底的简化（纸笔，部分 Lean）

取永久最低点 b 为奇三进单位。[FloorGoodCylinder](../../External/FloorGoodCylinder.lean) 与 [FloorGoodParent](../../External/FloorGoodParent.lean) 给固定常数 C,I 和直接奇父 y，使 $(b+4)2^{500}<y\le Cb$ 且每个 $i\ge I$ 有
$$
 \sum_{w\ {\rm legal,\ good}(500,i)}
 3^i 2^{-\sum w}\rho_k(z_w)\ge 1/4,\qquad
 k=\lfloor i/32\rfloor,\quad z_w=\operatorname{endpoint}(y,w).
$$
由 [FloorGoodHeight](../../External/FloorGoodHeight.lean)，每个前缀端点均超过 b，且 $z_w>3^{\lfloor i/8\rfloor} b$。任何 k 步奇前驱及其途中奇点仍超过 b，因为 S 每次至多放大两倍。故这些奇来源首达 b 恰在 $1+i+k$，偶数中间点也不低于下一奇数。这个论证绕开了对末段使用 1.9 斜率的要求，不能用于必须保持该斜率的其他切点。

令 $m=4i+500$，取 $y<2^i$。好词总指数至多 $2.1i+500$，故 $z_w<2^m$。由 [HarmonicLowerRow](../../External/HarmonicLowerRow.lean) 的截断论证，每个 z 的 k 步奇前驱在 $2^{11m}$ 以下的倒数和至少为 $(\rho_k(z)-2^{-m})/z$。乘子 $3^i2^{-\sum w}/y\le1/z_w$，对非负部分使用此式，且全部好词乘子之和至多 $3^i/y$。于是合计至少 $(1/4-3^i2^{-m})/y\ge1/(8y)$。同长度合法词可由 z 的真实正向指数恢复，故各父集不重叠。不同 i 的首达时刻严格递增，亦无重算。

对 $i\in[\lceil n/2\rceil,n]$ 累加，在 $2^{11(4n+500)}$ 以下得到至少 $n/(16Cb)$ 的倒数和，条件为 $\lceil n/2\rceil\ge I$ 且 $Cb<2^{\lceil n/2\rceil}$。固定 b，利用已有最低点自然密度存在，沿此子列除以自然对数即得 $\mu_b\ge 1/(704\,C\ln 2\, b)$。这一步不推出每个短区间中的统一人数保证。见二号的另一路线（工作区笔记 Q2_固定柱简化与每个有限远壳的逐根下界.md）。

## 公开覆盖和缺口

[Plasma 的最低点估计](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L2179-L2206) 控制所有类合计的高区密度，也明确指出无法排除固定最低点。它没有直接给出 (2) 的出口上界。(2) 只需逐点传播和分组，未主张优先权。另见首次行短桥（工作区笔记 Q2_Plasma首次行的短桥与非单位反例.md）和全表截断代价（工作区笔记 Q3_FAIR_TABLE.md）。要用本页排除逃逸，还需独立证明低代价与快速末次离开在同一高度范围内同时成立，或直接证明单门槛严格上界。非平凡周期需要其他论证。

**形式化边界**　[FloorGoodInjective](../../External/FloorGoodInjective.lean) 与 [FloorGoodMass](../../External/FloorGoodMass.lean) 已证明固定深度的端点单射、有限倒数和、到达及此前始终高于 b。[FloorGoodForest](../../External/FloorGoodForest.lean)、[FloorGoodLimit](../../External/FloorGoodLimit.lean)、[FloorGoodDensity](../../External/FloorGoodDensity.lean) 已将跨深度累加和自然密度极限形式化。Lean 取 $n\le i<2n$ 和 $m=8n+500$，逐壳估计得到 $1/(704Cb)$，未追求纸笔的额外因子。逐根保底亦见 Long I 定理 4.1 证明。另见三号的跨时钟运输（工作区笔记 Q3_PHASE_TRANSPORT.md），相位一致不足以证明真实合流。

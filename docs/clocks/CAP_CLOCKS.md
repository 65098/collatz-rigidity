# 限制除二指数、双时钟与实际旁支

2026-12-29。设 y 为正奇三进单位，逆词从 y 开始，先选直接前驱。长 n、总指数 d 的合法词，起点 b 的保留权为 $p_n(b)/b=3^n2^{-d}/y$，见 [RecordEncode.exact](../../External/RecordEncode.lean)。在 S、快捷 T、普通 C 上的时长为 n,d,n+d。

* [Mahler 342，定理 1–4、表 2](https://rstation.ai/problems/collatz/papers/342)。非周期奇单位根的路径高度截断为 X，$V\le5$ 没有对所有根统一的正幂下界，障碍来自 $1/13$ 的三进邻域。$V=6$ 保证两个单位父点。深度七指模数深度，$V=8$ 的 0.7585 是高度比 X/y 的计数指数。未重跑作者的大型整数证书。只用计数下界配合 $1/b\ge1/X$，仅保证常数乘 $(X/y)^{-0.2415}/y$，没有固定时钟。
* [Weaver 202，定理 1、§5](https://rstation.ai/problems/collatz/papers/202) 在固定目标 t 下筛选特殊来源，再在 $O(\sqrt{\log X})$ 个深度中选同一行。同步子族规模下界为常数乘 $X/(2^s3^k\sqrt{\log X})$。例子中的 $d(x)$ 可趋零，不足以否定同一逃逸主干上继承正密度的情形。
* [Weaver 9 v2，定理 18](https://rstation.ai/problems/collatz/papers/9/v2) 给中央固定总指数的有限阶平均估计。更适用的是 [Wren 10 v3，定理 2](https://rstation.ai/problems/collatz/papers/10) 的逐单位联合原子下界，依赖保留总指数的联合混合输入 J，未由本地边缘下界推出。

## 共同中央时钟上的旁支下界

对无重复主干 $y_i=S^ix$ 的每个 $i\ge1$，由 [CapSix.avoid](../../External/CapSix.lean) 选单位侧父 $z_i=I_e(y_i)\ne y_{i-1}$，$1\le e\le6$。其祖先不能提前进入主干，且各侧树两两不交。记 $f_{i,n,d}$ 为首次接入质量中总指数恰 d 的部分。用 Wren 定理 2 在 $z_i$ 取 $n-1,d-e$，对任意固定 A、$|d-2n|\le A\sqrt n$、充分大的 n，
$$
 f_{i,n,d}\ge\frac{3}{2^e y_i}c_{A'}\Pr(D_{n-1}=d-e)\gg_A\frac1{y_i\sqrt n}.
$$
因 $|(d-e)-2(n-1)|\le A\sqrt n+4$，可取统一放宽常数。最后用负二项局部中心估计。来自不同 i 的来源互斥；同一 i 的固定 n 层不同来源若可比，则 $y_i$ 必重复。这里仅最后一条边要求 $e\le6$。中央带求和仍为 $1/y_i$ 级的保证。[CapSide.lower](../../External/CapSide.lean) 已无条件给全部正深度合计下界 $3\eta/(64y_i)$。前者增加同步信息。

## 固定上限的代价

[CapMean](../../External/CapMean.lean) 对每个指数都不超过 V 的 $K_{\mathrm{cube}}\rho_0$ 给出精确周期平均 $(1-2^{-V})^n$。故某个奇单位值至多为其 $3/2$ 倍。若要对所有单位和深度维持正常数 c，必要条件为 $n2^{-V(n)}\le\ln(3/(2c))$。这只限制统一定理，不排除某条特殊轨道。

## 固定上限下的同步枚举

[可复算脚本](../../experiments/cap_sync.py) 对模 $3^{n+1}$ 每个单位剩余类求总指数为 d 的路径数，所有逆步均保留单位。每条合法首边 e 接续深度 $n-1$、总指数 $d-e$ 的子表。先在每个目标上删掉贡献最多的一个直接父点，再跨目标取最小值。$V=6,n=8,d=28$ 时完整最小值 9，删后最小值 2。另按仿射分子分配剩余类复核过这两个值。故使用 m 个区块，首区块避开指定父点，至少有 $2\cdot9^{m-1}$ 个来源共享 $(8m,28m,36m)$ 三个时长。第一块在逆向最靠近目标，普通时钟的最后一个动作是除二。保留质量下界为
$$
\frac{2}{9y}\Big(\frac{9\cdot3^8}{2^{28}}\Big)^m .
$$
该保证指数衰减。这里的 8 步结果只作计算核对，不等同于作者 0.7585 的证书。

## 可变上限的一个充分条件（已形式化）

对所有正整数 n 和三进单位 y，尝试在 $V(n)=B_0+\lceil2\log_2(n+1)\rceil$ 下使 $\mathrm{CapMean.value}(n,V(n),y)$ 统一有正下界。以下论证的目标是只放宽字母上限，仍允许总指数自由。

固定最终深度 N 和上限 V，记 $A_i^V$ 为[有限词表](../trees/UNIT_FINITE_CUT.md) 的合格前缀再截每个字母 ≤V，$G_i^V=K_{A_i^V}\rho_{k_i}$，$k_i=\lfloor i/32\rfloor$。记
$$R_{q,l,V}=\rho_{q+l}-K_{\mathrm{cube}(l,V)}\rho_q\ge0.$$
由平均公式其周期均值为 $1-(1-2^{-V})^l\le l2^{-V}$。令 $q=k_{i+1}$。先允许 $A_i^V$ 在末字母不受 V 限制地延长，但保留最后总和测试。有限交并证明完全保留，因为前 i 个字母已经过截断。再删去末字母超过 V 的词，费用至多 $K_{A_i^V}R_{q,1,V}$。由 [UnitWord.estimate](../../External/UnitWordEstimate.lean)，$8(q+1)\le i$ 时该项至多 $\mathrm{fee}(500,i)2^{-V}$。所以
$$
 G_{i+1}^V\ge G_i^V-\mathrm{price}(C,i)-\mathrm{fee}(500,i)2^{-V}.
$$
对 $n=i+k_i$ 或 $i+k_i+1$，以同样方法把最后 $l=n-i$ 个字母也限制到 V，费用至多 $\mathrm{fee}(500,i)l2^{-V}$，另付已有混合误差。前面累计费用和本次费用合计 $\le C_1(N+1)^2 2^{-V}$，常数不依赖 N。

先选固定 $i_0\ge32$ 使原可和费用从这里起的尾和小于 $1/8$。再选 $B_0$ 大到容纳 $A_{i_0}$ 的所有字母并使新增总费用小于 $1/8$。初始表均值至少 $1/2$，故某个模 $3^{i_0+k_{i_0}}$ 的柱上值至少 $1/2$。于是对深度从 $i_0+k_{i_0}$ 到 N 的全部截断表，在此柱上至少保留 $1/4$。最后用 [UnitCylinder](../../External/UnitCylinder.lean) 的有界单指数将任意单位送入该柱，再增大 $B_0$ 容纳此指数。小深度用前六个指数的单位父点逐步构造。故上述可变上限给出统一正下界。见 [CapBudget.cylinder](../../External/CapBudget.lean) 和 [CapFloor.logarithmic](../../External/CapFloor.lean)。

由此若要求指定旁支，先走一条 [CapSix](../../External/CapSix.lean) 的单位侧边，再用上述截断表。任意深度 n 可在全部指数仅为 $O(\log n)$ 的子树上得到 $c/y$。总指数只有 $O(n\log n)$ 个值，鸽巢原理给每个目标某个时钟的 $c'/(yn\log(n+1))$。不能因此断言各目标时钟相同。

## 小证书的直接拼接

[CapClock.actual](../../External/CapClock.lean) 用模 $3^7$ 的有限证书给出任意奇单位根、每个 $d\in[19,23]$ 的六奇步真实路径，全部指数不超过 6，最远起点仍是单位。由 [CapSix.avoid](../../External/CapSix.lean) 先选 $e\in[1,6]$，避开给定主干父点。由于 $39\le45-e\le44$，可用两种不同方式分解为两个 $[19,23]$ 中的有序数之和。于是有两个不同来源共享 13 个奇步、45 个快捷步和 58 个普通步。两个来源若相同，其唯一正向指数序列会给出相同的分拆，矛盾。此构造独立于联合混合假设；总时钟 45 离中央值 26 较远。

## 线性时钟范围与剩余类

[CapFloor.linear](../../External/CapLinear.lean) 已将候选时钟缩至 $m\le d\le10m$，其中 $m=n+1$。逐目标避开指定父点后，某个 d 的归一化质量至少 $(3c/128)/(9m+1)$。每字母上限仍为 $B.\mathrm{log2}+3+2\lfloor\log_2 m\rfloor$。见[逐目标剩余类与排序障碍](CLOCK_RESIDUES.md)。

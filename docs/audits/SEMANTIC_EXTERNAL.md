# External 中间定理的语义抽查

本轮核对轨道和逆树、三进权重、有限 Walsh 谱、净流和合流分量。抽查下文点名的定义和定理，重点是前提能否满足、自然数截断以及有限量是否等于所声称的数学对象。终点、密度和窗口的最终判据另审。本报告没有逐一复核全部 External 定理，也没有从有限样本推断极限。

在下列范围内未发现必须修改 Lean 定理的错误。两处最容易过度解释的地方是**永久出口的存在**和**从单射轨道推到所有反例**。

## 可重复的证据

在工程根目录完成 External 构建后运行

```sh
python3 scripts/audit_intermediate_semantics.py
```

使用自备 Lean 时可将 `DENSITY_LEAN_BIN` 指向含有 lean 的目录。脚本读取已编译的 bridge，在标准输入运行 Lean 4.30.0-rc2 并将警告视作错误。Python 仅使用标准库、整数和精确分数。本次实测输出为

```text
inverse roots/min/max/total 100 14 27 2063
charges +/-/0 47 69 141
binary labels 278
```

Lean 独立证明了下列四条，`#print axioms` 均只出现标准公理的子集。

| 脚本中定理 | 结论 | 依据 |
| --- | --- | --- |
| exit_bad | 永久出口 y 必为正且不收敛 | EventualFloorFlow.location、WordCover.reach、FloorAtomTail.min_le |
| good_bad | good b 且 b>1 蕴含 b 不收敛 | 在命中 1 的时钟应用永久下界 |
| one_good | good 1 | 所有正起点的快捷步保持正性 |
| zero_clock | 对任何实数 e，PeriodTail.small 0 e 均为假 | 取空集，严格不等号会要求 0<0 |

另有三个 Lean 实例通过，分别为 3 不是门槛 4 的永久出口、奇步 S(1)=1 和 EventualMinimum.mass 1>0。Python 的独立模型与 Lean 定义逐项对照，尚未在 Lean 内证明该 Python 实现的普遍正确性。

## 轨道、分量与空真

* [FloorCanonical](../../External/FloorCanonical.lean) 的 least 是整个合流类的最小正代表。[FloorAtomTail](../../External/FloorAtomTail.lean) 的 minimum 只看本起点的前向轨道。有限 label 搜索 1 到 h，两边均在限时内且允许异时相交，无候选返回 0。不能从标签 0 推出该类没有正代表。
* [EventualFloorFlow](../../External/EventualFloorFlow.lean) 的 exit N y 要求 y<N 且 T(y) 开始的**全部未来**都至少为 N。由 location 得 y 为奇数，因此 N≥2。若 y 收敛，T(y) 也将命中 1，矛盾。譬如 3→5→8→4→2→1，前面 5、8、4 都在门槛上，仍不构成出口。若猜想成立，所有满足出口要求的有限名单都为空。[FloorCriticalLimit](../../External/FloorCriticalLimit.lean) 的上界允许这种情形，它没有证明存在非空出口。
* [FloorGoodDensity](../../External/FloorGoodDensity.lean) 的 classify 给出永久最低点原子质量严格为正当且仅当 good。good 要求奇数、非 3 倍数且永不下降到自己以下。1 已满足，任何大于 1 的实例则需要反例。witness 在 run x 全局单射且 N>x 时才给出同类的壳内见证。若有任意重复，zero 给出的则是同类壳和最终为零。非平凡环也属于后者。
* [FloorBranchCycle](../../External/FloorBranchCycle.lean) 的 bound 需要正的首次返回长度 j，因此在 1 到 j 上各点不同，求和只计一圈。S(1)=1、j=1 是非空实例。[FloorBranchFinite](../../External/FloorBranchFinite.lean) 只要求该区间单射。全局单射版本不能直接用于周期轨道。
* [PeriodMean](../../External/PeriodMean.lean) 的 linear 给每个固定奇三进单位一个可依赖起点的正下界，作用于时钟前缀总和。obstruction 再要求快捷轨道单射。[PeriodTail.small](../../External/PeriodTail.lean) 控制一个周期内**任意至多 n 项**的和。sparse 对每个正误差只要求任意晚出现合格时钟，所以 n=0 的失败不构成反例。sufficient 还明确需要 PeriodScan.cycles。

## 逆树及乘积碰撞

[TreeSidon.actual](../../External/TreeSidon.lean) 在同一 y 下允许不同奇步深度 r≤d 与不同总除二指数 e≤h。取 A=(3/2)^d，两个严格条件分别为 4·3^(2d)·A<y 和 2^h·A²<y。它只约束奇且非 3 倍数的祖先。若用 [TreeSidonHeight](../../External/TreeSidonHeight.lean) 的高度版本，第二个条件改为 2·3^d·X·A²<y²，另要求 x≤X。

脚本取 d=3、h=12，遍历 [100001,100301) 内的全部奇三进单位 y。沿 x=(2^a y−1)/3 的合法正指数反查，逐边用 3x+1 的精确二进赋值核对。中间点若为 3 倍数就不会再有奇父点。每个样本检查

```text
b = 2^e y − 3^r x
0 ≤ 2^r b ≤ 2^e (3^r − 2^r)
```

每棵树单独检查所有无序乘积，含平方。100 棵树各有 14 至 27 个不同祖先，合计 2063 个，未出现非平凡乘积相等。没有跨树合并。

[TreeSidonEnergy.bound](../../External/TreeSidonEnergy.lean) 允许截断 X 之外发生碰撞，需要额外给出尾部单点权重上界 δ。取集合 {1,5,7,25}、X=7、权重 1/x、δ=1/25，低部满足 Sidon，完整集合有 1·25=5²，非平凡有序能量恰为 4/625。脚本同时核对它不超过 4δ(∑w)³。这个例子排除了直接把局部 Sidon 解读为全体能量为零。

## 三进概率、时钟与权重

[PeriodMoment](../../External/PeriodMoment.lean) 使用 1 至 2·3^n−1 的奇数作代表，每个模 3^n 类恰一次。v(n,y)=ρ(n,y)/y 的分母仍用原代表。脚本从 ρ₀=1 出发，对模 3^n 的 y 以 m=2·3^(n−1) 为指数周期，累加所有 1≤a≤m 且 2^a y≡1 mod 3 的项

```text
3 · 2^(m−a) · ρ_(n−1)((2^a y−1)/3) / (2^m−1)
```

分母已合并无限几何尾。逐类检查深度 1 至 5 的总质量 3^n、正支撑恰为非 3 倍数，以及 [PeriodAtom.step](../../External/PeriodAtom.lean) 的二倍递推。首层按剩余类 0,1,2 得 0,1,2，按奇数代表 1,3,5 算出平方和 29/25。故 [UnitUniform.compare](../../External/UnitUniform.lean) 要求起始深度至少 1 有实质作用，若从深度 0 比到 1，y=3 会把正值送到零。

[FloorTransferHigh.translate](../../External/FloorTransferHigh.lean) 将奇 z 改为 4z+1。脚本检查 1 至 999 的全部奇数及 d=1 至 12，共 6000 次，下一奇点及其后轨道相同，且 weight(z,d)/z 等于 4·weight(4z+1,d)/(4z+1)。d=0 时每个样本都不等，此时空积为 1。

## Walsh 谱的归一化

[FloorBits](../../External/FloorBits.lean) 的 B 用两个子余类的均值差，平方后除以 4·2^r。[FloorWalshBand.band_bit](../../External/FloorWalshBand.lean) 在 0≤r<h、A 包含于壳 [2^h,2^(h+1)) 时等同于频段 [2^r,2^(r+1)) 的系数平方和。脚本对 h=0,1,2,3 的全部 278 种二值标签，以二进点积符号独立计算未归一化 Walsh 变换，检查频段平方和等于 2^r 倍子余类计数差平方和，以及所有非零频率平方和等于 |A|(2^h−|A|)。h=0 无非零频段。r≥h 时自然数减法会截为 0，不能延伸上述频段等式。

[FloorTopLaw.Law](../../External/FloorTopLaw.lean) 还要求固定 d 的各块均值趋于 p、异块乘积均值趋于 p²。取两半都复制相同的奇偶标签，h≥2 时两块均值都是 1/2，乘积均值却为 1/2。故单块均值不能替代联合条件。

## 净流与跨门槛传递

[NetCharge](../../External/NetCharge.lean) 的 charge 是所有直接父点的 StreamEdge.mass 之和减自身质量。脚本按 floor(log₂ x / 4)+2 取正点深度，零点质量按 Lean 实数除零规则取 0。在 0 至 256 的 257 项中正、负、零各为 47、69、141。前缀上限 1、2、4、16、256、257 逐一核对 account 与直接源点求和一致。不能按非负项任意舍去抵消项。EventualFloorFlow.correctedOn 对不变类和永久高区取交后还要从净流中减去该类的出口质量。

[FloorTransferBand.dyadic](../../External/FloorTransferBand.lean) 使用 1≤j≤k 和时钟 (j−1)/4+2（自然数整除），高区差为 D(2^j,x)−D(2^k,x)，顺序由高区包含关系决定。[FloorTransfer.growth](../../External/FloorTransfer.lean) 右侧仍含 2^(k−j)，没有得到收缩。[FloorCriticalExit.bound](../../External/FloorCriticalExit.lean) 要求 L≥65、t≥1、2^q L≤t+L 以及 (3/2)^t(2/3)^q 2^L<N/2，故 cost(L−1) 的输入至少为 64。数值前提可同时满足，例如 L=65、t=65、q=1、N=2^105。该数值例没有构造出口。[FloorCriticalLimit.limit](../../External/FloorCriticalLimit.lean) 控制未放大的 v 之和，乘以 N 后趋零需要额外速率。

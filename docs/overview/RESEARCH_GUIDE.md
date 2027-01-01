# Collatz Research · 考拉兹形式化研究

核心 Lean 4.30.0-rc2 / Std · 外部密度接入 Lean 4.30.0-rc2 / Mathlib · Research in progress. This project does not prove the Collatz conjecture.

本仓库收录有限算术证明、等价归约和条件定理。考拉兹猜想仍是开放目标。证明某个判据等价于猜想，不代表该判据的前提已经得到证明。

## 当前主目标

**共同目标**　证明反例集合下密度为零。[DensityTargets.ZeroLower](../../External/DensityTargets.lean) 要求对任意自然数 C、L，存在 N > L，使 C × badPrefix(N) < N。计数范围是 1 ≤ x < N。由[外部密度桥](../../External/Density.lean)，只要存在一个正整数反例，上式就会对某个 C 和所有充分大的 N 失败。

| 分工 | 仍需无条件证明的估计 | 接口 |
| --- | --- | --- |
| 一号 | 剩余边界 rest 的逐壳归一化质量可和 | [fromBoundary](../../External/DensityTargets.lean) |
| 二号 | 未认证终点加权支持量除以 3^d 后下极限为零 | [fromSupport](../../External/DensityTargets.lean) |
| 三号 | 任意晚的时刻仍能找到通过固定预算测试的窗口 | [fromWindow](../../External/DensityTargets.lean) |

任一路成立都足够。[DensityWindowTrim.fromReject](../../External/DensityWindowTrim.lean) 允许第三路扣除第一路已经证明可和的 reject 集合，并只计算前 H 层。H 和起始时刻 T 都须任意大，二者无需保持固定比例。扣除后剩余质量的一致上界仍待证明。

[CollatzGoal.FinalBound](../../External/FinalGoal.lean) 是待证命题。寻找一个固定自然数 C，使得任意下限 H 之后都有 T ≥ H 和窗口长度 L，让 `GuardArmMeter.pass C T L` 返回真。[GuardArmMeter.finite](../../External/GuardArmMeter.lean) 已证明它与全体正整数收敛等价。`convergence_of_finalBound` 仍需显式传入该命题的证明。

**已排除的旧上界**　[DensityFloor.square_obstruction](../../External/DensityFloor.lean) 已否定旧平方窗口条件。固定 c = 4，深度区间 [n², 2n²] 共用高度 2·2^(n²) 会把后段的中心终点全部判成未认证。对 n ≥ 16，甚至未扣边缘项的区间判据 target 也无法成立。此结论只针对该放缩。

[DensityRange.avg](../../External/DensityRange.lean) 允许自由选取认证高度 H，按奇步数 s 截断可达深度。[DensityDescent.small](../../External/DensityDescent.lean) 和 [DensityFast.absorb](../../External/DensityFast.lean) 已消化未及时下降的终点。[DensityFast.sufficient](../../External/DensityFast.lean) 还需要对每个 c 和任意大的 n 找到一个共用的 H，使快速下降但未认证的终点加权总量除以 3^(2n²) 后至多为 n/(2D(c))，其中 c = 0 时原整数条件自动成立。

[DensityLanding.normalized](../../External/DensityLanding.lean) 给出逐层估计。令 N = ⌊log₂(3^(s+1))⌋+1，T = 5N+1。若 stop(N) ≤ b ≤ s，H ≥ 2^(6N)，2T ≤ 2^(b−1)，则快速下降但未认证的终点数除以 3^s 至多为 48T² 乘以 [2^(b−1),2^b] 中未认证整数的个数再除以 2^b。固定落点和时间时，奇步数至多取两个相邻值。该估计保留了二次损失，尚未推出所需总量上界。

**多高度平均与实际落点计数**　[LandingBudget.budget](../../External/LandingBudget.lean) 证明每个起点在所有高度上的累计误差至多为 2T。取 T = 5N+1。对 s ≥ 2^40，在 b 从 ⌊s/2⌋ 到 s 的范围内，至少一半高度的误差不超过 88。若 H ≥ 2^(6N)，[LandingLinear.linear](../../External/LandingLinear.lean) 把上述单层估计的二次时间损失降为对多层均值的一次时间损失，右端为 46552 倍各层未认证比例之和。

[LandingSupport.control](../../External/LandingSupport.lean) 进一步只计低误差起点实际产生的首次落点与时间对 (z,t)。每个 b 内去重后除以 2^b，再对 b 取均值。快速下降且未认证的终点数除以 3^s 至多为该均值的 2116 倍。时间重数仍包含在联合计数内。[LandingTotal.sufficient](../../External/LandingTotal.lean) 要求对每个 c 存在任意大的 n 和足够大的统一 H，使指定中心层上这些均值之和乘以 4232 D(c) 后不超过 n。该不等式仍待证明。

**首次落地时间的集中界**　仍取 s ≥ 2^40、H ≥ 2^(6N) 和上述高度范围。排除 [blocked](../../External/PortResidualMask.lean) 后，[分段偏差界](../../External/LandingDeviation.lean) 反复利用首次进入更小区间时的奇步偏差。[LandingSpan.bounded](../../External/LandingSpan.lean) 把同层、同一高度的首次落地时间限制在一个共同区间内，即使落点不同也适用。区间所含整数个数至多 R(s) = 10⌈25√(2N log(level N))⌉ + 50。[LandingRate.rate](../../External/LandingRate.lean) 已证 R(s) ≤ 3000√(s log s)，这里 log 是自然对数。

[LandingConcentration.normalized](../../External/LandingConcentration.lean) 中，U 是只对未被排除、误差不超过 88 的快速下降终点计数时，实际首次落点去重后除以 2^b 再对 b 取平均的量。归一化快速下降终点数至多为 12/(s+1)^4 + 2116 R(s) U。[LandingRefined](../../External/LandingRefined.lean) 逐层取 R(s) U 与原落点时间对均值中的较小值。求和后额外误差至多 36/(n+1)^2。为吸收误差，新的充分条件用 8464 D(c) 乘以这些最小值之和，要求至多为 n。该上界尚未证明，原判据仍可独立使用。

**按奇步数限制跨层费用**　[OddVisitBudget.visits](../../External/OddVisitBudget.lean) 证明，对任意有限奇步数集合 F，把每个深度 d 上完整 2^d 个剩余类中奇步数属于 F 的比例按 d 求和，在任意区间上至多为 2|F|。[OddVisitBlock.lower](../../External/OddVisitBlock.lean) 因而允许给 F 整体计费，完全不需要知道 F 上各层的落点质量。代价是其他层的常数增大。

**新的局部充分条件**　固定 c，令 m = 2(c+1)n，E(c) = (204c)^3(4(c+1)+1)。只保留在某个深度 2n²−m ≤ d ≤ 2n² 满足 (2s−d)² ≤ 2cd 的奇步数 s。对 n ≥ 2(c+1)，候选层至多 3m 个。以深度 min(2n²,2s+m) 评价每层的 [LandingRefined.cost](../../External/LandingRefined.lean)。若 25392 E(c) n 乘以该值至少为 1，记作超阈值层。[OddVisitLocal.necessary](../../External/OddVisitLocal.lean) 证明若存在反例，则某个固定 c 对所有充分大的 n 和满足 HeightOK 的 H 都有 16c 乘以超阈值层数严格大于 m。因此只需对每个 c 找到任意大的 n 和一个满足 HeightOK 的 H，使这一乘积不超过 m。HeightOK 仍沿用整个平方区间的高度条件，可由 [LandingTotal.available](../../External/LandingTotal.lean) 实现。层数上界尚待证明。

**在相同深度合并奇步数层**　取 d = 100n，保留 49n ≤ s ≤ 51n 且 (2s−d)² ≤ 2⌊log₂ n⌋d 的层。用 H 满足每层 H ≥ 2^(6 bits(s))。对 26n ≤ b ≤ 48n，将 [PooledHit.pairs](../../External/PooledHit.lean) 中各层实际产生的首次落点和时间对 (z,t) 取并集，要求终点属于原 kept 集且未落入 blocked。t 从第 d 步开始计。在每个 b 内对跨层并集去重，基数除以 2^b，再对 b 取均值得 P(n,H)。只保留落点 z 后同样计算得到 U(n,H)。

[第一段不越界](../../External/PooledHit.lean) 保证原起点的首次落地时间为 d+t。[同一落点和总时间决定总奇步数](../../External/PooledWidth.lean)，所以每对只需计一次。[PooledCriterion.control](../../External/PooledCriterion.lean) 给出所选原起点占比 ≤ 1412 P(n,H)。[PooledSites](../../External/PooledSites.lean) 给出 P(n,H) ≤ 70000 √(n(⌊log₂ n⌋+1)) U(n,H)。两式均要求 n ≥ 2^40，第一式还需要上述 H 条件。若存在反例，P 对充分大的 n 和所有合法 H 有固定正下界。只需证明能在任意晚的 n 上选择合法 H 让 P 任意小。另一充分条件是使 √(n(⌊log₂ n⌋+1)) U 任意小。这两项稀疏性都未证实。

**精确密度与单个分量**　[ScaleBad.exactRate](../../External/ScaleBad.lean) 已证明反例自然密度为 2F / ln(4/3)。[ScaleGoal.criterion](../../External/ScaleGoal.lean) 将全称收敛归约到单个有限图分量内模 6 余 2 的点数。最大计数 J(M) 的占比下极限为零仍待证明。参见[放缩与整数复核](../counting/SCALE_COMPONENT.md)。

**有限图与反例密度**　[NetGoal](../../External/NetGoal.lean) 将反例自然上密度控制在 8Uₖ 以内。Uₖ 是截断图上允许分量的最大净流入加显式余项，已证单调下降到 F。反例自然下密度至少为 6F。仍缺 F = 0。参见[定义、证明与数值检查](../density/NET_DENSITY.md)。

**全轨道最低值与限时失败**　[MinDensity.joint](../../External/MinDensity.lean) 证明几乎所有正整数首次到达全轨道最低值的普通步数、快捷步数与奇步数，分别在 3、2、1 倍的 ln x / ln(4/3) 附近，误差为 O(√(ln x ln ln x))。[MinDensity.residual](../../External/MinDensity.lean) 证明三项限时测试的失败数与真实反例数相差 o(N)。失败数本身是否为 o(N) 仍待证明。见[完整说明](../floors/MINIMUM_CLOCK.md)。

**任意稀疏落点集**　[StreamLanding.full](../../External/StreamLanding.lean) 给出与到达时间无关的统一权重上界。在 H = n¹² 时，任意 o(H) 个落点承接的起点比例都趋于零。由 [StreamMiddle.actual](../../External/StreamMiddle.lean)，若有反例，限时可达且权重在 M/H 的固定倍数范围内的真反例落点须占正比例。仍待控制这一比例。见[证明与量词](../counting/STREAM_BOUND.md)。

**首次落点权重上界**　[LoadRate.polynomial](../../External/LoadRate.lean) 证明在高度 n¹²，任意至多 n¹¹ 个限时首次落点承接的起点比例一致趋零。[LoadGoal.necessary](../../External/LoadGoal.lean) 证明若存在反例，剔除权重过大和过小的落点后，剩余未命中 [1,31] 的落点仍须承接正比例起点。其数量的严格上界仍是开放目标。见[移动高度上的首次落点权重上界](../counting/LOAD_BOUND.md)。

**两轮下降及剩余权重**　[RapidLimit.small](../../External/RapidLimit.lean) 证明在 [M,2M) 中，令 n = ⌊log₂ M⌋+2，在 ⌊97n/20⌋−⌊n/400⌋ 个快捷步内始终大于 n¹² 的起点比例趋零。[RapidGoal.criterion](../../External/RapidGoal.lean) 将剩余任务写为首次进入 n¹² 以下后仍未命中的加权上界。见[放缩与证明范围](../clocks/RAPID_DESCENT.md)。

**限时正下密度与方差的限制**　[TimedMean.positive](../../External/TimedMean.lean) 用已锁定的 Mazur 模块证明在每个充分大的二倍区间内，有固定正比例的起点在约 4.85 log₂ M 个快捷步内进入 1 至 31。[TimedCriterion.equivalence](../../External/TimedCriterion.lean) 证明指定尺度上的方差趋零与限时命中率趋一等价。两项均待证。见[逐列估计及证明](../density/TIMED_DENSITY.md)。

**有限时限与短区间方差**　[GridOdd.sufficient](../../External/GridOdd.lean) 将奇数的限时收敛计数与不交短区间命中率的方差上界合并为充分条件。[推导与量词](../counting/GRID_VARIANCE.md) 给出已证混合估计和覆盖缺口不等式。公开计数仍是外部输入，所需方差上界待证。

**合流速度与局部收敛比例**　[FuseSharp.both](../../External/FuseSharp.lean) 在 t = H²、区间长度 2^t、起点至少 2^t 时给出相邻轨道同刻未合流比例的双侧界，阶为 1/H。直接累加这个早期上界无法证明边界级数可和。[平移估计与短区间](../counting/FUSION_RATE.md) 说明如何把反例比例上界转到缺少收敛成员的窗口上，并区分固定正次幂长度内的高占比和较短的全同步区段。

**仿射族同步与边界稀疏性**　[FuseUniform.boundary](../../External/FuseUniform.lean) 无条件证明相邻收敛标签发生变化的比例，在任意长区间上一致趋零。对缓慢扩大的有限仿射族，未能同时合流的终点倒数和为 o(k+1)，这里先固定 M。[同步估计和剩余目标](../counting/FUSION_BOUND.md) 说明如何扣除这部分，以及为何尚未得到边界级数可和性或全体收敛。

**跨深度终点去重**　[ResidueAverage.upper](../../External/ResidueAverage.lean) 在 k²+k ≤ n ≤ 2k² 时控制至少一层未认证比例。合并 k+1 个深度后，同一实际终点 y 只计一次 1/y。[双向估计和待证门槛](../density/RESIDUE_HARMONIC.md) 给出了三进余类质量、去重条件和误差项。当前仍缺筛选后终点倒数和的上界。

**未认证落点的上界**　[FluxRemainder.upper](../../External/FluxRemainder.lean) 把第 b 层的未认证比例控制在更小终点的未认证原像比例加上 1/A 和 (225/226)^b 以内，要求 H ≥ 2A·2^b，A 为正整数。[推导与待证不等式](../counting/FLUX_BOUNDS.md) 说明如何选取固定的落点集合、为何低认证高度必然失败，以及原像重数为何仍需估计。

**短窗口逐层下界**　[SyracuseCriterion.necessary](../../External/SyracuseCriterion.lean) 使用已接入的三进分布混合定理。若有反例，则存在固定 D，使充分大的 k、k²+k ≤ n、任意 H 和每个允许高度 b 都有 2^b ≤ D × |sites(n,H,k,b)|。此范围内去除了前一版的 √k 损失。[证明路线](../clocks/SYRACUSE_WINDOW.md) 说明如何在多个起点尺度间共用同一落点集合。仍需在允许范围找到归一化比例任意小的单层。

**公开密度上界与短窗口**　[核查记录](../density/DENSITY_COMPARISON.md) 区分外部输入和本地推论。[DescentTransfer.global](../../External/DescentTransfer.lean) 从局部奇数计数推出反例上密度至多 1−3/D，仍需外部计数前提。[NearCriterion](../../External/NearCriterion.lean) 在距起点 k 到 2k 层、前 20k 步的窗口内只计去重落点，反例将迫使其归一化均值乘以 √k 有统一正下界。相应的稀疏性上界仍待证明。

**四臂容量与公开文献**　[独立命题及文献核查](../audits/JOINT_CAPACITY_REVIEW.md) 给出完整量词和对照。[JointCapacityGoal.equivalent](../../External/JointCapacityGoal.lean) 已证明四臂容量上界与双臂计数上界等价。两者均待证明。相同参数下两臂已合流，永久到达 1 的标签必相同。

**合流前的奇偶分歧**　[ForestTriEarlyResult.forced](../../External/ForestTriEarlyResult.lean) 将下述共同分歧定位到合流前。对于选定位置，比较基准 q 与另一来源 v 在该位置的两条轨道。若从切点 i 到合流时刻 s 前奇偶完全相同，则[合流值模 3^(j−m) 相同](../../External/ForestTriPrefixLock.lean)。落点低 j 个三进制位相同且 2^d·m<3^j，故[末段仿射误差相同](../../External/ForestTriLock.lean)，迫使剩余 d 步奇偶也相同，违反已证的余数分歧。故存在 i≤b<s 使两条轨道在 b 的奇偶不同。此处比较的是同一位置的不同来源，两个位置的分歧时刻可不同。

**同两个轨道位置的共同分歧**　[ForestTriJointResult.forced](../../External/ForestTriJointResult.lean) 在 X(q)、Y(q)、X(q+e)、Y(q+e) 四个位置中固定两个不同位置。超过 2^(a−⌊186B/10⁶⌋) 个基准 q 各有至少 ⌊B/100⌋ 个层 j，满足 ⌊B/50⌋<j<⌊B/5⌋。每层超过 2^⌊14B/100⌋ 个 v 在落点低 j 个三进制位上与 q 匹配、下一位不同，同时在所选两位置满足[末段分歧](../../External/ForestTriShared.lean)。[切点早于合流](../../External/ForestTriBefore.lean)，[进一步的联合定理](../../External/ForestTriEarlyResult.lean)保证从切点至 s 之前已出现奇偶选择差异。两位置可以来自同一对，切点不必相同。

[同一 q 的不同层互不重复](../../External/ForestTriJointCount.lean)，故对应的不同 v 至少为 ⌊B/100⌋·(2^⌊14B/100⌋+1)。不同 q 可以重用 v，层集合不必相同或连续。证明利用[保留大余类](../../External/ForestTriHeavy.lean)、[三进制覆盖](../../External/ForestTriRich.lean)和[四个禁余类中至少两个重合](../../External/ForestTriTwinHit.lean)。这些下界尚未超过可用来源总量。

**三进制覆盖与末段分歧**　[ForestTriTreeJoint.forced](../../External/ForestTriTreeJoint.lean) 从下述十六进制筛选得到的 V 再选出超过 2^(a−⌊185B/10⁶⌋) 个 q。它们共享连续 490 个位置 j。每个位置上，固定 f(q) 的低 j 位，f(V) 的下一位三种取值都出现。四条轨道的每一条均有 [490 个互异来源](../../External/ForestTriTreeFork.lean)，分别匹配各层低位并改变下一位。不同轨道的见证可以重合。

在目标轨道上选切点 i，之前至少已有一次奇步，之后还剩 j 次奇步。切点值不被 3 整除。固定切点值模 2^(t−i) 后，[一个模 3^(j+1) 的余类被排除](../../External/ForestTriUnit.lean)。[另一个来源命中该余类](../../External/ForestTriEscape.lean)，迫使其切点值模 2^(t−i) 不同。若对应的是平移轨道，余类按 f(w)+z 计算。逐层的不同见证可以使用不同切点，此结论不蕴含全部 3^490 种高位组合。

**真实轨道的逐层余类覆盖**　[ForestTreeJoint.forced](../../External/ForestTreeJoint.lean) 从固定商差 e、落点差 z 的集合 W 中选出超过 2^(a−⌊183B/10⁶⌋) 个 q。存在共同的连续 28 个十六进制位置 j。对每个选中 q，固定其低 j 位后，W 中下一位的 16 种取值都出现。对 f(q) 在 f(W) 内和起始仿射误差在对应误差集合内，亦分别成立。不同层、不同取值可使用不同见证，不要求 16^28 个组合全部出现，也不保证商和落点数字可独立指定。

[加权计数](../../External/ForestTreeSum.lean)在一个节点的 16 个子余类未全部出现时赋每个子类权重 16，全部出现时赋权 15。两者总权重均至多 240。[例外上界](../../External/ForestTreeTail.lean)保证单个集合中缺失层数至少 ⌊2000B/10⁶⌋ 的元素最多 2^(a−⌊182B/10⁶⌋) 个。这一步利用基数和单射。还需额外算术论证才能排除这样的覆盖。

**四点误差的二进制递推**　[ForestBranchResult.forced](../../External/ForestBranchResult.lean) 令 Rⱼ 为下述 V 中不同模 2^j 余类的数量。对所有 0≤j≤a 有 2^(a−⌊181B/10⁶⌋)<Rⱼ·2^(a−j)。[低 a 位单射](../../External/ForestBranchMod.lean)使该计数适用于实际保留商。较浅各层的必要条件由第 a 层推出，不应将各层损失相乘。

[精确递推](../../External/ForestBranchCount.lean)每步只按基点奇偶分两支，四个偏移同步更新。若某行剩余奇步数过大、误差上限过低或行区间不交，即[排除分支](../../External/ForestBranchBlock.lean)。[内核算例](../../External/ForestBranchDemo.lean)取 t=7、p=3、h=27、c=16，两个基点只占一个模 2 余类。算例展示去重可以严格收紧计数，未证明大尺度统一损失。递推只计算允许误差集合，最坏情形仍需指数规模搜索。

**四个误差值的联合计数**　[ForestRectResult.forced](../../External/ForestRectResult.lean) 取 t=s+d，p=l+m，h=3^p·(run i r−run j r)，c=2^t·z−3^(p+k)·e。令 A 为[允许误差集](../../External/ForestRectStrip.lean)，V 为 v、v+h、v+c、v+h+c 全在 A 中的整数 v。四点互异，且不同 q 给出不同 v。于是 2^(a−⌊181B/10⁶⌋)<|V|≤choose(t−1,p)−2，同时 3·(3^p−2^p+|h|+|c|+|V|−1)≤2^t·p。[误差谱递推](../../External/ForestRectStep.lean)按首步奇偶分支。[平移计数](../../External/ForestRectEnergy.lean)控制固定 h 下任意有限多个 c 的总和。c 由输入差和输出差决定，不能视为独立事件。A 仅含必要筛选条件，四点数量仍可能高于实际轨道数量。

**同时固定商差与落点差**　[ForestDeltaResult.forced](../../External/ForestDeltaResult.lean) 重新选取 100B<e<2^⌊90B/10⁶⌋，对超过 2^(a−⌊181B/10⁶⌋) 个 q，落点增量 f(q+e)−f(q) 均为同一正整数 z，且 e≤16z。由[首落的仿射估计](../../External/ForestDeltaWidth.lean)，给定 e 时各增量之差至多 2(l+m)/3。两侧的仿射误差在相同平移下都有[固定非零增量](../../External/ForestDeltaError.lean) 2^(s+d)·z−3^(l+m+k)·e。[联合余类上界](../../External/ForestDeltaResidue.lean)仅计入 b 和 b+z 同时符合末段限制的余类。d=1、m=0 时要求 3 整除 z，此时联合筛选本身没有进一步节省。

**受限商与重复间距**　[合流时间下界](../../External/ForestRangeClock.lean)使下述 s 至少为 a+⌊7B/100⌋。因此 3^k·q 模 2^s 在 0≤q<2^a 上单射，但只覆盖至多 2^(−⌊7B/100⌋) 的余类。[完整相位平均](../../External/ForestRangeAverage.lean)给出固定 D、k、s、l 时对 x 取遍模 2^s 的总命中数 2^a·N(D,s,l)，无法直接限制指定相位。

[ForestRangeResult.forced](../../External/ForestRangeResult.lean) 给出同一个正间距 e<2^⌊90B/10⁶⌋，超过 2^(a−⌊180B/10⁶⌋) 个 q 使 q 和 q+e 同属保留商集。对应两对轨道相差平移 3^k·e，各对在同一相对时刻 s 首次同步合流，随后各走 d 步首次降至门槛以内。两对之间从相对时刻 0 至 s+d 同步不相遇。不同 q 可共享一对轨道，不给出所有四元组两两不交的结论。

**固定距离的首次合流计数**　[ForestTwinResult.forced](../../External/ForestTwinResult.lean) 在同一批超过 2^(a−⌊89B/10⁶⌋) 个落点上，保留第 r 步两侧的值 x+3^k·Q(b) 和 y+3^k·Q(b)，Q 单射且小于 2^a，D=|x−y| 至少为 2^⌊15B/100⌋。从这里再走 s≥⌊53B/100⌋ 步首次同步相遇，双方各有 l 个奇步。记 N(D,s,l) 为 0≤v<2^s 中使 v 与 D+v 满足此条件的个数。落点数不超过[可命中的商数](../../External/ForestTwinHits.lean)，后者至多 N(D,s,l)·2^max(a−s,0)。[平移归一化](../../External/ForestTwinNorm.lean)仅用于完整周期计数，受限商的数量仍依赖起始相位。对任意 h，[总质量](../../External/ForestTwinMass.lean)满足 ∑_{s≤h,l≤s} N(D,s,l)·2^(h−s) ≤ 2^h。该总和不能直接给出单项所需的指数节省。末段余类上界同时成立，两项上界不能直接相乘。

**末段容量估计的局限**　[ForestPathResult.forced](../../External/ForestPathResult.lean) 对末段每个非空后缀要求 3 的奇步数次幂小于 2 的步数次幂。将合法路径按[落点模 3^(m+1) 的编码去重](../../External/ForestPathImage.lean)，所得余类数 R ≤ choose(d−1,m)，容量上界降为 R·(⌊(2^(a−1)−1)/3^(m+1)⌋+1)。另有 3^(m+1)<2^(d+1)。[两条不同路径编码相同](../../External/ForestPathDemo.lean)的例子为 d=9，m=4，路径代表 58 和 61 均编码至 172。

[ForestPathLimit.possible](../../External/ForestPathLimit.lean) 无条件证明所有 n ≥ 2^128 都满足上述抽出的 Budget，取 d=1、m=0 即可。[真实相邻轨道构造](../../External/ForestPathMany.lean)还给出每个 a ≥ 6 都有 2^(a−4) 个不同落点可在第 3 步首次合流、第 4 步首次下降，两侧各有一次奇步。这些轨道的初距仅为 1。后续研究必须保留此前的大初距、共同前缀参数等额外条件，单靠 Budget 无法排除反例。

**固定合流时刻的容量**　[ForestSlotResult.forced](../../External/ForestSlotResult.lean) 在反例假设下得到固定前缀对和共同的首次合流时间 t。记 d=u−t，末段奇步数 m 也相同。[同一批不同落点 C](../../External/ForestSlotPack.lean) 满足 2^(a−⌊89B/10⁶⌋) < |C| ≤ choose(d−1,m)·(⌊2^a/3^(m+1)⌋+1)，其中 1 ≤ d ≤ ⌊B/50⌋。[上界](../../External/ForestSlotBound.lean)利用最后一步必偶、合流值模 3 余 2，以及给定前 d−1 步奇偶路径后落点模 3^(m+1) 固定。若 m 接近 d/2 且 d 足够大，这个上界可能超过整个落点范围，尚不能推出矛盾。[模 9 限制](../../External/ForestSlotMod.lean)需额外条件，文件内含反例。

**首次合流的末段窗口**　[ForestBandResult.forced](../../External/ForestBandResult.lean) 在反例假设下重新选取前缀对，同时保证初距至少 2^(r−⌊44B/10⁶⌋)。每对有超过 2^(a−⌊88B/10⁶⌋) 个不同共同落点。对每个这样的落点，首次同步合流时刻 t 满足 1 ≤ u−t ≤ ⌊B/50⌋，合流值严格大于 3·2^a/2。[合流前的高度约束](../../External/ForestBandNear.lean)迫使至少一侧先降至 2^(a+⌊45B/10⁶⌋) 以下或等于该值。[例外计数](../../External/ForestBandTail.lean)和[按时刻的单射](../../External/ForestBandSelect.lean)控制此后仍迟迟不下降的落点数。[两种前驱](../../External/ForestBandFirst.lean)排除了在 u 首次合流。t 可随落点变化，窗口内能实现多少落点仍待估计。

**共享落点前的无合流区间**　[ForestWaitResult.forced](../../External/ForestWaitResult.lean) 将下述第 r 步距离加强到至少 2^⌊15B/100⌋。对超过 2^(a−⌊87B/10⁶⌋) 个共同落点，配对从时钟 0 到 r+⌊45B/100⌋ 均不同，最迟在 u 同刻合流。证明用[带权计数](../../External/ForestWaitTail.lean)控制奇步偏少的前缀，通过[奇数乘子下的同余](../../External/ForestWaitTransfer.lean)对两侧同时筛选，再用[仿射误差](../../External/ForestWaitLoss.lean)排除早遇。这里的下界针对实际首次相遇时刻，不保证后续剩余时间不足以合流。

**不同前缀共享落点**　[ForestPhaseWideResult.forced](../../External/ForestPhaseWideResult.lean) 从反例假设推出一族统一时钟和奇步数的真实轨道，取 r=⌊B/3⌋、a=gate(n)。每个保留前缀 i 均有另一个前缀 j，共享超过 2^(a−⌊86B/10⁶⌋) 个不同中间落点 b。对每个 b，两起点是 i+2^r Q(b) 和 j+2^r Q(b)，第 r 步仍相距同一个至少 2^⌊9B/100⌋ 的距离，到 u 时刻同为 b。不同 b 可对应不同的合流时钟，u 是首次到达指定高度的时钟。这里从此前的集合重新筛选，未要求保留所有旧配对。

[矩形恒等式](../../External/ForestPhaseBox.lean) 说明同一商函数下，两个前缀和两个共同落点构成的四组误差满足对角和相等。[联合上界](../../External/ForestPhaseCommon.lean) 适用于任意非空前缀集 J，所有共同落点的模 3^p 余数个数不超过各前缀允许整数区间交集的大小。仍需证明真实共同落点数量与下界不相容。

**从中间落点余数确定首次奇偶分歧**　[ForestPairRead.forced](../../External/ForestPairRead.lean) 对同一保留前缀内任意两起点，在统一首达时钟 u 和奇步数 p 下，起点模 2^u 相同当且仅当中间落点模 3^p 相同。若不同，则两个落点的余数唯一确定 [首次分歧时钟](../../External/ForestPairDecode.lean)。[精确计数](../../External/ForestPairClasses.lean) 给出不同 d 的候选余类两两不交，固定 d、k、M 时个数为 2⌊(limit+1)/2⌋。计数对象是满足 Fits 的余类，未断言每个都能由真实轨道实现。

[筛选强度检查](../../External/ForestPairCompare.lean) 在 d=r、⌊B/10⌋≤k<p、M≤2^⌊12B/100⌋+1 及定理其余规模条件下，Fits 的候选余类数至少为先前 Band 计数上界的 1/(8(5B+1))。目前已知的 M 下界不能单独排除此参数范围。若要得到进一步的指数节省，需要约束哪些候选能同时实现，或排除上述参数情形。

**双侧容量及模 3^p 计数**　[ForestPairResult.forced](../../External/ForestPairResult.lean) 保留下述分歧结构。两侧中间落点为 z,w，初始配对为 i,f(i)。记 s=u−d，m=p−k。正奇数 e=|2^u(z−w)+3^p(f(i)−i)|/2^d 满足 3(3^m(M−1)+e+3^m−2^m) ≤ 2^s m，且 2^s(z−w) ≡ ±e (mod 3^p)。固定 s,p,m,M,z 后，[count](../../External/ForestPairResult.lean) 限制可配对的 w 余数数目。

[ForestPairSpectrum.forced](../../External/ForestPairSpectrum.lean) 对每个保留的前缀，其全部中间落点 V 满足 |V| ≥ 2^(a−⌊41B/10⁶⌋)，但模 3^p 的余数覆盖比例 ≤ 2^(−⌊B/2000000⌋)。若 3^p ≤ 2^a，还可推出 |V| ≤ 2^(a+1−⌊B/2000000⌋)，仍高于上述下界。[直接证明](../../External/ForestPairDirect.lean) 显示，用于该覆盖估计的弱同余条件由前缀和同步首达条件即可推出，不能把它与双侧精确误差重复计费。

**分歧后的同刻差异和容量**　[ForestReturnResult.forced](../../External/ForestReturnResult.lean) 在下述配对上进一步保证，中间时钟 u 之前每对有超过 ⌊B/1000⌋ 个同一时刻奇偶不同的位置，两种方向各占一半。另有超过 ⌊B/1000⌋ 个时刻的累计奇步数不同，此时较大轨道值严格超过较小值的 4/3。两类位置可重叠。若 M 为子族左侧在 d 时刻的不同状态数，s=u−d、m=p−k 为到中间落点的剩余步数和奇步数，则 [3^m(M−1) ≤ 2^s m](../../External/ForestReturnSpace.lean)。[时钟独立性检查](../../External/ForestReturnRedundant.lean) 表明，代入 M > 2^⌊8B/100⌋ 得到的 19⌊m/12⌋+⌊79B/1000⌋ ≤ s 也可直接由更早的起点规模和高度约束推出。

[容量余量](../../External/ForestReturnSlack.lean) 在上述参数条件及 m>0 下给出数值见证 M=2^⌊13B/100⌋+1，同时满足已证的 M 下界和乘积上界。m=0 会与 M>1 和乘积上界直接冲突。见证只证明这两条数值约束相容，未构造达到该容量的真实轨道。

**首次奇偶分歧后的差值数量**　[ForestSplitResult.forced](../../External/ForestSplitResult.lean) 保留下文的线性错位条件，并使所有配对在同一时刻 d 首次出现奇偶分歧，r ≤ d < ⌊35B/100⌋ 且 d < u。在超过 2^(r−⌊88B/10⁶⌋) 对的子族中，时刻 d 的差值相同，执行一步后有超过 2^⌊8B/100⌋ / 2 个不同的有符号差值。时刻 u 两侧分别到达各自固定的中间落点，差值再次相同。这不是对合流容量的上界，尚未排除这种变化。

**同一批固定平移配对的两类错位**　[ForestOddEarlyJoint.forced](../../External/ForestOddEarlyJoint.lean) 在反例假设下，对每个保留的中间落点可另选不同落点，得到超过 2^(r−⌊87B/10⁶⌋) 对起点。两侧的差在起始时刻固定，在 r 步后也分别具有公共差值。每对在中间时钟 u 之前已有超过 ⌊B/1000⌋ 个奇步序号的发生时刻不同。全程还可为整批统一选择较晚的一侧，每对有超过 ⌊B/2000⌋ 个序号在该侧较晚且其输入严格处于 (2^stop,2^⌊B/2⌋)。两组序号可能重合，未要求不同配对使用共同序号。下文 83 的界适用于不额外要求错位的版本。

**固定平移**　[ForestOddRigid.forced](../../External/ForestOddRigid.lean) 加强下述共同前缀结论。对选出的两个中间落点，所有配对起点 (y,w) 具有同一个非零整数差 w−y，且该差是 2^r 的倍数。证明先控制每个落点对应起点的直径。两个直径之和小于一个同余间距，故平移量唯一。平移量可随落点对改变。

**中间落点与共同前缀**　[ForestOddShared.forced](../../External/ForestOddShared.lean) 在反例假设下取 r=⌊B/3⌋，a=top−r+⌊B/10⁶⌋。选出同一批起点，共享首次到达 ≤2^a 与 ≤2^stop 的两个时钟、相应奇步数和最终落点。前 r 步奇偶与中间落点合起来唯一确定起点。[双侧计数](../../External/ForestOddNetwork.lean) 保证每个保留的前缀至少对应 2^(a−⌊41B/10⁶⌋) 个中间落点，每个保留的中间落点至少对应 2^(r−⌊41B/10⁶⌋) 个前缀。每个这样的中间落点均有另一个不同的中间落点，二者共同实现超过 2^(r−⌊83B/10⁶⌋) 个不同前缀。两端使用不同起点。未证明所有落点对均如此，也未与下文线性错位族同时选取。

**固定轨道对的线性错位**　[ForestOddLinear.forced](../../External/ForestOddLinear.lean) 在反例假设下，对无界多个 n，存在超过 2^⌊B/5⌋ 个起点，共享前 ⌊B/3⌋ 步奇偶、首次落到 ≤2^stop 的时钟 t≤5B、终点和总奇步数。对任意两个不同起点，[过滤后的奇步时刻编码](../../External/ForestOddMask.lean) 在超过 ⌊B/1000⌋ 个序号上不同。可为该对选定方向，使超过 ⌊B/2000⌋ 个不同序号的奇步在同一侧较晚出现，较晚一步的输入严格位于 (2^stop,2^⌊B/2⌋)。方向未必对应较小起点。此处独立选族，未证明与下文 1319 段共用见证，也未证明错位超出预算。

**同一轨道上的多段错位**　[ForestOddFamily.forced](../../External/ForestOddFamily.lean) 在反例假设下，令 Δ=⌊600B/10⁶⌋。从 stop 起有 1320 个宽度为 Δ 的区间。第一段给出同一批超过 2^⌊560B/10⁶⌋ 个底层索引，每个坐标分别有互异的底层落点。对每个坐标，可为这些落点分别选出互异的上层起点。每条选出轨道在余下 1319 段上均有[同序号奇步错位](../../External/ForestOddSchedule.lean)，对应的主轨道奇步时钟严格分开。各段比较对象可变，起点选择可随坐标改变。段数为固定常数，未超过可用奇步预算。

**合流前的同序号奇步**　[ForestOddResult.forced](../../External/ForestOddResult.lean) 在下述参数范围内重新选取见证。把两行的 c 门落点从小到大记为 x、y。对共同终点时钟以内每个相遇时刻 u，存在 r ≤ s < j < u，两轨分别在 j 和 s 走同序号的奇步，且 2^b < T^j(x) < 2^a，c−1+3⌊O(x,j)/2⌋ ≤ j+a。时刻可随相遇时刻改变。[逐项估计](../../External/ForestOddBudget.lean) 所需仿射上界由[首次落点前的高度](../../External/ForestOddHigh.lean)推出。该结论未排除较小起点在低位补回奇步差。

**共同终点前的合流限制**　[ForestDelayedResult.forced](../../External/ForestDelayedResult.lean) 在反例假设下，对同步族 S 中超过半数的行、所有坐标、b+⌊300B/10⁶⌋ ≤ a ≤ c 和 r ≤ c−a，可在 S 中找到另一行。两者前 r 步奇偶相同，三进制首次分歧位 k 落在 [depth(n,a,c,r), depth(n,b,c,r))。若在共同终点时钟 t 以内同刻相遇，则从两者中较小的 c 门落点出发的轨道，严格早于相遇时刻到过 ≤ 2^a 的区域。另一行可以随参数改变。该限制没有排除低位合流，也不保证双方同时降到门槛以下。

**固定奇偶前缀后的三分支**　[ForestMixedResult.forced](../../External/ForestMixedResult.lean) 在同一同步子族 S 中选出超过半数的行，对所有坐标和所有 r ≤ c−b 同时成立。对每个选中行，保留 S 中从 c 门落点起前 r 步奇偶相同的行。在 k < ⌊53(c−b−r+⌊B/10⁶⌋)/84⌋+53 的层中，除少于 ⌊120B/10⁶⌋ 层外，该行所在三进制节点的三个子位均有人实现，推进 r 步后相应层号增加这段的奇步数。例外层可随行、坐标和 r 改变，见证行可在 S 中另选。r 接近 c−b 时允许的例外数可能超过总层数。该结论依赖反例假设，尚未给出固定精确终点下的分支缺失下界。

**三进制逐层分支与对照**　[ForestRadixResult.forced](../../External/ForestRadixResult.lean) 对下文的同步子族 S 再选 V，满足 2|V| > |S|。对 V 中每行和每个坐标，在 k = 0,…,K−1 中，除少于 ⌊120B/10⁶⌋ 个位置外，固定该行较高落点的低 k 位，S 内下一位能取遍 0、1、2。相应的加法修正项固定低 q+k 位时也能取遍下一位。例外位置可随行和坐标改变，提供三种取值的行取自 S，未要求都在 V。K 较小时例外预算可能覆盖全部层。该结果不约束三个分支各自的频率。

[ForestRadixUnits.upper](../../External/ForestRadixUnits.lean) 给出模 3^(k+1) 的单位余数上界 2·3^k。[ForestRadixRealize.count](../../External/ForestRadixRealize.lean) 证明只固定 t、奇步数 q 和终点模 3^q 时可达此界，构造允许起点跨越原高度区间并改变精确终点。后续要利用精确终点、首次下降和来源高度的联合限制。

**两层之间的三进制约束**　[ForestTernaryResult.forced](../../External/ForestTernaryResult.lean) 在同一个 U 上保留嵌套计数和候选名单。stop n ≤ b ≤ ⌊0.7922B⌋ 时，每个坐标的首次落点都不能被 3 整除。对 b+⌊35B/10⁶⌋ ≤ c ≤ ⌊0.7922B⌋，每个 b 类内都有超过 2^(c−b−⌊35B/10⁶⌋) 行，使所有位置同时满足以下条件。固定一个位置，从较高门槛的首次落点到较低门槛的首次落点，用时 t、奇步数 q 和终点都相同。令 K=⌊53(c−b+⌊B/10⁶⌋)/84⌋+53。较高落点模 3^K 两两不同，仿射加法项模 3^q 相同而模 3^(q+K) 两两不同。对每个 k ≤ K，较高落点模 3^k 的不同余数数目乘以 2^⌊68B/10⁶⌋ 严格大于 3^k。该估计控制不同余数的数量，对每个余数的出现频率没有给出均匀性保证。

**全列首落等价类的嵌套与计数**　[ForestTreeResult.forced](../../External/ForestTreeResult.lean) 在同一 U 上给出分支、候选名单与嵌套结构。在门槛 2^b 处按所有坐标的首次落点、时刻和累计奇步数分组。令 ε = ⌊32B/10⁶⌋，δ = ⌊33B/10⁶⌋。当 stop n ≤ b、b+δ ≤ c ≤ ⌊0.7922B⌋ 时，每个非空 b 类包含的不同 c 类数 N 满足 2^(c−b−δ) < N ≤ 2^(c−b+ε)。[精确的类数定义](../../External/ForestTreeCard.lean) 按行集去重。此处没有对所有逆轨道树断言同样的界。

对固定 b 和整数 y，任意行可自行选择坐标和时刻 t，要求该位置在 t 时到达 y，且 20754(t+6·step n) ≤ 100000(B−b)。[候选名单](../../External/ForestTreeResult.lean) 证明所有这样的行至多需要 2^ε 个代表，每行能用同一个代表匹配从 stop n 到 b 的所有门槛，在全部坐标上匹配首次落点、时钟及奇步数。代表可随行而异。

**共同首次下降与不同落点数**　[ForestGridResult.forced](../../External/ForestGridResult.lean) 在反例假设下给出无界多个尺度。以 out 为时间零，W 中每列每侧的全部行在同一时钟首次进入不超过 2^(stop n) 的区域，终点和累计奇步数都一致。该时钟可随位置改变，满足 4.81834B < t < 4.81928B。W 内超过 2^(⌊0.99499B⌋−1) 行组成 U，其中又能选择超过 2^⌊0.000013B⌋ 行，任意不同行跨列、跨侧、异时均分离到 ⌊4.81822B⌋。首次进入小值区域和首次彼此相遇的时刻可以不同。

在 U 中指定一行和门槛 stop n ≤ b ≤ ⌊0.7922B⌋，都有包含该行的大子族在每一位置共同首次进入不超过 2^b 的区域。对每个 b+⌊0.000032B⌋ ≤ c ≤ ⌊0.7922B⌋，即使逐行任选位置，该子族在更高门槛 2^c 的不同首次落点仍超过 2^(c−b−⌊0.000032B⌋) 个。子族可随行和 b 改变。[计数证明](../../External/ForestGridBranch.lean) 使用[单个落点的行数上界](../../External/ForestGridUpper.lean)。

**统一名单与合流窗口**　[ForestGateResult.forced](../../External/ForestGateResult.lean) 把多门槛分离、共同小终点与回访限制放在同一子集 W 上。令 B = height n。门槛 ⌊B/1000⌋ ≤ b ≤ ⌊0.7922B⌋ 共用一份名单。其前 2^(b−⌊B/100000⌋) 项代表不同父组。在 W 内，组间任意列、侧和异时均分离到 deadline n b。在这些组里，超过 2^(b−⌊B/50000⌋) 个组的上述早期状态无法从任何不超过 2^(b−⌊B/50000⌋) 的整数出发抵达。后者的子集可随 b 变化。

[ForestGateWindow.window](../../External/ForestGateWindow.lean) 表明 W 的每个坐标都在 4.76B < t ≤ 5B 的某个时刻同奇步数合流至共同小整数。每个坐标的首次全体合流也晚于 4.76B。这里的 W 是筛选后的子集，结论不排除部分行提前合流或右侧随后进入非平凡循环。[ForestGateTimes.twice](../../External/ForestGateTimes.lean) 还证明 b = ⌊0.5807B⌋ 时分离期限超过 2B。

**前驱计数与跨组合流**　[ForestReverseBound.bound](../../External/ForestReverseBound.lean) 无条件证明任意终点的 2r 步前驱至多 417·2^r 个，使用模 9 的权重。[ForestReverseRelay.forced](../../External/ForestReverseRelay.lean) 在反例假设下，对同一份分组和每个 q ≤ ⌊0.7909B⌋，可选超过 2^(⌊0.7909B⌋−q) 个父组，组间跨列跨侧异时不交到 B+2q，所选组可随 q 变化。

[ForestReverseResult.forced](../../External/ForestReverseResult.lean) 取 q=⌊B/2⌋ 并再次筛选，保留超过 2^⌊0.2908B⌋ 个父组。每一列每一侧都存在 B+2⌊B/2⌋ < t ≤ 5B，使所有入选组中的所有行在该位置同时到达同一整数 z ≤ 2^(stop n)，且累计奇步数一致。时钟、整数和奇步数可随位置改变。这里以 out 为时间零，t 是所选的合流时刻，未断言它是首次合流时刻。小整数上界随 n 增长，尚未推出右侧收敛。

**组间异时分离与组内延迟合流**　[ForestSharpGroups.forced](../../External/ForestSharpGroups.lean) 把两项约束放在同一份 Structure 上。假设存在反例，则在无界多个尺度可选超过 2^⌊0.7909B⌋ 个不同父组。不同组选任意行、列、侧和两个不超过 B 的时刻，从 out 出发所得状态都不同。组内所有行按列、侧在 B 时合流且奇步数一致。每组可选超过 2^⌊0.000008B⌋ 行，选中行之间直到 0.995B 仍跨列、跨侧、异时不交。该行数下界小于早先仅要求同列同刻时的下界。[图筛选](../../External/ForestSharpGraph.lean) 利用异时相遇会迫使一个 B 时终点在另一个的后续 B 步内出现，限制有向图出度。

**有限对照的限制**　[StripCoupledEscape.result](../../External/StripCoupledEscape.lean) 可为每个指定的有限 L 选择共同高位平移，使相邻对左右分离持续至 H+L，并保持同侧合流。平移依赖 L，改变起点高度。没有得到固定起点的永久分离，也没有证明所有多列约束都能复现。

**实际合流的时间下界**　[ForestStableDelay.forced](../../External/ForestStableDelay.lean) 从 FutureJoint 的大族选出超过 2^⌊B/10000⌋ 行。以各位置的首落点 out 为时间零，每列每侧在 t ≤ 0.99B 时对行指标单射，到 B 时全部同侧合流且累计奇步数相等。左右异时仍不相交。关键是 [ForestStableFiber.cap](../../External/ForestStableFiber.lean) 在 Pool 间距、Stable 和 B 时奇步数一致的条件下，把单位置提前合流的每组限制在 2^⌊0.2013B⌋ 行以内。这个上界仅对提前合流有效。所选子族未保证属于双门槛的较小子族。

**全列同步覆盖**　[ForestSyncResult.forced](../../External/ForestSyncResult.lean) 在反例假设下保留超过 2^⌊0.988B⌋ 行。每一行都属于其中超过 2^⌊0.078B⌋ 行的同步子族 W。每个 r ≤ ⌊0.078B⌋ 都能在 W 内再选超过 2^(⌊0.078B⌋−r) 行，在全部列和两侧的原始来源上同时保持前 r 步的严格次序与奇步数一致。这个再选子集未必包含指定行。整个保留集左右异时不交。

**独立的嵌套构造**　[IslandPortRatioFutureJoint.forced](../../External/IslandPortRatioFutureJoint.lean) 在另一份 Pool 上得到超过 2^⌊0.2015B⌋ 行的晚期同步族，时刻在 (0.996B,B] 内，其中超过 2^⌊0.084B⌋ 行还满足原门槛同步。尚未证明此 Pool 与上面的 Bundle 共用见证。[GuardLinkBothClass.pick 与 joint](../../External/GuardLinkBothClass.lean) 给出普通相邻整数对的单时钟对照，单列合流本身不足以排除反例。

**逐列合流与共同子族**　令 B = height n。在存在反例的假设下，任意晚仍有尺度满足 [ForestMergeResult.forced](../../External/ForestMergeResult.lean)。超过 2^⌊0.988B⌋ 行的每个位置都能找到大量同终点、同奇步数的伙伴，伙伴可随位置变化。[GuardLinkMergeBoth.both](../../External/GuardLinkMergeBoth.lean) 可直接用于同一个 Bundle，另选超过 2^⌊0.078B⌋ 行，在每一列每一侧都由同一批行合流，时刻可随列和侧变化。这两个旧定理单独使用时不保证子集嵌套。左右两侧任意时刻仍须互不相遇。[单侧构造](../../External/GuardLinkDigitFamily.lean) 表明共同用时、Shield 与大量不同数字可以共存。尚缺排除双侧联合结构的独立估计。

**跨批次真实行与加权覆盖**　[ForestLotDigits.forced](../../External/ForestLotDigits.lean) 在反例假设下，对任意大的一族尺度取 [Bundle](../../External/IslandPortRatioLotDual.lean)，行数为 2^(⌊0.052B⌋+⌊0.937B⌋)，B=height n。取满足 2^B<3^k≤3·2^B 的 k，令 A=B−⌊B/200⌋+6。每行每列每臂都能截出恰好 k 个奇步的真实首次落点后缀。每行任选一个这样的后缀，记其起点和步长为 x,d，则 d≥A，⌊x/2^(d−A)⌋<2^A，所得整数跨行互异。由此尚不能排除所有行，位数仍有约 0.006B 的余量。

[ForestLotShare.diffuse](../../External/ForestLotShare.lean) 对同一组行每行分配一单位非负质量。各次正权关联可分别选择列、臂、路径及缩放。按 [Visits](../../External/ForestLotMass.lean) 要求，窗口内的缩放来源满足 fine，三倍指数减路径奇步数同处宽度 depth 的整数区间。各行奇步数上限总和不超过 2^s 时，接收至少 1/k 总质量的窗口子集 V 必须满足 |V|·k²·(s+3)>2^(⌊0.983B⌋−13)。单位质量为归一化假设，未证明实际倒数质量集中。另见 [StripPoolBandLot](../../External/StripPoolBandLot.lean) 的非中央带构造。

**长路径覆盖下界**　[ForestWindowResult.forced](../../External/ForestWindowResult.lean) 在同一组四表见证上保留 [首次重合](../../External/GuardLinkOrbitRange.lean) 给出的 |W|·L≤K 和 L>⌊0.627B⌋，并对每个隐藏字任选一条通往其真实输出的首次落点路径，不限制单条时钟。若总奇步数≤2^s，且将字分到 U 中的窗口，每格满足 [Aligned](../../External/StripPoolQuadratic.lean) 的缩放来源接近及修正指数差条件，则

    |U|·(s+3) > 2^(⌊0.745B⌋−10).

[StripPoolSum.total](../../External/StripPoolSum.lean) 用不同落点的首落前奇状态互不相交，一次性控制倒数和。[StripPoolWindows.total](../../External/StripPoolWindows.lean) 由各格修正误差的分离得到各格字数平方和上界。另有 [ForestLogWindow.separated](../../External/ForestLogWindow.lean) 用对数误差处理正来源，无需误差≤1/2。短后缀仍受 [ShieldLimit](../../External/IslandPortRatioShieldLimit.lean) 的相位重叠限制。尚未证明反例会给出低于上述门槛的覆盖，任意划分不保证满足 Aligned。

**取消共同的时钟条件并计数**　[ForestOrbitResult.forced](../../External/ForestOrbitResult.lean) 从反例假设重新选取四表和隐藏字集 W。对每个合规名单，使用 [Shield](../../External/StripPoolShield.lean) 加强筛选。对任意 m∈E 和同一宽窗口，编号至多 m 的命中批次与命中隐藏字合计至多一个。各次命中允许独立选择首次落点深度 t≤M、任意二倍缩放和三倍缩放指数 p≤depth。无需固定奇步数。这里的见证经过重新筛选，不能直接替换任意旧表。

记 B=height n，K=2^(B−(⌊B/200⌋−4))。[ForestOrbitPack.pack](../../External/ForestOrbitPack.lean) 从每字选一个落点，对 0≤p≤b 乘 3^p，再乘二的幂归入同一倍增区间。不同字由 Shield 分开，同字不同指数由 3^b<K 分开。取 b=⌊3B/5⌋ 得 2^⌊0.87B⌋<|W|≤K/(b+1)。[ForestOrbitGap.gap](../../External/ForestOrbitGap.lean) 表明即使每字的全部 depth+1 个指数都能分开，按已知最小字数计算，总数再乘 2^⌊0.124B⌋ 仍低于 K。这个差距仅针对该计数方式。

只具备 Strong 时，[ForestOctaveChain.chain](../../External/ForestOctaveChain.lean) 还给出了同一宽窗口内时钟递增且落点单调的链长限制。对更长的逆路径，[StripPoolLong.deny](../../External/StripPoolLong.lean) 需要两个路径的累计误差与修正后指数差满足额外条件。

**宽窗口中的联合上界，无例外批次**　[ForestSeedWide.forced](../../External/ForestSeedWide.lean) 在反例假设下，对任意大的一族尺度和每个允许策略，先选有序历史和四张表 E，再允许任意包含壳顶 2^B 且符合预算的名单 Z。选出共同字集 W 后，对任意 m∈E、宽窗口和同一个 Stripe 测试，不超过 m 的命中批次 I 和命中隐藏字 D⊆W 满足 |I|+|D|≤1。单独计批次时覆盖整个历史。没有需要删去的批次。每个字只计一次，名单改变时 W 可以改变。

[ForestSeedOnline.build](../../External/ForestSeedOnline.lean) 将在线选择的历史开销限制到 room n/4，允许另取至多 room n/4 个预先指定的排除点。取壳顶后每批都避开上沿。[宽窗口](../../External/GuardLinkTopWindow.lean) 的相对容差是 Narrow 的 256 倍。[Stripe](../../External/GuardLinkTopSlots.lean) 允许固定缩放后时钟 T、奇步数 O 或 T+O。不同计数对象仍能以 T 和 O 同时严格增加的方式避开冲突。[共同字的后缀](../../External/IslandPortRatioAbsoluteJoint.lean) 在多个奇步层都有见证，但乘回三次幂后可集中在同一窄窗口，不能据此把各层当成独立字相加。尚未证明强制碰撞。

**同一窄窗口中旧批次与隐藏字合计至多一个**　[ForestTopResult.forced](../../External/ForestTopResult.lean) 在反例假设下，对任意大的一族尺度 n 和每个允许的策略，取得同一有序历史、四张同键真实表 E 和超过 2^⌊0.87B⌋ 个隐藏字 W，其中 B=height n。取名单 {2^B}，固定一个例外批次编号 e。对任意 m∈E、任意窄窗口 U 及奇步数 a，编号不超过 m 且排除 e 的命中批次 I，与通过任一表任一位置命中的不同隐藏字 D⊆W，满足 |I|+|D|≤1。此处按字计数，同一字的多个位置不重复计数。仍可事后指定一张表和最多 ⌊n/10000⌋ 个参照位置，取得共同的两组大编码。

[ForestTopBatch.unique](../../External/ForestTopBatch.lean) 用批次间分离固定唯一可能触及壳顶宽 rad n 区域的批次。[ForestTopScale.exclude](../../External/ForestTopScale.lean) 排除远离壳顶时由不同二倍缩放造成的重合。[ForestTopOne.one](../../External/ForestTopOne.lean) 将其用于混合计数。尚未从反例推出同一窗口与奇步数下必须存在两个不同计数对象。任意名单情形保留 [AbsoluteLedger](../../External/IslandPortRatioAbsoluteLedger.lean) 的较弱界。

**窄窗口与四表筛选**　[StripPoolDynamic.two](../../External/StripPoolDynamic.lean) 在有序批次中固定窄窗口和到达前的奇步数，允许来源乘二的幂后进入窗口，满足 Hits 的批次至多两个。[StripPoolVisit.visits](../../External/StripPoolVisit.lean) 对同一条深度不超过 M n 的落点路径，限制同一窄窗口中的不同缩放状态至多 183 个。两者分别计批次与状态，不能直接相乘估计来源总数。

[AbsoluteFour.forced](../../External/IslandPortRatioAbsoluteFour.lean) 从反例在任意大尺度提取四张同键真实表。给定合规名单并选出共同见证后，可指定其中一张表与任意参照位置，再得到两组各至少 2^⌊0.86B⌋ 的编码和全位置误差界。两组编码可以依赖参照位置。尚未证明这些表必然使三个批次在同一窄窗口以同一奇步数命中。

**真实后缀的累计奇步数限制**　[ForestSuffixOrder.persist](../../External/ForestSuffixOrder.lean) 使用 StripPoolInverse.mismatch。两条来源相近、落点满足 Strong 的真实轨道在各自深度 t≤M n 落入 shell，随后在同一时刻开始比较，且落点后的观察长度均不超过 early n。累计奇步数若在开始时严格有序，则在共同窗口中一直保持该顺序，因为每步差值至多改变一且不允许相等。

[ForestSuffixBudget.budget](../../External/ForestSuffixBudget.lean) 对 m+1 条满足上述相邻条件的有序轨道，记初始累计奇步数为 Cᵢ，之后 d 步新增奇步数为 Gᵢ(d)。每条边可独立选时间 dᵢ，得到 m + ∑ᵢ max(0,Gᵢ(dᵢ)−Gᵢ₊₁(dᵢ)) ≤ Cₘ−C₀。尚缺从反例强制产生超出该上界的链。单表误差的充分条件见 [Absolute.test](../../External/IslandPortRatioAbsolute.lean)，人工输出的跨行及行内筛选见 [FlowThin](../../External/GuardLinkFlowThin.lean) 和 [FlowInside](../../External/GuardLinkFlowInside.lean)。

**相对条件能否独立给出矛盾**　记 B=height n，n≥2^128。[ForestColdLimit.limit](../../External/ForestColdLimit.lean) 证明改用每层 ⌈q/R⌉ 的分支预算 K 后仍有 H<K·2^⌊B/1000⌋。这是对上界公式的限制。[ControlGap.gap](../../External/IslandPortRatioQuietControlGap.lean) 进一步构造两组不相交标签，各至少 2^⌊998B/1000⌋ 个，同时满足指定位置的跨度限制、各位置相对误差界及逐位置跨组大小关系一致。方向由筛选产生。[FlowSlack.family](../../External/GuardLinkFlowSlack.lean) 在另一组放宽的齐次方程中保留共同自由参数。两项构造没有证明来自真实轨道，也未证明彼此兼容。真实落点的固定深度约束见 [StripPoolOne](../../External/StripPoolOne.lean)。

**沿分母整除链计数及其局限**　[ForestRatioActive.count](../../External/ForestRatioActive.lean) 固定满足 Grid、Complex 的两组编码 A、B 和一个活跃位置。用 B 中一个编码作参照，以约分分母逐层分类 A 中的落点差。记 R=radix n，H=2^(height n−k)，初始 P=1。每次选择分母 v 且 P∣v，至多分成 ⌊(2v−2)/(RP)⌋+1 类，同类的落点差模 Rv 相同，再令 P=v。末层每类至多 ⌊H/(RP)⌋+1 个编码。各层因子相乘得到 |A|≤K。

[ForestRatioLimit.limit](../../External/ForestRatioLimit.lean) 在 n≥2^128 时对上述任意有限链证明 H<K·2^⌊height(n)/1000⌋。去掉重复分母后至多有 2(n+1) 个不同位置可用。此限制仅针对该递推生成的上界 K，不能据此推断真实编码数有同样的下界。

**跨位置的余数排序与严格分离**　[ForestQuietLex.order](../../External/ForestQuietLex.lean) 对同键真实表组和满足 Rules 的共同编码，取同一时钟盒内两个列臂位置 i、j，盒宽 w 满足 3w≤d。记 L(x)=权重(i)·落点(j,x)−权重(j)·落点(i,x)。若一对编码 x、y 在位置 i 的比较发生过跳变，则在任一所选表上，位置 j 的余数满足 x 排在 y 之前，当且仅当 L(x)>L(y)，或 L(x)=L(y) 且 x 在位置 i 排在 y 之前。

[ForestQuietSplit.split](../../External/ForestQuietSplit.lean) 对每张表、每个位置的跨组比较各自恒定的矩形 A×B，假设位置 i 上有表对发生跳变。若 j 也有跳变，L 在 A∪B 上恒定。若 j 没有跳变，L 在两组之间严格分离，方向对整个矩形一致。未保证有这样的位置 i，也未排除所有位置都无跳变的情形。

**双向无跳变与单位置的连通区间**　[ForestQuietClock.long](../../External/ForestQuietClock.lean) 在 n≥2^128 时证明每个 Ok 见证的两侧首落时钟均严格超过 base n。[ForestQuietReverse.strict](../../External/ForestQuietReverse.lean) 因而排除不同编码在同一真实表同一列臂上余数相等的情况。交换两个编码会同时反转两张表的严格比较，所以是否跳变不变。该文件的 forced 保留下述两个编码集的规模并同时给出两个方向的无跳变。

[ForestQuietInterval.interval](../../External/ForestQuietInterval.lean) 固定一个列臂位置 i，若某两编码在任意两表间于 i 发生跳变，就在它们之间连边。按任意一张所选表在 i 的余数排序，每个连通分量都是连续区间。此结论用于 Reach i i，尚未推广至要求两个不同位置同时跳变的图。

**两组大规模编码之间不发生跳变**　[ForestQuietForced.forced](../../External/ForestQuietForced.lean) 在反例假设下，于任意大的某些尺度先固定四张同键真实表。对容量不超过 2^(budget n 3) 的任意名单，存在满足 Joint 与 Complex 的编码集，其中可选两组不交编码 A、B，各至少 2^⌊86·height(n)/100⌋ 个。在四表中可选两张不同索引的表及超过 ⌊n/2^100⌋ 列，对每个 x∈A、y∈B，两表按 x 减 y 计算的投影取整商在这些列的两臂分别相同。未断言组内或反向配对，也未断言所有列或所有表对都无跳变。

[ForestQuietLarge.large](../../External/ForestQuietLarge.lean) 对四表的每列每臂按余数中位数筛选，两侧各损失至多 8(n+1) 位。所有跨组比较由一个代表对确定，再用三个有序等级选出同等级的两表。该结论给出了需要解释的无跳变结构，尚未排除其他配对发生大量跳变。

**极值表对与三处同时跳变**　[GuardLinkJumpExtreme.extreme](../../External/GuardLinkJumpExtreme.lean) 在同键真实表组的 Joint 条件、d≥⌊B/20000⌋ 和 n≥2^128 下，可固定超过 ⌊n/2^100⌋ 列。对两个共同编码，选来源差最小和最大的表。固定一臂后，任意表对的跳变列集合为空，或与极值表对相同。[GuardLinkJumpCuts.cuts](../../External/GuardLinkJumpCuts.lean) 给出两臂合用的单调秩，取值为 0、1、2。极值表和秩可随编码对改变。

[ForestJumpDegree.degree](../../External/ForestJumpDegree.lean) 在 Complex 条件下固定参照表和一个编码。取同一宽度 w 的时钟盒内三个位置 i、j、l，可跨臂，要求 3w≤d。对每个其他编码可另选满足 rule 的伙伴表。三处同时跳变的其他编码数至多为 ⌊2^(B−k)/D⌋，其中 D=radix·2^max(0,tⱼ−tᵢ)·3^max(0,oᵢ−oₗ)，t 为时钟，o 为奇步数。该上界依赖跳变条件，未给出满足该条件的编码数下界。

**同一批列上的取整跳变**　[ForestJumpUniform.uniform](../../External/ForestJumpUniform.lean) 对同键真实表组的 Joint 见证，在 d≥⌊B/20000⌋、n≥2^128 时，固定任一参照表，先选超过 ⌊n/2^100⌋ 列。左右臂共用这批列，每次在同一臂上比较。固定两个共同编码，若与另一表比较时第 j 列的取整商改变，则第 l 列是否改变等价于整数等式 vYₗ=uYⱼ。Y 是同列两个编码的落点差，系数可在选择另一表之前确定。未证明存在跳变。

[StripPoolReturn.forced](../../External/StripPoolReturn.lean) 在历史优先选取规则下，有一个较早样本与超过 2^⌊8B/1000⌋ 个同键后续组共享各自终止的编码。每组超过 2^⌊893B/1000⌋ 个，合计超过 2^⌊945B/1000⌋ 个不同编码。这里的终止仅指在这批样本中此后不再出现在同键组中。

**33 组联合结论与两个计数限制**　[IslandPortRatioFineResult](../../External/IslandPortRatioFineResult.lean) 对可读取历史的允许规则，在同一有序族中固定一个起始组，对每个 0≤m≤32 选 m+1 个含该组的同键组。给定预算内的额外名单，可同时筛出满足 Joint 与 Complex 的共同编码。不同 m 的组集不要求嵌套。

[ForestJointGap.small](../../External/ForestJointGap.lean) 证明，当 d≤B 时，所有列臂的误差不等式都允许绝对值不超过 2^(cut−d−1) 的整数位移差。这仅说明数值测试的精度，未断言真实轨道能实现每个差值。

[ForestJointCapacity.capacity](../../External/ForestJointCapacity.lean) 固定一列一臂，把长度至多 2^(B−k) 的区间按 tol 分段，得共同编码数至多 ⌊2^(B−k)/tol⌋+1。同文件 slack 证明在 FineJoint 的参数范围内，仅商就至少为 2^(R+⌊3B/100⌋)，所以这个上界与超过 2^R 的下界相容。其他列或跨时钟的联合限制尚未计入此上界。

**固定表组后同时避开名单并控制所有表对的余数差**　[ForestJointSafe.forced](../../External/ForestJointSafe.lean) 在反例假设下，于任意大的某些尺度，对每个可行固定策略和 1≤t≤20，先选 t 个同键组。设 B=height n。给定任意至多 2^⌊(963−48t)B/1000⌋ 个中心，再取自然数 d、R，满足 d+1≤cut n 且 (d+2)t+R≤⌊(969−48t)B/1000⌋−1，则能保留超过 2^R 个共同编码。对应行的各列两臂落点逐项相同，对同壳中心和各自组号之前及本组的 lot 满足 Strong。对任意两组、任意一列一臂，取整余数之差在这些编码间的波动严格小于相应分母的 2^(−d) 倍。编码子集可依赖名单与精度。该界未推出余数差恒定。

[StripPoolWindow.forced](../../External/StripPoolWindow.lean) 另行允许按过往样本调整选取规则，给出共用一个起始组的 1 至 33 组共享结论。该定理的见证没有直接代入上述固定策略结论。

**多表共享且避开整个前段名单**　[ForestHiddenBlock.forced](../../External/ForestHiddenBlock.lean) 在反例假设下对任意大的某些尺度 n、每个满足 Can 的策略，先固定一个有序样本族。对每个 1≤m≤20 都可选 m 个同键组，所有组同时共享超过 2^⌊(969−48m)B/1000⌋ 个非指定行编码。组的选取可随 m 变化。证明将 [StripPoolBlind.Result](../../External/StripPoolBlind.lean) 的编码与组的关联交换方向，再应用有限双重计数。

[ForestHiddenPrefix.uniform](../../External/ForestHiddenPrefix.lean) 对上述每个编码给出见证行，各列两臂的对应落点逐项相同，且对从第 0 组到所选最大组号的每一组 lot 中所有点都满足 Strong。这里包括未选中的中间组，不包括更晚的组。每项可行策略可以得到不同的有序族，未断言一个族同时适用于所有策略。

**两张表的指数级重叠**　[ForestWordPair.forced](../../External/ForestWordPair.lean) 将 [交集下界](../../External/ForestWordOverlap.lean) 和 [指数估计](../../External/ForestWordMass.lean) 用到同键族。反例迫使任意大的某些尺度上存在两张同键真实表，非指定行的共同编码数超过 2^⌊93B/100⌋。每个共同编码都有两行逐列左右落点分别相等，同时两张表的指定行在每列每侧的落点差绝对值均超过 2^keep(n)。不要求各列落点值互不相同。

[IslandPortRatioPoolJoint.forced](../../External/IslandPortRatioPoolJoint.lean) 另一种取舍是对任意 m≤24 保留超过 2^⌊(98−4m)B/100⌋ 张表，共享 m 行。[IslandPortRatioLotHidden.hidden](../../External/IslandPortRatioLotHidden.lean) 在有序 Twin 分支中可抽取共享行都未被选中的子族。故不能直接对这些行应用 [StripPoolClock.whole](../../External/StripPoolClock.lean) 的异步分离结论。

**同标签配对与计数障碍**　[IslandPortRatioPoolMatch.forced](../../External/IslandPortRatioPoolMatch.lean) 在反例假设下于任意大的某些尺度提取超过 2^⌊98B/100⌋ 个真实配对，各列高度与标签一致，指定右值两两远离。[StripPoolBeyond.forced](../../External/StripPoolBeyond.lean) 另行提取 2^⌊19B/1000⌋ 组 Broad 或 2^⌊989B/1000⌋ 组 Twin，异组 lot 中的点满足 Apart 和 ¬Near。两次提取未指定相同见证。

[GuardLinkFullCount.obstruction](../../External/GuardLinkFullCount.lean) 针对固定左值的 Chosen 表族。即使整表只计一次偏移，对任意正数 m，所得容量 (cap+1)·W^m 仍严格超过候选数。不能据此推出碰撞，也不能据此断定这些候选可以同时实现。

**同尺度分离的真实落点对**　[StripPoolClosed.forced](../../External/StripPoolClosed.lean) 证明，反例迫使任意大的某些尺度 n 对所有预算内的中心名单 U 都有避开名单的表。表可依赖 U。记 B=⌊(n+1)⁶/10⌋、M=2^⌊99B/100⌋、T=2^(⌊B/200⌋−3)。[ForestPoolPairs.forced](../../External/ForestPoolPairs.lean) 在同一尺度逐次把先前选出的左右落点加入名单，取得 ⌊M/2⌋ 对实际落点。每对来自同一行同一列，左收敛、右不收敛。任意不同两对之间，四种交叉距离都严格大于 T。每一对都带有 [StripPoolFork.Fan](../../External/StripPoolFork.lean) 的替代表和二择一条件。没有断言同一对内部也满足这个距离下界。

[ForestPoolFamily.forced](../../External/ForestPoolFamily.lean) 另一种选择是保留 2^⌊B/100⌋ 组样本，每组来自一张表的 2^⌊97B/100⌋ 行，保留全部列和两臂。任意不同组之间所有样本落点的距离都大于 T。组内没有这种保证。以上两个存在性结论不要求选取同一批表。

**两个共同低落点**　令 B=⌊(n+1)⁶/10⌋、N=2^⌊97B/100⌋、t=⌊n/16⌋。[ForestDoubleFork.forced](../../External/ForestDoubleFork.lean) 证明，若有反例，则在任意大的某些尺度，每个主表行的矩形可以同时选定各格的见证表。固定任意左值，用右值索引这些表，去掉每表指定行后的低层右落点并集记为 U。以下两种情况至少发生一种。

- |U|>2^t·(N−1)。
- 超过 2^t 张表同时共享两个不同的非指定低层右落点。对于每个点的每一臂，非指定行在相应的首次下降时钟取得共同状态及奇步总数，指定行在其相应时钟按来源顺序严格分离。各点和各臂的时钟允许不同。该子族所在的较大表族满足多层增益上限，不能直接把同一上限移到任意子族。

[ForestJointCohort.joint](../../External/ForestJointCohort.lean) 还给出选取 m 个共同低点所需的数量条件。尚未证明上述任一分支不可能出现。[StripPreEdge.criterion](../../External/StripPreEdge.lean) 在另一条路线上剔除首次到达之前或当步经二进制缩放接近冲突中心的边界，其贡献可和，仍需证明其余边界的贡献可和。

**局部计数和多层传播**　[StripRichFamily.family](../../External/StripRichFamily.lean) 为每格同时选取不同的表，任意两格的额外列满足 Compare。[ForestRichBudget.family](../../External/ForestRichBudget.lean) 对同一次选择、每个固定左值和任意右值子集联立实际来源窗口与共同列的计数。令 N=2^⌊97B/100⌋，U 为指定行以外的低层右落点并集。[ForestIncidence.bound](../../External/ForestIncidence.lean) 通过双重计数和柯西不等式给出 [ForestFanAverage](../../External/ForestFanAverage.lean) 的平均界 |R|²(N−1) ≤ |U| Σᵥ(2fᵥ−1)。fᵥ 取局部联合候选数和适用的多层上界中的较小值。

[ForestLocalScarcity.scarce](../../External/ForestLocalScarcity.lean) 证明，当 N>1 且 |U|≤C(N−1) 时，至多 Cq 个右值能满足以下三个条件中的至少一个，包括单侧邻域大小不超过 q、局部分组后候选数不超过 q、或实际共享低落点的邻域可由费用至多 q 的多层路线覆盖。[IslandPortRatioRich.ceiling](../../External/IslandPortRatioRich.lean) 还证明，如果共用同一低落点的见证子集占比至少 2^(−t)，则该子集上的路线增益至多 ⌊n/4⌋+t。仍需证明足够多的见证能实现低费用覆盖，或找出独立的增益下界。

**近接测试的限制**　[StripNearControl.rectangle](../../External/StripNearControl.lean) 无条件构造同一壳内的两个集合，大小分别至少为 2^⌊49B/100⌋ 和 2^(B−2)，全部交叉配对都通过规定时钟的近接排除测试。该构造没有保证相反的收敛状态或共同来源，因而不能替代真实见证。

**邻近锚点与跨行计数**　令 B=⌊(n+1)⁶/10⌋，M=2^⌊n/4⌋+1。[ForestFuzzyProduct.forced](../../External/ForestFuzzyProduct.lean) 证明，若有反例，则在任意大的某些 n 存在两个集合，各至少有 2^(⌊46B/100⌋−2)·M 个落点，任意左右配对均满足 Protected。[ForestRichPairs.forced](../../External/ForestRichPairs.lean) 另在反例假设下得到至少 2^(⌊97B/100⌋+⌊45B/100⌋)·M² 个不同的受保护有序对。后者跨多个邻域合计，不要求所有端点两两交叉受保护。两定理都没有断言所有受保护的配对能在同一条真实记录中实现。

**位移和整列分离**　[ForestPivotPacking.apart](../../External/ForestPivotPacking.lean) 证明，同一矩形固定左值，若两张表的指定行尾数相差超过 error，则两表的整列低层右落点集合不交。令 d 为中低层差，g=⌊log₂(6(n+2)⁶)⌋+1。[ForestShiftScale.lower](../../External/ForestShiftScale.lean) 在 n≥2^128、d≥⌊n/2⌋ 的相应层区间证明 error=2^(d+2−g)+2 ≥ 2^(d−⌊n/4⌋)，故单用矩形现有宽度下界无法强迫尾数相距超过 error。[IslandPortRatioChain.disjoint](../../External/IslandPortRatioChain.lean) 另给出依赖共同列链及末段高度条件的整列分离判据。

**全表冲突筛选和后段奇偶词**　[StripLoosePrice.trim](../../External/StripLoosePrice.lean) 利用筛选前的较强行数下界，剔除所有含冲突落点的行。[StripLooseRect.allRows](../../External/StripLooseRect.lean) 在反例假设下得到任意大尺度的 Closed 表，各行满足 Clear，逐格替代表也可选成 Closed。Clear 对共用该行某个同侧落点的任意两条 Ok 记录排除满足偏移条件的 Near 事件。[StripLooseProduct.mixed](../../External/StripLooseProduct.lean) 允许同一基准行共用中列的两组三列投影交叉配对，高低层差至少 14 时得到 Protected。受保护的组合未必有同一行实际实现。

[ForestFanClosed.gain](../../External/ForestFanClosed.lean) 固定矩形左值，按右值各选一张 Closed 表，去掉每张表的指定行。记 N=2^⌊97B/100⌋，M 为剩余中列左值集合，M_q 为其中出现在超过 q 张表里的值。则 |R|(N−1) ≤ q|M|+|R||M_q|。对于 M_q 中每个值，可选出超过 q 张具有该值的表，每表固定一条非指定行。对任意 u≤4(n+1)⁶，所选表数至多为 2 × 不同尾数位移数 × 不同高列后段奇偶词数。这里后段从 u 起直到该行高列首次到达时钟。该不等式来自[逐行解码](../../External/ForestFanDecode.lean)和[联合计数](../../External/ForestFanWords.lean)。尚无足以排除该规模的联合上界。

**同一主表的双侧去重**　[ForestRectLeft.disjoint](../../External/ForestRectLeft.lean) 证明，若主表中两行的矩形共享左落点，则可从共同落点恢复高层高位词，再由中层重叠位及表内固定的高位恢复主表两行的原高位词，违反单射性。[ForestRectProtected.forced](../../External/ForestRectProtected.lean) 将它与右侧去重及逐格分离合并。若有反例，则在任意大的某些尺度上，同时存在两两不交的左集合 Lᵢ 和两两不交的右集合 Rᵢ。左侧并集至少有 2^⌊97B/100⌋·⌊√n⌋ 个值。每个左值都与本行至少 2^⌊n/4⌋ 个右值满足 Protected。这里没有断言不同行间任意配对也受保护，也没有把整张替代表的投影跨行相加。

[StripLooseAll.half](../../External/StripLooseAll.lean) 进一步保证同一主表至少半数行同时对所有 Ok 行满足双向 Safe。无需预选替代表。Safe 的约束仍以锚点相等和层差等条件为前提，不保证这些条件出现，也没有断言保留子表仍为 live。

**替代见证的适用范围**　[StripLooseKey.group](../../External/StripLooseKey.lean) 将每行各自选取的真实锚点见证按 token 分组。同组满足 [StripLooseLive.total](../../External/StripLooseLive.lean) 所需的 Loose 条件。[IslandPortRatioReplica.shadow](../../External/IslandPortRatioReplica.lean) 则验证低位替换仍可保留三层编码投影和一对共同的早期奇步总数。替换值未证明能沿实际后段到达原落点，不能直接作为分组见证。

**矩形见证的整列分离**　[ForestTriBlock.apart](../../External/ForestTriBlock.lean) 证明，两表指定行的高、中层高度分别相同，高层标签相同，中层高位词相同，而高层左落点不同时，两表整列的高层左落点集合不交。[ForestRectBlocks.packing](../../External/ForestRectBlocks.lean) 因此从一个矩形选出 ⌊√n⌋ 张见证表，合计至少 ⌊√n⌋·2^⌊97B/100⌋ 个不同高层左落点。未证明不同行的矩形之间也满足该不交性。

[GuardLinkRect.prescribed](../../External/GuardLinkRect.lean) 对 n≥2^128、两层差均至少 9 的同一矩形，直接保护指定见证的高左与低右、高左与中右、中左与低右三组跨表落点，不需删行。证明利用交叉格子的真实见证。该结论没有覆盖任意两张表的全部行。[StripRectRows.sumBoxes](../../External/StripRectRows.lean) 给出跨行去重的矩形总面积，现有下界仍与容量相容。

[IslandPortRatioLimit.slack](../../External/IslandPortRatioLimit.lean) 证明当前单表深度分数加上行数下界的指数后，距离公共低位长度仍至少差 ⌊(n+1)⁶/40⌋。[IslandPortRatioChoice.spread](../../External/IslandPortRatioChoice.lean) 允许每个右端点任取一个合法代表。若每个代表在中低层之间的窗口至少锁住 m+⌊n/4⌋ 位，则至少 2^m 个右端点的前置低位余数互异。仍需独立的锁定位下界。

**逐行矩形与跨表限制**　[StripRectThrough.allRows](../../External/StripRectThrough.lean) 在反例假设下给出任意大尺度的共同三列。每行的原边属于一个完整矩形，左侧有 ⌊√n⌋ 个落点，右侧至少有 2^⌊n/4⌋ 个。sameCells 保证每格都能在保留该矩形的表中实现。unique 证明 n≥5000 时，固定三层高度和编码，同表至多实现一格。再次选格可能回到已有见证，不能直接将矩形大小逐轮相乘。

[GuardLinkBook.family](../../External/GuardLinkBook.lean) 在 n≥2^128、m≤⌊B/200⌋ 时，允许预选至多 2^m 张 Kept 表，主表至少一半行满足双向分离判据。该结论没有保证指定共享落点的行被保留。[IslandPortRatioLive.common](../../External/IslandPortRatioLive.lean) 表明同一行各列在公共低位范围的 diff 和 gap 相同，charge 对同一位置只计一次。[ForestLateTail.total](../../External/ForestLateTail.lean) 控制整表深层事件的总次数，允许重复命中。以上估计尚未排除所有矩形见证。

**三列与多张矩阵**　令 B=⌊(n+1)⁶/10⌋。[ForestLateClosed.forced](../../External/ForestLateClosed.lean) 证明，若有正整数反例，则在任意大的某些尺度上存在一张含 s≥2^⌊97B/100⌋ 行的矩阵，并可固定三列。对每一行，固定三层、三列各自的时钟与余数标签，以及中层高位词，把可共同实现的高层左落点与低层右落点记为一条边。每条边都来自[同一族中的某张矩阵](../../External/StripTriNetwork.lean)。每个非孤立顶点的度至少为 M=2^⌊n/4⌋+1。

[ForestTriUnique](../../External/ForestTriUnique.lean) 证明固定上述编码后，同一张表至多实现一条边。[ForestTriRight.disjoint](../../External/ForestTriRight.lean) 证明基准表中不同行对应的右落点集合两两不交，因此合计至少有 sM 个不同右落点和 sM² 条不同边。这里的 s 行属于基准表，邻边可以由不同表见证。无法由此直接把所有替换同时拼进一张表。

[ForestLateCapacity.bound](../../External/ForestLateCapacity.lean) 给出右落点并集基数至多 2^(B−1)。该模块的 compatible 证明 2^⌊97B/100⌋·(2^⌊n/4⌋+1) ≤ 2^(B−1)。目前这项合计下界与可用空间相容，尚未得到实际轨道上所需的矛盾。

**首次到达后的分离**　[ForestLateList](../../External/ForestLateList.lean) 和 [ForestLateCount](../../External/ForestLateCount.lean) 将观察至 T 步需要计数的系数比压到至多 7(2T+1) 个。[ForestLateJoint](../../External/ForestLateJoint.lean) 对同一行的高层左落点和低层右落点同时控制所有二次幂窗口，要求层差至少 9。取 0≤t≤⌊48B/100⌋、L=2^t、K=2^(⌊51B/100⌋−⌊48B/100⌋+t)。两臂各自在 0 到 L 步中任选比较时刻，若各自在此前每一步的值均至少为 2KL，则比较时的距离严格大于 L。这个条件允许首次越过高度门槛的那一步。[ForestLateFree.distance](../../External/ForestLateFree.lean) 另证明前 ⌊96B/100⌋ 步内距离严格大于 2^⌊B/300⌋，不需额外的轨道高度假设。

[ForestLateTable](../../External/ForestLateTable.lean) 和 [ForestLateSelect](../../External/ForestLateSelect.lean) 在筛选后保留原大表见证。每行每列仍由相邻整数出发，左右首次到达前的奇步数 a、b 满足 层号+min(a,b)+2 ≤ B+2(a+1)(b+1)，见 [ForestLateJoint.adjacent](../../External/ForestLateJoint.lean)。

**同步时钟与相位进位**　[ForestBucketOrder.forced](../../External/ForestBucketOrder.lean) 在保留严格行序、跨层收缩和真实落点的同时，排除各时钟类别中度数不足的边。[ForestBucketCarry.trim](../../External/ForestBucketCarry.lean) 再按每列两臂各自的相位进位筛选，行数损失因子至多为 2^(3(n+1))。这里的类别标签由首次到达时刻、奇步数和相位进位构成，与轨道是否收敛是不同的概念。

[ForestBucketGrid.forced](../../External/ForestBucketGrid.lean) 证明，若存在反例，可在任意大的某些尺度得到上述有序矩阵。对任一高低列对，各行的真实配对都在同一时钟与进位类别的核心中，且每行在自己的重叠词子图内仍有最低度保证。不同的行可以具有不同的重叠词。若有 s 行，类别核心至少含 s·(limit+1) 条边。不能推断这些邻边都来自矩阵的其他行。

[GuardDualShift.interval](../../External/GuardDualShift.lean) 利用跨层收缩控制有理斜率窄带中的行数。层差至少 d，b>0 且 48a≤b·2^d 时，位移 b·低层右落点−a·高层左落点落在长度 W 的指定区间内的行数至多为 ⌊24W/(b·2^d)⌋+1。应用此估计还需控制实际所需窄带的总数和宽度。

**左右落点的同步矩阵**　[ForestCoreFilter](../../External/ForestCoreFilter.lean) 在提取共同前缀前，先去掉一号会话跨层二分图中被剥离的边。[ForestCoreMatrix.forced](../../External/ForestCoreMatrix.lean) 证明，若有反例，则无穷多个尺度上存在矩阵，每列在所有行共享层号、左右首次到达时间与左右奇步数。每个高低层对的高层左落点与低层右落点，在同一张图的核心中形成匹配。若有 s 行，核心至少有 s(degree+1) 条边。这里的度数统计整个核心，额外邻点未必来自所选矩阵。

[ForestCoreGrid.forced](../../External/ForestCoreGrid.lean) 进一步固定高位与取整余项，保留原行的配对条件。[GuardDualOrder](../../External/GuardDualOrder.lean) 给出全部列、两臂共享的严格行序。记 B=height n、w=bits n、F=extraFee n+fee n。行数 s 满足 2^w < (s+1)·2^F。对层差 d≥3 且 s≥3，[ForestCoreContraction.bound](../../External/ForestCoreContraction.lean) 给出 2^(d−3)·(s−2) ≤ 2^B+1。该文件的 compatible 证明取 s=2^(B−d) 同时满足这两条数值不等式，指数减法在自然数中截断。尚未证明这样的 s 能实现全部轨道约束。[GuardDualHalf](../../External/GuardDualHalf.lean) 另取至少一半行，将任意两行的跨层间距比限制到 24·2^(−d) 以内。

[ForestCoreMask.forced](../../External/ForestCoreMask.lean) 证明，若有反例，则任意大的某些尺度上，能从每组挑出一个不同的落点命中由相邻收敛状态变化生成的名单。[IslandPortRatioBest.count](../../External/IslandPortRatioBest.lean) 则允许各组自行选列，对至少一列左右奇步差不超过 Q 的组使用更高精度计数。尚无足以排除全部组的上界。

**同一批路径的左右首次到达**　[ForestDualFilter.retain](../../External/ForestDualFilter.lean) 在抽取前剔除右邻异常项。下文 stamped 的每一列现在都属于 [both](../../External/StripGateDual.lean)。左右两臂均在 6j 步内首次到达同一门槛，左落点收敛，右落点不收敛。[ForestDualLock.locked](../../External/ForestDualLock.lean) 同时给出同一组内所有层对的相位重叠关系。[ForestDualWitness](../../External/ForestDualWitness.lean) 保存每列的真实右落点、相位与时钟。

下文记 J=(n+2)⁶，R=tight n，w=bits n。一个右落点在所有来源层中至多对应 6J+1 个奇步数，每个奇步数最多给出两个右相位，每个右相位最多容许四种左相位。[ForestDualRight.support](../../External/ForestDualRight.lean) 由此得到与 R(n+1) 个左相位对应的不同右落点至少有 R(n+1)/(8(6J+1)) 个。这里计数的是指定门槛下与所选边界相联的落点。

[ForestDualTriple.forced](../../External/ForestDualTriple.lean) 进一步证明，若存在反例，则在任意大的某些 n 上可以选取 ⌊R/(1+8(6J+1))⌋ 组。不同组的左侧下门槛落点集合、左相位集合和右侧首次落点集合分别两两不交。每组有 n+1 个不同左相位，组内右落点允许重复。由 [ForestDualTripleCost.rows](../../External/ForestDualTripleCost.lean)，组数至少为 2^(w−8⌊log₂(7J)⌋−8)。这个结论允许右侧轨道以后合流，仍未推出矛盾。

[ForestDualMatrix.forced](../../External/ForestDualMatrix.lean) 证明上述三类互斥与 [GuardPackClock.synced](../../External/GuardPackClock.lean) 在同一批尺度上成立。同步矩阵的存在性结论没有标明原组索引，不能直接对同步后的每一行套用原组的右侧相位和落点关系。

**同一批路径的落点与相位**　令 H=(n+1)⁶，J=(n+2)⁶，d=⌊H/100⌋，w=⌊H/10⌋−⌊216d/1000⌋。[ForestDualPacking.forced](../../External/ForestDualPacking.lean) 证明，若存在反例，则在任意大的某些 n 上，可以同时取 R=[tight n](../../External/ForestDualGate.lean) 组，每组 n+1 条路径。各组的低门槛落点集合两两不交，所有 R(n+1) 个归一化相位标签互异。组内共享前缀结构，组间可以使用不同的整数。

[相位容量](../../External/ForestDualBounds.lean) 给出 n≥2^128 时 R(n+1)≤2^(w−1)+1。[预算估计](../../External/ForestDualCost.lean) 给出 2^w < (R+1)(n+1)(J+1)⁴·12J，同时 R(n+1)≤2^(w−1)。因此指数尺度一致，单靠这两项计数仍无矛盾。这里比较的是相位标签数，不能把它解释为实际反例数。

[ForestDualCover.sufficient](../../External/ForestDualCover.lean) 给出了通向 FinalBound 的充分条件。对所有充分大的 n，预先选出一份低门槛落点名单和一份相位名单，每份至多 R(n+1) 项，使每个符合条件的完整组至少有一条路径命中其中一份名单。名单可随 n 变化，须对该尺度的所有组同时有效。这个覆盖命题尚未证明。

**普通收敛点的对照**　[ForestDualControl.comparison](../../External/ForestDualControl.lean) 无条件给出所有充分大的 n 上恰好 R(n+1) 个普通收敛点，其下门槛首次落点各异，且从各自首次到达起的 d+1 个状态集合两两不交。该数量已达到上述双重计数预算。对照没有给出共同前缀或永久异色的右邻，不能据此断言联合条件相容。

**同一门槛下的多组首次到达**　[ForestGatePacking.forced](../../External/ForestGatePacking.lean) 证明，若有反例，则对任意大的某些 n，令 H=(n+1)⁶，可取 2^⌊H/40⌋ 组。每组有一个整数 y 和 n+1 个不同层号 j∈[H+1,(n+2)⁶]。每个低位前缀 y mod 2^(j+1) 都收敛，右邻都不收敛。左臂至多 6j 步首次到达不超过 2^⌊H/10⌋ 的值。同一组的不同左臂从起点直到各自首次到达后 ⌊H/100⌋ 步均不相交。组间只断言从各自首次到达算起到第 ⌊H/100⌋ 步的状态集合不相交。不同组可用不同 y。本定理不需要额外的非小量假设。

[ForestGateTrim](../../External/ForestGateTrim.lean) 先同时剔除预定落点名单命中的点，证明代价可和。[ForestGateHistory](../../External/ForestGateHistory.lean) 在六次幂区间内提取多次真实访问。[ForestGateUniversal.forced](../../External/ForestGateUniversal.lean) 再证明同一批 n 能避开任意大小至多 2^⌊H/20⌋ 的名单，见证可随名单改变。[ForestTracePack.pack](../../External/ForestTracePack.lean) 按照已经占用的状态反推需要剔除的起点，逐组构造。这一计数仍允许更晚合流，也没有超过可用落点数量。

**有限未匹配与永久边界**　对 0≤x<2^(j+1)，比较 x 与 x+1 在 j+1 步的轨道值和累计奇步数。只要两项中至少一项不同，就把 x 计入 Lⱼ。令 bⱼ=|Lⱼ|/2^(j+1)。[ForestLiveFloor.bound](../../External/ForestLiveFloor.lean) 和 [ForestLiveRate.bound](../../External/ForestLiveRate.lean) 证明对所有 j 有 1/8 ≤ (1+⌊√j⌋)bⱼ ≤ C。下界来自偶数类的条件存活概率，上界把所有低位前缀分组，选取例外质量小的层并控制平均奇步差。故只统计 Lⱼ 无法得到可和上界。

令 sⱼ 为 [2^j,2^(j+1)) 中左侧收敛、右邻不收敛的个数除以 |Lⱼ|。分母包括下半区间。由 [ForestTurnRate](../../External/ForestTurnRate.lean) 和 [ForestTurnShare](../../External/ForestTurnShare.lean)，原边界项等于 2sⱼbⱼ，且无条件趋零。[ForestTurnBlocks.criterion](../../External/ForestTurnBlocks.lean) 证明全称收敛等价于先把 sⱼ 在每个 [q²,(q+1)²) 内求和、除以 q+1，再对 q 求和所得级数收敛。所需的级数收敛性仍未证明。

[IslandPortLowShare.criterion](../../External/IslandPortLowShare.lean) 进一步允许把分子限制到以下边界点 y。对每个 t≤2j+1，若从 y 的第 t 步再走 n 步到达不超过 2^⌊j/10⌋ 的值，则后面 n 步中奇步数必须大于 j。该结论不限制 n 的大小。只计满足此要求的边界后，占比除以 1+⌊√j⌋ 所得级数可和仍等价于完整猜想。

**小量条件的范围**　对 DepthPool.pool 的任意逐层子集 P，[ForestSmallPrefix.iffBound](../../External/ForestSmallPrefix.lean) 和 [ForestSmallFraction.criterion](../../External/ForestSmallFraction.lean) 把任意至多 q² 层总质量为 o(q) 的一致估计，等价地写成前 q² 层质量为 o(q)，或前 q² 层 |Pⱼ|/|Lⱼ| 的平均值趋零。该条件本身不保证质量级数收敛。若它失败，[GuardMassCube.forced](../../External/GuardMassCube.lean) 能从 P 中提取具有固定高位数字及任意有限维加法立方体前缀偏移的子集，且该子集仍不满足小量条件。

**任意有限层集的无条件上界**　记 aⱼ = |Pⱼ|/2^(j+1)，P 为 [ForestCombined.P](../../External/ForestCombined.lean)。[ForestSparseMass.bound](../../External/ForestSparseMass.lean) 给出与层集位置无关的常数，使任意至多 q² 层的 aⱼ 之和不超过常数乘 (q+1)。证明将 [GuardPeelRank.rank](../../External/GuardPeelRank.lean) 应用于只保留给定层的子集。若一个点的后代权超过线性门槛，就会产生超过 q² 个不同后代层，与子集大小矛盾。这时可以对整个子集应用双向弱点质量上界。

[ForestMassTail](../../External/ForestMassTail.lean) 证明存在固定 L≥0，对每个正整数 q，aⱼ>L/q 的层数少于 q²，因此 aⱼ 趋于零。[ForestCubeMass.paid](../../External/ForestCubeMass.lean) 证明 ∑ aⱼ³ 收敛。这些结果均不依赖存在反例的假设。若要用 [ForestCombined.survives](../../External/ForestCombined.lean) 排除反例，仍需证明有效参数下 ∑ aⱼ 收敛，或给出其他矛盾。这里的质量不同于整个反例集合的密度，也不同于 CoverProgress.support。

[ForestIteratedPaths.forced](../../External/ForestIteratedPaths.lean) 进一步允许先指定任意有限轮数和路径参数，再选定筛选门槛。每轮保留下来的点都在上一轮集合内具有分离前缀和跨层分离路径。尚未证明这种结构可以在同一有限截点下无限持续。

**同一点的祖先、后代和分离路径**　[ForestCombined.P](../../External/ForestCombined.lean) 在 S 中删除端点重数和低奇点估计的例外，再依次取 [StripFanCore](../../External/StripFanCore.lean) 和 [IslandPortWeightCore](../../External/IslandPortWeightCore.lean) 的逐层稳定集合。若有反例且时钟与字典有效，则 P 的质量不可和。对于任意固定轮数，每轮都允许重新选择合法覆盖，充分大截点下仍有点通过各轮双向筛选。[ForestInducedPeel.budget](../../External/ForestInducedPeel.lean) 给出累计删除代价。逐层稳定针对两类合流筛选，双向筛选只保证固定有限轮。

[ForestForkPaths.forced](../../External/ForestForkPaths.lean) 令 D≥384、M=2^⌊D/384⌋，正整数 m,r 满足 m²r≤M。若有反例，则对任意给定起始层，充分大截点下的每种合法选择都存在一个更高或等高的来源，拥有至少 m 个相互分离的未选中前缀。在相距至少 2D 的 m 个后代层各可选 m 个实际输出。这 m² 个输出各自前 r 步中满足 Safe 的时刻所访问的状态集合两两不交。Safe 要求此前每个奇数状态 z 满足起始输出 ≤ M(3z+1)。发生足够大的下降或超出时限后仍然允许合流。

[ForestCoreClique.forced](../../External/ForestCoreClique.lean) 在另一组核心来源中给出任意大的分离前缀族。每对前缀若在指定时钟相遇，就有大量真实来源经历奇步下降。这里没有断言这种相遇必然按时发生。[ForestWeightDrop.portion](../../External/ForestWeightDrop.lean) 另按加权核心中的实际来源频数估计固定合流组内避开下降的比例，不能直接将一个合流组的界加到所有组上。

**任意子集上的双向限制**　[ForestRealHub.forced](../../External/ForestRealHub.lean) 证明，若有反例，对每个符合容量限制的真实目标计划和固定门槛 R，充分大截点下的每种合法真实覆盖都留下同一点，其未选中入权和出权均超过 R。[GuardMissInduced.cap](../../External/GuardMissInduced.lean) 更进一步。沿用原集合 S 的合法选择，对任意 U ⊆ S，只计两端都在 U 内的未选中对。对任意 R≥0，入权或出权不超过 R 的点，其归一化总质量至多 8·capital(D)·(R+B)，B 与截点、选择和 U 无关。若 U 的累计质量趋于无穷，这些点对固定 R 的质量占比趋于零。这里的占比是各层归一化后的累计质量之比。它不保证同一个点对全部截点和选择都成立。

**未选中前缀对的双向计数**　[GuardMissPair.exchange](../../External/GuardMissPair.lean) 对相同的一批未选中远距离前缀对，分别按终端和前缀归一化求和，得到完全相等的总量。对每个点取入权和出权中的较小值，再按层归一化求和，记为 B。令 M 为同一集合的累计质量，D 为已有预算。[GuardMissMenu.lower](../../External/GuardMissMenu.lean) 给出与截点和合法选择无关的 L，使 M² ≤ 8·capital(D)·(B+LM)。若能沿无界截点列找到合法选择，使 16·capital(D)·B ≤ M²+RM（R 固定），则可推出完整猜想。此上界尚未证明。

[IslandPortRealCover](../../External/IslandPortRealCover.lean) 允许各前缀在不同时间到达同一计划指定的目标集，须满足时限、目标集大小和途中奇数状态的下界。[StripPostClock.necessary](../../External/StripPostClock.lean) 对剔除可和例外后、在指定时钟内相遇的另一组前缀，给出相遇前必须出现的下降。两个定理各有自己的时间和筛选条件，未覆盖任意晚的相遇。

**可预测部分的跨尺度上界**　[ForestMenuEnergy](../../External/ForestMenuEnergy.lean) 在同一集合 S 中删去早遇例外和预先指定字典捕获的例外。固定符合容量限制的字典和有效截止参数后，若有反例，S 的归一化质量仍不可和。记截点 H 前的质量为 M，远距离前缀的倒数费用之和经归一化加总为 F。[平方估计](../../External/GuardTwinEnergy.lean) 与[近距离估计](../../External/StripHarmonic.lean) 合起来给出 M² ≤ 4·capital·(F + 97M)。

[ForestMenuExtract.uniform](../../External/ForestMenuExtract.lean) 对每个终端按层号区间 [2^(30m), 2^(30(m+1))) 分组。在 m≥3 的非空选中块，取该块最晚的 S 前缀为局部终端，选一个共享标签。除局部终端外，选中的前缀均须命中该标签对应的表。窗口宽 2^(5m)，按窗口宽度取余分组后，[每块权重](../../External/ForestMenuLocal.lean) 至多 (m+2)/2^m。小层号的开销另计。跨块总权重有统一上界 L。

[ForestMenuResidual.compare 与 sufficient](../../External/ForestMenuResidual.lean) 因此给出 F ≤ 未选中远前缀的归一化总权重 + L·M。只需在无界截点列上令未选中部分 ≤ R·M，其中 R 固定，选择可随截点和终端变化。尚未证明有这样的选择。单独证明能命中一些前缀仍不足以得到该上界。

**同一批迟到来源的联合限制**　[ForestTwin.survives](../../External/ForestTwin.lean) 证明，若有反例，对任意 K 和满足正值、倒数可和条件的 A，筛选后的来源质量仍不可和。[ForestTwinCost.returns 与 delay](../../External/ForestTwinCost.lean) 同时限制这批点。沿最早祖先的后代可找到同一时间块、同一奇步差档的多次访问，另有六次幂区间内的近期访问。两组见证未必相同。对层差 w≥96 且 j≤w⁸ 的低位前缀，排除的相遇时钟满足 m≤j+1+w 且 t+(j+1+w−m)<2^⌊w/48⌋。此处 m 用于第 j 层整数，t 用于前缀。最终相遇仍然可能。

**截止与总量**　[IslandPortSquareClock](../../External/IslandPortSquareClock.lean) 允许取 A(m)=(m+1)²，使截止相对层号 h 的延长量达到约 √h/(log h)²，截止前质量可和。[ForestSandwich.iffBound](../../External/ForestSandwich.lean) 把 fast 集合的质量可和性与最早祖先加权得分在无界截点列上有界联系起来。[GuardRatioHarmonic.paid](../../External/GuardRatioHarmonic.lean) 对符合范围条件的集合，证明此前前缀访问的 1/(1+奇步差) 累计值不超过固定 R 的来源质量可和。该估计随 R 变化，不能直接令 R 趋于无穷。[ForestTwinCost.sufficient](../../External/ForestTwinCost.lean) 所需的迟到来源累计成本上界仍开放。

**随层号增长的奇步差门槛**　[ForestFast.forced](../../External/ForestFast.lean) 将可和例外从截止前和截止后的计数中同时删去。对第 j 层被计入的来源，令 m=⌊log₂(j+1)/4⌋，其奇步数差 g 必须大于 ⌊2ᵐ/(2(m+1))⌋−1（自然数截断），并满足 (g+1)⁵>j。[ForestFast.sufficient](../../External/ForestFast.lean) 给出同一单调截止函数下的两项充分条件，两项上界都尚未证明。

**按奇步数差与截止层分解后代质量**　[ForestDichotomy.forced](../../External/ForestDichotomy.lean) 对任意单调截止函数 T 和固定自然数 K 给出反例必须满足的二分。记 g 为父点两臂在读完其低位前缀后的奇步数差绝对值。以下两种情形至少一种发生。

- 在最早出现的合格祖先中，截止层及以后的高差后代（差大于 K）累计条件质量除以 1+g 后没有统一上界。祖先和求和上限可以随目标值变化。
- 对任意预设 C ≥ 0 和短扩展宽度 w，每个充分晚的显式分段都有一个壳层。对每个精度 64 ≤ L ≤ 1024，可在这一层选择相应网格。对网格中的每个父点及其全部 w 位扩展，在同一个 T(h) 之前，仅奇步数差大于 K+⌊√(1+g)⌋ 的真实后代就贡献超过 C(1+g) 的条件质量。同时 [加权返回量](../../External/GuardWalkWeight.lean) 也超过 C(1+g)。

**短前缀的累计质量与长前缀的可达比例**　[ForestMassGrid.forced](../../External/ForestMassGrid.lean) 允许预先固定 C ≥ 0 和短前缀宽度 w。在反例假设下，每个充分晚的显式分段内都有网格，其每个入选点 x 的全部 2ʷ 个扩展，都能在各自有限截止前累积超过 C 的真实后代条件密度。根点可依赖 C 和 w。[ForestDecay.bound](../../External/ForestDecay.lean) 给出同一来源池上可调的长扩展比例上界，无需另删例外。

**完整扩展宽度的线性上限**　[GuardRankGap.merge](../../External/GuardRankGap.lean) 对每个 m 位前缀给出一个 77m+4 位扩展，使这一余类中的每个 y 都满足 y 和 y+1 在 78m+4 步后合流，且奇步数相同。因此 h 层完整分支宽度严格小于 77(h+1)+4。这个单一缺口适用于所有前缀，没有可和例外。取 m=h+1+b，分别处理 2ᵇ 个中间前缀，[ForestHoles](../../External/ForestHoles.lean) 给出长度 b+77(h+1+b)+4 时至少 2ᵇ 个缺失标签。此界对应的比例仍然很小。

**长扩展的可达比例与预测限制**　令 i=⌊log₂ h⌋，W₀=(2^(i+1)·(i+1)³)²−(h+1)。[ForestProfile.forced](../../External/ForestProfile.lean) 在反例假设下给出同一网格的两项性质。每个入选来源的 k 位扩展全部存在，但任意 W ≥ W₀ 时，能在 DepthPool.pool 中实现的 W 位扩展比例严格小于 1/(i+1)。在 64 位精度下，即使允许 2^(39B) 个预测器，也不能覆盖整张网格的 B 个偏差坐标。

**同一来源的分支上下界**　[ForestGap.forced](../../External/ForestGap.lean) 在反例假设下对每个充分大的显式段 k 选出壳层 h 和超过 2^(h+1)/(h+1)² 个真实来源。每个来源在 DepthPool.pool 中有所有 k 位扩展，但在 (h+1)⁴ 位中至少缺少一种扩展。缺失按 Ext 定义，允许任意 j > h+(h+1)⁴。该限制仅针对指定的来源池。两个宽度不同，尚无矛盾。

**删去可和例外后的分支树**　[BandClean.twice](../../External/BandClean.lean) 与 [BandGrid.forced](../../External/BandGrid.lean) 允许事先指定任意例外集 E，只要求 ∑ₕ |E(h)|/2^(h+1) 有限。若有反例，在每个充分靠后的[显式分段](../../External/GuardBloomBands.lean)内，仍可选到避开 E 的完整树及满足两项覆盖下界的网格。整棵树每一代都避开 E。起始段可依赖 E。网格中不同来源可以使用不同的局部参数集合。

**共同截止层与局部异色集**　[TreeLate.forced](../../External/TreeLate.lean) 将持续分支和局部计数放在同一批起点上。若有反例，无穷多个 h 各有一个 H > h 和一组参数 t ∈ T，满足 8(h+1)²|T| > 2ⁿ。任取 t,u ∈ T，起点 r+2ⁱt 和 r+2ⁱu+1 的轨道在任意两个时刻都不会相遇。每个左起点又属于 [共同截止树](../../External/GuardBloomGrid.lean)，分支位数为 level H，深度为 level H+1。

[TreeGrid.forced](../../External/TreeGrid.lean) 将真实异色前缀树和多深度偏差计数放在同一批来源上。反例会迫使任意预设有限分支宽度与深度下的联合覆盖数超过 2^⌊h/256⌋。[TreeGrid.sufficient](../../External/TreeGrid.lean) 给出相应的上界目标，尚未无条件证明。

[LadderGoal.criterion](../../External/LadderGoal.lean) 将需要控制的壳层从 12h < 5T 缩至 23h < 5T。其余壳层在原测试范围内的质量对所有窗口长度一致趋零。[MovingGoal.integer](../../External/MovingGoal.lean) 另给出只检查 h < T.log2 的等价判据，允许自由选取窗口长度。它没有给出对数截断以上的一致尾估计。

[MeshCriterion.criterion](../../External/MeshCriterion.lean) 提供另一条路线。只要能在任意晚的合格壳带找到共同深度，使两侧都到达小值、但截至该深度仍未相遇的相邻轨道占比之和任意小，就能推出全收敛。此上界仍未证明。

[端点匹配](../../External/DisjointMatching.lean) 给出假设存在反例时的必要条件。在许多壳层中，必须同时存在大量左右端点均不重复的真实异色配对。选择半尺度后还可以让不同壳层的端点互不重用。[ClockPencil](../../External/ClockPencil.lean) 进一步要求每个选定层中超过 2^⌊h/4⌋ 条匹配边共用精确整数直线，并可选取共用两侧绝对时钟及奇步总数的来源。容量上界仍待证明。

[SeriesPencil](../../External/SeriesPencil.lean) 把半尺度匹配的严格下界提高到 2^⌊h/3⌋，并把截距约束回推至相邻来源。[DepthTransition](../../External/DepthTransition.lean) 另给出固定低位的来源类中，两侧归一化误差之差在不同下降深度必须具有的取值数量。两者都是假设有反例时的必要条件。

[LiftResolution](../../External/LiftResolution.lean) 还给出正整数的显式测试族，说明有限轨道条件本身就容许大量不同的误差值。该族并未证明存在反例。

GuardArmMeter 的每次检验只用有限整数运算。即使通过许多组参数，也不能直接消去对所有 H 的要求。其他等价判据与计数进展见[研究进度](STATUS.md)。

## 完整验证与外部定理

运行 `bash scripts/verify_full.sh` 同时检查核心和 [Mazur 正下密度接入](../../External/README.md)。该维护命令使用统一工具链并从源重建依赖。日常检查请运行 `bash verify_path.sh` 复用外部对象。[Density.lean](../../External/Density.lean) 直接导入上游定理和重新编译的本地归约。其 `CollatzDensity.convergenceFromSparse` 只要求终点遗漏稀疏性。`sparse_iff_convergence` 说明这一剩余条件本身等价于全称猜想。

## 核心工程本地验证

在 Linux 上安装 elan、GNU coreutils 和 Python 3.11 或更高版本，在仓库根目录运行

```bash
lake build
bash scripts/verify.sh
```

Lean 版本由 lean-toolchain 固定，首次使用 elan 可能需要下载工具链。以上两条命令只验证核心模块，不要求 Mathlib。执行 `bash scripts/clean_verify.sh` 可在不复制 .lake 的临时副本中重建和审计，保留原构建缓存。GitHub 工作流从仓库根目录启动。

- [统一入口](../../CollatzResearch.lean) 导入全部核心证明。新证明放在 Proofs 中并在入口显式导入。
- [快照](../../Snapshot) 保持原文件名与原 import。清单 [Snapshot/snapshot.sha256](../../Snapshot/snapshot.sha256) 用于检出内容变化。更新快照时需同时复核清单、入口和 Lake 模块列表。
- [公理检查](../../Audit.lean) 遍历导入环境中的项目模块，拒绝本地公理，检查定理和安全定义的传递依赖，包括生成的辅助定理。编译器内部不安全辅助声明的处理见审计报告。仅允许 propext、Classical.choice、Quot.sound。箭头前提和定理参数不会被当成公理。检查不能代替人工核对定义和量词。
- [形式化进度](STATUS.md) 区分已编译、外部输入和开放问题。[模块目录](MODULES.md) 列出源码声明。[笔记索引](../history/NOTES.md) 保留本地笔记名称，未附原稿。

## 审计与复核

[审计后修复](../audits/RISK_FIXES.md) 记录最新接口和剩余前提。[初审总览](../audits/AUDIT.md) 记录首次修复、检查范围和未证明的条件。另见[定义](../audits/AUDIT_DEFINITIONS.md)、[数学语义](../audits/AUDIT_SEMANTICS.md)和[证明链](../audits/AUDIT_CHAIN.md)。完整验证会生成 .lake/audit/theorems.tsv。修改模块后先运行 lake build 和 lake env lean Audit.lean，再用 python3 scripts/audit_index.py --update 更新模块目录，最后运行 bash scripts/verify.sh。

## 从两个等价判据读起

[TripleRigidity](../../Snapshot/TripleRigidity.lean) 中的 TriplePath.collatz_iff 使用普通步。它要求所有 24k+3 和 24k+4 最终相遇，允许错时。[GateTest](../../Snapshot/GateTest.lean) 中的 GateTest.equivalent 使用快捷步，在指定门槛检验首次落点的新重合。

[Bridge](../../Proofs/Bridge.lean) 逐点证明两种“到达 1”定义等价，并正式连接两个判据。在本目录中可通过以下命令查看签名。

```bash
lake env lean --stdin <<'LEAN'
import CollatzResearch
#check CollatzResearch.ordinary_iff_shortcut
#check CollatzResearch.gates_iff_pairs
#check CollatzResearch.heightIteration
LEAN
```

[HeightIteration](../../Proofs/HeightIteration.lean) 将峰值计数的单轮误差界迭代到任意有限轮。它显式保留永久遗漏和统一误差，不能用它推出反例密度为零。

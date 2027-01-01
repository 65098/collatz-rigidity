# 从考拉兹猜想反查证明链

2026-12-28。核对了下列 Lean 定义、定理签名和关键证明中的实际调用。此处的链条按数学用途组织，不是所有生成声明的依赖清单。初审后的增量验证已从公开源码重编 Mazur 的反例正下密度结果，未重新核实全部外部研究。下列“缺口”指当前工程未给出该步骤，不能据此断言外部研究也没有结果。

## 目标和两个已证归约

全称目标是对每个正整数 x，存在自然数步数 i 使轨道到达 1。两个步进版本通过 [ordinary_iff_shortcut](../../Proofs/Bridge.lean) 逐点等价。零步允许，零起点不在全称目标内。

| 可用于推出目标的 Lean 结果 | 所需输入 | 目前的实际依赖 |
|---|---|---|
| [TriplePath.collatz_iff](../../Snapshot/TripleRigidity.lean) 的反向 | 每个自然数 k 的普通轨道 24k+3 和 24k+4 相遇，两侧步数可不同 | 由 hitOrbit 提取 hits 标签相等，再由 rigidity8、allEdges、SignEdges.rigidity 等推广 |
| [GateTest.equivalent](../../Snapshot/GateTest.lean) 的正向 | 每个满足 (B+1)%4=3 且 (B+1)%3≠0 的 B 都有 GateTest.Live B | live_iff 将其转为 B+1 严格下降，easy 和 forUnit 处理其余情况，再作强归纳 |
| [CollatzResearch.gates_iff_pairs](../../Proofs/Bridge.lean) | 上述任一全称输入 | 直接组合前两条等价式及普通步与快捷步的等价性 |

**两个全称输入均未得到无条件证明。** 第三条由前两条推出，不能再用来独立验证其中一条的前提。GateTest.Live 表示存在新的门槛落点重合，FoldShell.live 是不收敛指示量，二者不可互换。CutCollision.Fresh 比较不同门槛，FirstClock.Fresh 比较同一时钟的首次相遇。

## 高度与覆盖路线

固定 N>0、区间 [N,2N)，记永久遗漏数为 P，深度 d 的终点遗漏数为 M，等时未覆盖数为 U。P 计入非平凡周期及其前驱，也计入永远不到 1 的无重复轨道。

1. [OptimalShell.optimal 和 count](../../Snapshot/OptimalShell.lean) 给出 M 的错时覆盖解释。候选起点可取闭区间 [N,2N]，候选所用步数不受 d 限制。原起点最多走 d 步。此处“最优”仅针对 Won 定义允许的证书。
2. [residualSplit](../../Proofs/ResidualMass.lean) 给出 M=P+暂时遗漏。暂时遗漏要求最终到达 1 且在 d 或更晚时刻高于 2N。[exactGap](../../Proofs/ShellBridge.lean) 给出 U=M+终点安全但缺少低前缀伙伴的起点数。故 P≤M≤U。两条等式的假设只需 N>0，不能把 [MultiCover.multi](../../Snapshot/MultiCover.lean) 中较强的预算估计无条件推广到任意区间。
3. [stabilizes](../../Proofs/ResidualMass.lean) 给出每个固定 N 存在依赖 N 的 D，使 d≥D 时 M=P。它没有给出 D 的可计算上界，不允许取 N=2^d 后直接声称 M=P。即使已经相等，也没有证明 P=0。
4. [ClassMerge](../../Proofs/ClassMerge.lean) 将等时新增匹配对区分为旧覆盖组内部、旧未覆盖组内部和两组之间。只有最后一类涉及状态不同的配对。配对按权重乘积计，新增覆盖按起点计。不能将二者等同或从总配对增量直接推出覆盖率。任意权重允许为零，含安全证书的类也可能总权重为零。
5. [heightIteration](../../Proofs/HeightIteration.lean) 是任意自然数序列在 fit、ratio 下的条件不等式。残项 floor+7·err 保留。未证明实际计数满足这两个逐层条件或残项趋零。

### 审计修复记录与剩余输入

初审发现一般集合的前缀正下密度不能直接用作任意稀疏子列上 [N,2N) 的密度下界。现已由 [DensityBridge](../../Proofs/DensityBridge.lean) 补齐考拉兹特有的转换。doubledLive 证明翻倍保持不收敛指示量，prefixShell 对每个 N>0 和自然数 m 证明

$$
\operatorname{badPrefix}(N) \le \lfloor(N-1)/2^m\rfloor + m P.
$$

badPrefix 仅计正整数中严格小于 N 的反例。shellLower 由 N≤c·badPrefix(N) 和 2c≤2^m 推得 N≤2cmP。convergenceFromShells 使用 m=2c 和 residualSplit 推出所有正整数收敛，**核心接口接收两项输入，外部扩展已证明第一项**。

1. density 要求若存在正反例，则存在固定自然数 c 和 N₀，对所有 N≥N₀ 都有 N≤c·badPrefix(N)。[CollatzDensity.density](../../External/Density.lean) 已证明此接口。由正实下界 r 取 c>1/r，并用 countPrefix 核对起点范围和严格截断。
2. sparse 要求对每个自然数 A、L，存在 N>L 及 d，使 A·MultiCover.tail N d N N<N。它允许依 A、L 选取尺度和深度，不要求对所有 N 成立。固定 N 的 stabilizes 不能给出此结论。取 A=2c·(2c) 且 L=N₀ 即与上面的壳层下界矛盾。

[ClockSafety](../../Proofs/ClockSafety.lean) 补上另一项语义核对。phaseClock、reversedClock 分别将 PhaseTransfer、ScaleVariance 与 OverlapShift 的迭代及奇输入计数接到统一时钟。coveredConverges 从 Covered 推出原起点的 GateTest.Converges，coveredSafe 仅在 H≥2 且已覆盖时给出 Safe H x 与 Low H d x 的等价。原起点自身的低前缀不能直接由伙伴的安全性推出。

## 原子表、反链和跨层路线

| 命题 | 需要保留的条件 | 尚缺环节 |
|---|---|---|
| [cutMass](../../Proofs/ClockTransfer.lean)、[freshTransfer](../../Proofs/FreshMass.lean) | 对固定源截断 Y、绝对时钟截断 D+v 与 D，要求 v<n、2^v·a<B。首次版本还要求 v<t | 扩至无限质量、窗口误差与跨层极限。v=t 不能直接套用 |
| [visitMass](../../Proofs/AntichainMass.lean) | 主线无重复，目标由同步源在共同深度产生，所列目标互异，每个事件蕴含命中 | 外部首落下界、截断上界和极限。不能据此处理周期主线 |
| [TernaryEnergy.iterate](../../Proofs/EnergyIteration.lean) | 对有限层逐层给出 layer 与 update | 已构造任意有限层的正尺度表，尚未取无限极限 |
| [cutEnergy](../../Proofs/AtomBridge.lean)、[poolBound](../../Proofs/PoolBridge.lean) | 前者需要 Tables、layers、源截断足够大，后者需要 Tables 及三进制区带。缩放常数 C 是自然数，未要求 C>0 | 以 C 作分母时必须另证正性。零表与 C=0 满足形式条件，不能由此得到非平凡上界 |
| [HeightPool.total](../../Snapshot/HeightPool.lean) | n>1，周期上界 f 在两段范围逐点支配奇源池 | 原先缺少缩放衔接，现有 PooledCertificate.certificate 对齐比例及周期。有限实例化已由 absolutePool 完成 |

[PooledCertificate](../../Snapshot/PooledCertificate.lean) 由 compare、atomDom、HeightPool.cap、JointEnergy.joint 和 tableEnergy 得到有限合并估计。[PositiveEnergy](../../Proofs/PositiveEnergy.lean) 以 PositiveTables 显式要求 C>0、Tables F C (k+1) 及逐层 layer。initialScale 证明 F(1,1)>0、C=3·F(1,1)，首层能量为 5·F(1,1)²。normalizedPool 据此得到

$$
9\cdot7^k M_{\mathrm{pool}}^2\le40 K\cdot4^D\cdot3^k.
$$

这里 n=3·3^k，M_pool 是 [n,3n) 上 HeightPool.weight 的总和，K 统计该区间内高度 2^(lo+1) 未获安全证书的点。M_pool 与上文的 M 定义不同。[TableConstruction](../../Proofs/TableConstruction.lean) 已证明 positiveExists，并在 absolutePool 中消去全部表格假设。该界对任意自然数 k、D、lo 成立。

其他最新快照各自控制不同量。[PackingEnergy.restricted](../../Snapshot/PackingEnergy.lean) 限定同一奇步数的类及长度 2^d。[JointEntry.oneFirst](../../Snapshot/JointEntry.lean) 在奇源、正切点时钟下将 EndKey 化为有限时间内存在首次合流。[PortalWeights.cert](../../Snapshot/PortalWeights.lean) 给出周期权表的正性范围、上界及 10000·predW≤13472·w。该系数比大于 1，不能单靠此式推出衰减。[PortalCount.cost](../../Snapshot/PortalCount.lean) 将权表用于模 3 非零源的定时逆像计数。entry 对首次合流前访问量的估计还要求无重复主线和指定时刻命中该点的见证。

此处三进制周期表的平方和与 [ClassMass.energy](../../Proofs/ClassMass.lean) 对有限等价类求得的平方和，定义域和归一化都不同。一个随层数收缩、另一个随深度增加，不能放在同一不等式里直接抵消。

## 外部依赖边界

[External/Check.lean](../../External/Check.lean) 对实际导入环境做依赖检查。CollatzDensity.convergenceFromSparse 的证明经过 Mazur 的 nonconvergence_positive_lower_density_of_counterexample、countPrefix 和 CollatzResearch.convergenceFromShells。此处无需把反例划分为非平凡周期和发散两类。CollatzDensity.sparse_iff_convergence 的反向利用全体收敛时永久遗漏为零，再用 sparseIff。这个等价式不提供稀疏性证明。

工作区笔记引用的 first_landing、fixed_cutoff、meet_above、controlled_descent 等未作为本工程已证声明接入。要使用这些结果，仍需核对上游版本、步进定义、密度类型、固定参数与极限次序，并完成本地形式化衔接。仅有等时主线的条件上界，还缺独立下界，且该路线单独不能排除非平凡周期。

## 跨类收益与门户计数的适用范围

[CrossBound](../../Proofs/CrossBound.lean) 进一步定量化 ClassMerge 中的混合项。对固定区间、固定高度与 d≤t，令 W 为总权重、Δ 为未覆盖权重从 d 到 t 的减少量。按时刻 t 的类 C 分组，令 a(C)、b(C) 分别为类内在时刻 d 已覆盖、未覆盖的权重。精确公式为

$$
X=2\sum_C a(C)b(C),\qquad
\Delta=\sum_{C\text{ 在 }t\text{ 有证书}} b(C).
$$

dropExact 用 remaining 保障自然数减法不丢失信息。crossUpper 无需权重正性即可得到 X≤2WΔ。crossLower 在区间内每个 Safe 见证权重为正时给出 2Δ≤X。原因是每个有证书的类中至少有一个见证在 d 时可自证，故 a(C)≥1。允许零权重见证时，Δ 可以增加而 X 为零。若要由此证明覆盖有足够增长，仍需独立给出 X 的下界。只有总平方和增长不够。

[PortalUnion](../../Snapshot/PortalUnion.lean) 中 Via 表示在首次同步 t 之前的 i<t 已到达指定值 a。lock 对无重复主线的两个此类见证给出相同的访问时刻和首次同步时刻，并给出各自奇步计数加偏移后相等，未断言偏移本身相等。whole 传递的是 Via。Early 另要求被筛选的起点模 3 非零，不能省去该限制。unionBound 对所有 a<R 的并集给出上界，无需假设这些集合两两不交。

[PortalMass.outlet](../../Snapshot/PortalMass.lean) 对长度为 2^d 的区间，计 Wₚ 个恰有 s 次奇输入、终点小于 Y 且终点满足 SomeEarly x R p 的起点。这里 p 限制从该终点到门户的访问时刻，并不限制最终同步时刻。假定主线 x 无重复，有

$$
10000^p\,2\cdot 3^s W_p^2\le R\cdot13472^p\cdot10^8(d+2)4^d.
$$

该式上界针对特定筛选集合。要用作壳层遗漏上界，还必须说明遗漏样本如何进入筛选集合，以及未入选样本和不同 s 的合计贡献。无重复假设也阻止将它直接用于非平凡周期。

## 指定时刻与整体质量

[JointEntryMass](../../Proofs/JointEntryMass.lean) 的 weightedEntries 对切点时长 d>0、偶源权重为零、与首次时刻无关的筛选，证明末端总计数恰为各首次时刻新增量之和。exactEntries 将正奇步数的情形接到 exactCount。不能把选取部分时刻的和替换为全部时刻的联合终点计数。

[WidePacking.pull](../../Snapshot/WidePacking.lean) 与 [PortalMass.outlet](../../Snapshot/PortalMass.lean) 给出的是指定条件下的容量上界。反例集合整体的正密度即使成立，也不直接给出指定无重复主线、时钟差与窗口内的命中量下界。若使用这条路线，仍需补上该传递，或另行控制可变时钟带来的重数。晚期出口和终点矩估计的解析论证没有作为公理引入。

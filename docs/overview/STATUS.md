# 形式化进度与后续任务

**发布候选复核**　已移除零引用的 DensitySquare.sufficient，保留 D、absorb 和否定该旧前提的 DensityFloor.square_obstruction。重编三个相关模块并重新全导入，2361 个库模块共 27470 个声明，含 22790 个定理声明。下文为分阶段历史记录。见[发布审查](../audits/RELEASE_AUDIT.md)。

**同一终点的乘法 Sidon 性**　令 A = (3/2)ᵈ。取固定终点 y，允许不同正奇三进单位起点在不同深度 r ≤ d 到达 y。[TreeSidon.actual](../../External/TreeSidon.lean) 在每条见证的总除二次数至多 h，且 y > 4·3^(2d)·A、y > 2ʰ·A² 时，证明这组起点满足无序两因子乘积唯一，允许重复因子。证明使用[前因子分离](../../External/TreeSidonGap.lean)及[偏移配对](../../External/TreeSidonOffset.lean)。[TreeSidonHeight.bound](../../External/TreeSidonHeight.lean) 以 x ≤ X 和 y² > 2·3ᵈ·X·A² 代替时钟和第二个条件。第一条件保留。三进增益和三重积的加强版仍为纸笔结果。

[TreeSidonEnergy.bound](../../External/TreeSidonEnergy.lean) 给出有限正整数集的通用结论。若不超过 X 的部分满足乘法 Sidon 性，所有权重非负且超过 X 的点权至多 δ ≥ 0，则非平凡乘积碰撞的有序加权总能量不超过 4δ·(∑ w)³。各终点分别满足 Sidon 性不能直接推出跨终点合并后的同一结论。

**同类出口的跨门槛比较**　固定 x 的合流类，令 D(N) 为该类中最低点至少为 N 的自然密度，U(N,d) 为该类门槛 N 的所有出口上 v_d 的和。[FloorTransferBand.fixed](../../External/FloorTransferBand.lean) 证明任意 N ≤ M、d ≥ 1 有 U(M,d) ≤ C·(D(N)−D(M)+U(N,d))。高部只需计算最低点落在 [N,M) 的来源。低部以较低门槛的末次出口分组，见 [FloorTransferLow](../../External/FloorTransferLow.lean)。[FloorTransferHigh.translate](../../External/FloorTransferHigh.lean) 证明把非单位奇点 z 换成 4z+1 时，原路径乘积权除以起点恰为新权的四倍。

令 dⱼ = ⌊(j−1)/4⌋+2。[FloorTransferBand.dyadic](../../External/FloorTransferBand.lean) 对所有 1 ≤ j ≤ k 同时给出 U(2ᵏ,dₖ) ≤ C·(D(2ʲ)−D(2ᵏ)+U(2ʲ,dⱼ))。[FloorTransferDepth](../../External/FloorTransferDepth.lean) 证明从小出口到大出口所需的步数足以抵消两时钟之差。[FloorTransfer.value 与 growth](../../External/FloorTransfer.lean) 将 Bⱼ = 2ʲ·(ln(4/3)·D(2ʲ)/2+U(2ʲ,dⱼ)) 与原逐类 Fₓ(2ʲ) 精确对齐，并证明 Bₖ ≤ C′·2^(k−j)·Bⱼ。常数与类、时钟及层差无关。见[跨层笔记](../floors/FLOOR_TRANSFER.md)。

**临界时钟附近的未归一化总量**　[FloorCriticalLimit.limit](../../External/FloorCriticalLimit.lean) 对任意门槛序列 N 与其出口子集，若最终 (3/2)^t ≤ N·(3/2)^q 且 t/2^q 趋于无穷，则这些出口上的 v_t 之和趋零。该估计仍未控制乘上 N 后的量。

**出口反链和共同深度**　门槛 N 的出口 y 满足 y < N 且从 T(y) 起始终 ≥ N。令 E 是出口的任意有限子集，F 是低于 N 的 good 最低点中能在至多 d 次奇返回进入 E 的名单。[FloorExitFiber](../../External/FloorExitFiber.lean) 证明固定深度 d 的出口奇前驱形成反链，奇三进单位前驱的最低点属于 F。[FloorAtomAntichain](../../External/FloorAtomAntichain.lean) 与 [FloorExitMass](../../External/FloorExitMass.lean) 给出 d ≥ 1 时总前驱质量 ∑ v_d(y) ≤ C ∑_{b∈F} μ_b。

[FloorExitDyadic](../../External/FloorExitDyadic.lean) 取 N = 2ʲ，j ≥ 1，d = ⌊(j−1)/4⌋+2。所有出口的 StreamEdge.mass 均为 v_d(y)。令 h = j−1−d（自然数截断减法），每个 b∈F 满足 b ≥ 2ʰ。若 h ≥ 64，则 saved·∑_{y∈E} StreamEdge.mass(y) ≤ 15 C·ShellInput.cost h。这里尚缺乘以 N 之后的控制。

**同一最低点的奇轨道段**　[FloorBranchForest](../../External/FloorBranchForest.lean)、[FloorBranchSum](../../External/FloorBranchSum.lean) 和 [FloorBranchFinite](../../External/FloorBranchFinite.lean) 以各自侧枝支付同一最低点 b 对应的奇三进单位轨道点的倒数和，得到上界 Cμ_b。有限段要求第 1 至 j 个奇点互异。[FloorBranchCycle.bound](../../External/FloorBranchCycle.lean) 因而给出任意奇周期一整圈的倒数和上界 Cμ_b，其中 b 是环最小值且整圈只走一次。

[FloorBranchWindow](../../External/FloorBranchWindow.lean) 要求奇轨道全局单射。取出口 a、b 和时长 j 如下文出口高度约束所述，则 N·∑_{i=1}^j 1/Sⁱa ≤ C·shell(x,N)，其中 shell(x,N) 对同类的 N ≤ t < 2N 累加 tμ_t。任意 X 下，这段中不超过 X 的点至多有 C·X·shell(x,N)/N 个。

**各前缀的最低点计数**　[FloorPrefixForest](../../External/FloorPrefixForest.lean) 构造不同目标的高区首达来源。[FloorPrefixUnit.bound](../../External/FloorPrefixUnit.lean) 对不超过 X 的奇三进单位起点，给出最低点恰为 b 的个数上界 C·X·μ_b。[FloorPrefixOdd.bound](../../External/FloorPrefixOdd.lean) 和 [FloorPrefixAll.bound](../../External/FloorPrefixAll.lean) 将其扩展为任意正奇起点及任意正整数起点，常数分别为 6C、12C，均要求 good b。该条件包含 3 不整除 b。对 3 的倍数最低点，自然密度为零仍可能在有限前缀内有来源，不能直接使用后一上界。

**出口之间的高度约束**　[FloorPrefixPeak.bound](../../External/FloorPrefixPeak.lean) 对同类的多个最低点求和。[FloorRayPeak.height](../../External/FloorRayPeak.lean) 取门槛 N、2N 的两个出口 a、b，且 Sʲa=b。从 a 到 b 的奇轨道段含两端无重复，若其中第 1 至 j 个奇点均不超过 X，则 N·j ≤ C·X·∑ tμ_t，求和只取 [N,2N) 内与 a 同类的 t。若再有 3 不整除 a 和 Fₐ(2N) ≤ 2η，bound 同时给出 j > StreamEdge.depth b。

**出口后的有限时钟**　[FloorSlowExit.record](../../External/FloorSlowExit.lean) 对门槛 N 的出口 a，令 b 为 T(a) 的永久最低点。从 S(a) 到 b 的首次奇返回深度若为 J ≥ 59，可在前 59 个位置取第 r 个点 z，使其最低点也是 b、2z < 3b，且对每个 i ≤ J−r 都有 z¹⁰⁰ ≤ 2ⁱ(Sⁱz)¹⁰⁰。这里只控制到首次到达 b 为止。

**最低点密度下界和逐类一阶矩**　记 μ_b 为全轨道最低点等于 b 的自然密度。[FloorGoodDensity.classify 和 lower](../../External/FloorGoodDensity.lean) 证明 μ_b > 0 当且仅当 b 为奇数、3 不整除 b 且所有未来值均不小于 b。所有这些 b 同时满足 bμ_b ≥ c，其中 c > 0 与 b 无关。常数可取 1/(704C)，C 来自[有限森林](../../External/FloorGoodForest.lean)，系数 88 来自[调和极限比较](../../External/FloorGoodLimit.lean)。

[FloorGoodDensity.uniform 和 summable](../../External/FloorGoodDensity.lean) 对任意 x 只累计与 x 的轨道相交的 b。轨道无重复，当且仅当每个整数 N > x 的区间 [N,2N) 都有 ∑ bμ_b ≥ c，且每个这样的区间中至少一个同类 b 自身满足 bμ_b ≥ c。轨道有重复，当且仅当同类 bμ_b 的级数可和，这时它只有有限个非零项。上述判据没有证明任意类的一阶矩有限。

**有限奇前驱的调和下界**　[FloorGoodParent.parent](../../External/FloorGoodParent.lean) 为每个奇三进单位 b 找到同一常数倍范围内的奇父点 y，满足 Sy=b、y>(b+4)·2⁵⁰⁰，且对所有充分大的 i 有 G(500,i,y) ≥ 1/4。取 y < 2ⁱ、m ≥ 4i+500。[FloorGoodMass.mass](../../External/FloorGoodMass.lean) 证明相应有限来源的倒数和至少为 1/(8y)。[同长单射](../../External/FloorGoodInjective.lean) 保证各来源计一次。所有来源均为小于 2^(11m) 的奇数，第 i+⌊i/32⌋ 次奇返回到达 y，含此刻的前缀始终严格大于 b，下一次奇返回首次到达 b。来源可以是 3 的倍数。

**出口时钟**　[FloorRaySpeed.short](../../External/FloorRaySpeed.lean) 证明奇三进单位 a 到同类出口 b 若仅需 j ≤ StreamEdge.depth b 次奇返回，则 Nη ≤ aFₓ(N)。详见[出口与逐类判据](../floors/FLOOR_RAY.md)。

**逐类逃逸判据**　固定 x，取与 x 轨道相交且永久最低点至少为 N 的起点集，令 Fₓ(N) 为该集合的 NetSum.net 乘 N。[FloorRayExit.witness](../../External/FloorRayExit.lean) 和 [FloorRayBudget.single](../../External/FloorRayBudget.lean) 推出，若 x 的轨道无重复，则每个 N > 2x+1 都满足 Fₓ(N) ≥ η。[FloorRayTest.criterion](../../External/FloorRayTest.lean) 证明轨道有重复当且仅当存在这样的 N 使 Fₓ(N) < η，此时充分大 N 的 Fₓ(N) 恒为零。这里 η 是 UnitUniform.eta，net 是无限级数。该判据涵盖最终入环的所有起点，不能据此排除非平凡周期。

**候选数与条件排序界**　[PlasmaRank.Distinct](../../External/PlasmaRank.lean) 假设存在固定正整数 k，使充分大 h 的第 h 壳中，第 kh 个快捷步的终点与奇步数构成的[不同有序对](../../External/PlasmaCut.lean)不超过 1.877ʰ。该假设尚未在工程中证明。由此可取固定 L 和 D > 0，使任意正无重复主干在每个壳的候选切点数至多 D·1.8775ʰ。[PlasmaEnvelope](../../External/PlasmaEnvelope.lean) 独立选择截断高度，把上述计数转为 R 行首达质量的上界。[PlasmaRank.fromEnvelope](../../External/PlasmaRankLimit.lean) 推出若每行都有有限名单见证质量至少 a ≥ 0，则 R¹¹a¹⁰ 随 R 增大一致趋零。finiteLimit 和 antichainLimit 在 Distinct 假设下分别处理同行同钟的加权首达、同行不同钟的奇单位首达反链。无条件版本仍为 [R²⁰a¹⁹ 趋零](../../External/ShellRankFinite.lean)。

**有限异常与永久最低点**　[EventualDensity.density](../../External/EventualDensity.lean) 证明只要对充分大的 x 有 P(Tx) ↔ P(x)，自然密度就是 2·corrected(P)/ln(4/3)。[修正项](../../External/EventualNet.lean) 从净输入减去有限多条跨界边的有符号质量。[EventualDensity.tail](../../External/EventualDensity.lean) 给出未来所有快捷步（含初值）都 ≥ 2ᴸ 的集合的密度上界 15·cost L/saved，适用于 L ≥ 64。见[最低点流量](../floors/FLOOR_FLOW.md)。

**最低点分布**　令 μ_b 为整条轨道最小值恰为 b 的自然密度。[EventualMinimum.natural](../../External/EventualMinimum.lean) 证明各 μ_b 存在。[EventualMinimum.summable](../../External/EventualMinimumSeries.lean) 证明 ∑_b μ_b^(19/20) 有限。[EventualDistribution](../../External/EventualDistribution.lean) 中 full、variation 和 uniform 证明总和为 1，经验分布按绝对差之和趋于真实分布，可同时控制任意随前缀上界改变的最低点名单。classSum 将每个合流类的密度 λ_y 精确分解为该类所有最低点质量 μ_b 的和。

**晚期高度和固定门槛**　[EventualLateLaw.window](../../External/EventualLateLaw.lean) 对每个固定 N 证明，在第 h 壳选 t(h) ≥ 5(h+1)，于 [t(h), t(h)+h] 保持 ≥ N 的比例趋于最终永久保持 ≥ N 的集合密度。N=2 时该极限为零等价于全称收敛。先取 h 极限、再令 N 增大，[EventualLateLimit.limit](../../External/EventualLateLimit.lean) 给出无重复轨道密度。后一个极限为零只能排除逃逸，仍允许非平凡周期。详见[晚期高度](../clocks/LATE_HEIGHT.md)。

**三进间隔与另一个前驱**　[Q1ProtectedGap.third](../../External/Q1ProtectedGap.lean) 假设 2q ≤ x < 3q、q 为 3 的奇倍数，且 x 与 x+q 分别在第 i、j 个快捷步到达同一点。则还有正整数 s < x+q、s ≠ x，在至多 max(i,j)+2 步内到达该点。s 未必小于 x。ternary 取 q=3^(o+1)。此处无需同步到达或假设主干无重复。

**永久最低点的共用上界**　[ShellFloor.shell](../../External/ShellFloor.lean) 统一计数通往任意永久最低点的合格切点。[ShellFloorFirst.total](../../External/ShellFloorFirst.lean) 对有限正奇来源 b，各取其永久最低点 y(b) ≥ 2ᴸ，要求在第 n(y(b)) 个奇步首次到达。L ≥ 64 时 saved 乘所有来源倒数之和不超过 cost L，无需再乘终点数。同一最低点须共用一个首达深度，终点未来所有快捷步都须保持在该最低点以上或与之相等。 [ShellFloorLift.first](../../External/ShellFloorLift.lean) 将快捷首达转为奇步首达。[ShellFloorBand.total](../../External/ShellFloorBand.lean) 和[窄壳版](../../External/ShellFloorNarrow.lean) 对满足 MinOrdinary.ready 的起点按时钟分组。[ShellFloorPrefix.minimum](../../External/ShellFloorPrefix.lean) 对永久最低点给出所有壳内前缀的奇步数限制。

**不变集合与全体类密度的分数矩**　对 L ≥ 64，完全不变集合 P 若不含小于 2ᴸ 的正整数，[ShellFloorDensity.total](../../External/ShellFloorDensity.lean) 结合[奇来源的比例下界](../../External/ShellFloorOdd.lean)，给出 saved·d(P) ≤ 15·cost L。[ShellBadDensity.units](../../External/ShellBadDensity.lean) 只要求排除小于 2ᴸ 的奇三进单位。将此界应用于反例时，L 受已证明的收敛范围限制。

令 λ_b 为最小正代表是 b 的合流类自然密度，没有该类时取零。[ShellClass.size](../../External/ShellClass.lean) 给 [2ʰ,2ʰ⁺¹) 内正质量类数至多 4·1.93183ʰ。[ShellClass.tail](../../External/ShellClassMass.lean) 给 h ≥ 64 时 saved·∑_{b≥2ʰ} λ_b ≤ 15·cost h。将两者代入 (2ʰ λ_b)^(19/20) ≤ 2ʰ λ_b+1，并用 1.93183²⁰ < 2¹⁹，得到 [ShellClass.summable](../../External/ShellClassSeries.lean) 的 ∑_b λ_b^(19/20) < ∞。证明覆盖周期和逃逸类，没有引入 Long 或 Plasma 的额外假设。该结论仍允许任意有限个正密度类。

**12 月 29 日排序极限**　令 R 为选取的不同接入位置数。对奇起点的无重复主干，若每个位置可各选时钟，使首次接入质量至少为同一非负数 m，则当 R 趋于无穷时，R²⁰m¹⁹ 一致趋零。主干也可随 R 改变。见 [ShellRankLimit.uniform 与 sequence](../../External/ShellRankLimit.lean)。[有限见证版](../../External/ShellRankFinite.lean) 允许任意正起点，仍要求主干无重复，且各位置都须有实际奇来源的有限加权见证。这些估计尚未给出反例密度为零。

**同一位置的多层下界**　[HarmonicLower.row](../../External/HarmonicLowerRow.lean) 对每个正奇数 z，若 3 不整除 z、z < 2ᵐ 且 2⁻ᵐ ≤ η/2，则任意 j ≤ m（包括 0）在奇数 b < 2^(11m)、Sʲb=z 上的未折损倒数和至少为 η/(2z)。该层下界不排除 z 在环上。[forest_mass](../../External/HarmonicLower.lean) 另假设 Sᵏz ≠ z 对所有 k > 0 成立，才将第 1 至 m 层作为互斥来源相加。固定 z 时可取 m=⌊n/11⌋ 且 n 充分大，来源满足 b < 2ⁿ。

**与多行排序界的关系**　[有限见证](../../External/ShellRankFinite.lean) 在每个位置 i 单独选时钟 jᵢ，同行所有奇来源 b 使用该时钟，质量为 weight(b,jᵢ)/b 之和。它们必须在 jᵢ [首次进入整条主干](../../External/RecordPoint.lean)，位置恰为 i。该界未限制 b 的高度。若以无重复的 z 为主干起点，上述到达 z 的各层全属位置 0。因而同一位置可有许多高质量时钟，不能用时钟数替代排序中的位置数。见单根长继承（工作区笔记 Q3_HARMONIC_BUCKETS.md）及[首次接入估计](../clocks/ENTRY_HEIGHT_MOMENT.md)。

**允许同一行使用不同时钟的条件**　[EntryAntichain.good](../../External/EntryAntichain.lean) 要求主干每行所选的有限来源为奇三进单位，每个来源的首次接入时间严格为正，且同行任意两个不同来源沿 S 互不可达。对奇起点且快捷主干无重复，[EntryAntichainRank.common](../../External/EntryAntichainRank.lean) 将每行未折损倒数和下界 a 转成共同深度 m 的有限加权见证，下界为 saved·η·a/2。共同深度的起始门槛可依赖整份名单。相反，给定 ε > 0，[finite](../../External/EntryAntichainRank.lean) 的行数门槛 N 只依赖 ε。只要不同位置数 R ≥ N 且 a ≥ 0，就有 R²⁰a¹⁹ < ε。同一来源的祖先和后代不能一起作为该行的反链见证。

**有限频带与极限的区别**　[FloorWalsh.segment](../../External/FloorWalshBand.lean) 对任意二倍壳子集证明 Walsh 频率区间 [2ʳ, 2ˢ) 的平方和等于第 r 至 s−1 位的方差之和。[有限时钟的最大层极限](../../External/FloorPeakLaw.lean) 仍需一位联合律，低位能量消失还需所有固定深度的联合律。

**跨门槛级数与类最小值**　在奇起点、主干无重复的前提下，[ShellRankSeries.uniform](../../External/ShellRankSeries.lean) 允许主干随 k 变化，对每个 k ≥ 4 选取有限多个能达到门槛 2⁻²⁰ᵏ 的位置，其数量乘以 2⁻¹⁹ᵏ 后有统一的可和上界。[ShellEntryHeight.classSeries](../../External/ShellEntryHeight.lean) 还要求合流类最小正成员至少为 2ᴸ 且 L ≥ 64，此时各位置任择一个时钟，首次接入质量之和不超过 cost L。

**调和名单的高低区估计**　[ShellHarmonicLow.cofinal](../../External/ShellHarmonicLow.lean) 将全称收敛等价地归约为对任意大的 k 证明 Weak k。名单只需考虑在 10⌊log₂ b⌋+18 个快捷步内降到 2ᵏ 以下的来源 b。该子线性估计仍待证明。[ShellHarmonicHeight.uniformPath](../../External/ShellHarmonicHeight.lean) 对截至 n 的奇路径全程至少为 2ᴸ、且每个终点的未来快捷轨道均无重复的有限来源集，证明每个不同终点平均承载的倒数质量随 L 增大一致趋零。[接入高度与调和名单笔记](../clocks/ENTRY_HEIGHT_MOMENT.md) 末节将条件放宽到任意正奇终点，要求在 n 首次到达，允许未来入环。[首达定理](../../External/ShellTargetFirst.lean) 已证明这一加强。[重复终点](../../External/ShellTargetRepeat.lean) 的路径从此保持高位。[合并估计](../../External/ShellTargetHigh.lean) 对 b < 2ⁿ 的奇来源、L ≥ 64 且前 n 个奇步连同起点均不低于 2ᴸ，给出倒数总质量上界 n·fee L + 终点数·cost L/saved，无须判断终点未来。

**同步低区判据**　[ShellTargetSync.cofinal](../../External/ShellTargetSync.lean) 将低区条件收紧到同一时刻 t，要求 t ≤ 10⌊log₂ b⌋+18、此前奇步数 ≤ n 且第 t 个快捷步后的值 < 2ᴸ。对奇来源 b < 2ⁿ，若 n 次奇步的终点至多 n 个，未满足同步条件者的倒数总质量除以 n 随 L 增大一致趋零（n ≥ 1）。剩余问题是对任意大的 L，证明满足同步条件、终点不含 1 且终点数 ≤ ⌊n/11⌋ 的所有名单，其倒数总质量沿某列 n 一致为 o(n)。

**调和名单与净输入**　[调和分布笔记](../density/HARMONIC_PROFILE.md) 第 5 节式 (5) 的奇点输入恒等式见 [ProfileCharge.balance](../../External/ProfileCharge.lean)，绝对可和性和合流类质量见 [ProfileClass.classSum](../../External/ProfileClass.lean)。[ProfileSmall.bound 与 uniform](../../External/ProfileSmall.lean) 证明任意至多 2ᵏ 个自然数的 StreamEdge.mass 之和不超过 32k+9。若 log(2+mₙ)/n → 0，则在所有至多 mₙ 个元素的名单上，该和除以 n 一致趋零。[ProfileReplace.uniform](../../External/ProfileReplace.lean) 已控制类代表替换误差。另有 [ProfileBasin.criterion](../../External/ProfileBasin.lean) 的有限盆地通量判据。

**移动窗上的混合误差**　对奇数 x ≥ 16ʲ 且 Sx < 16ʲ⁺¹ 的整个集合，[ProfileWindow.total](../../External/ProfileWindow.lean) 与 [ProfileWindow.errorPaid](../../External/ProfileWindowSum.lean) 证明折损质量 vⱼ 和 StreamEdge.mass 的绝对差之和对 j 可和。每带每个目标最多有四个直接奇前驱，故远带的估计无需限制最高来源。尚需接上无折损质量及[全表推导](../density/HARMONIC_FULL.md)的后续估计。

**本批审计范围**　截至 TreeSidonEnergy，核心 Lean 4.19.0 的 439 个模块通过 [scripts/verify.sh](../../scripts/verify.sh)。External 清单有 2364 个源文件，含 3 个独立检查文件。其余 2361 个模块用 Lean 4.30.0-rc2 在常用和独立构建目录分别全导入，均核验 27472 个声明，含 22792 个定理声明及编译生成的证明。传递公理依赖仅涉及 propext、Classical.choice、Quot.sound。本批比对先前 2302 个源文件的摘要并在独立目录重编 62 个新增模块，复用了上游依赖。见 [External 公理审计](../../External/audit_all.py)。

**Plasma 数字擦除**　[顶层几何分配、Walsh 边缘和反正弦律的二倍壳推导](../counting/PLASMA_ERASURE.md) 依赖外部平移联合律和高位反正弦律。

**前缀传递与梯度**　[公开结果核对、单点精确修正与最优有限图余项](../counting/PREFIX_GRADIENT.md)。

**最低点与合流类**　[单点分类、有限代表和统一下界的依赖](../floors/FLOOR_ATOM_CLASS.md)。

**零一律与逐位方差**　[已验证的总能量判据、线性位数控制和单点缺陷对照](../density/ZERO_ONE_SHELL.md)。尚缺利用全部低位边的高位方差上界。

**首次穿越及联合名单**　见[首落表审查](../floors/FLOOR_AUDIT.md)。有限期限、任意名单的对数放大、反例在每个高度区间的定量要求均已有 Lean 接口。

**近临界首次接入**　[有限切点汇总与首落](../history/SHELL_PROGRESS.md) 记录任意有限真实来源的统一删行界、变长反链以及剩余的固定低区问题。

**双时钟与有限调和判据**　[固定时钟剩余类与排序障碍](../clocks/CLOCK_RESIDUES.md) 区分已编译估计与纸笔推论。[HarmonicThin.weak_iff](../../External/HarmonicCriterion.lean) 同时覆盖逃逸和非平凡周期，有限名单的次线性估计仍待证明。

**12 月 29 日新增研究**　[有限词表与末步越界](../trees/UNIT_FINITE_CUT.md) 的统一单位下界已由 [UnitWord.uniform](../../External/UnitWordBounds.lean) 证明。[UnitUniform](../../External/UnitUniform.lean) 允许每个位置独立选择观察深度。另见 [Plasma 第 30 节、Wang 能量与对数门槛比较](../counting/PLASMA_COUNTS.md)。

**假设轨道无重复时的必要条件**　[UnitEntryPeak.all](../../External/UnitEntryPeak.lean) 已将[全时钟首次接入预算](../trees/UNIT_PACKING.md) 应用到实际接入函数。[UnitEntryThin](../../External/UnitEntryThin.lean) 控制大额接入点的数量。[UnitProfile.uniform](../../External/UnitProfileLimit.lean) 和[两端估计](../../External/UnitProfileEnds.lean) 给出全整数时差上的一致极限。[UnitEntryTail.infinite](../../External/UnitEntryTail.lean) 给出从时钟 j 对应位置开始的主干尾部总质量为 o(j)，不控制前 j 个位置的线性贡献。

**记录切点与有限轨道族**　[记录点分割与首次接入幂尾](../floors/RECORD_INPUT.md) 的有限来源估计见 [RecordInput.missed](../../External/RecordInput.lean)。[RecordWindow.approx](../../External/RecordWindowCap.lean) 和 [RecordWindow.equivalence](../../External/RecordWindowLimit.lean) 已将单周期截顶质量的次线性问题归约到任意固定有限起点的轨道族。尚需证明该族的次线性上界，并处理非平凡周期。

**旁支与双时钟**　见[公开稿对照与有限枚举](../clocks/CAP_CLOCKS.md)。[CapSide.lower](../../External/CapSide.lean) 给每个奇步位置的正深度旁支下界。[CapMean.no_floor](../../External/CapMean.lean) 说明全程固定除二指数上限会使统一正下界失效。

2026-12-29。参见[12 月底公开稿件与证明接口](../history/DECEMBER_CROSSINGS.md)、[有向穿越与双侧定位](../clocks/SIGNED_WINDOW.md)和[公开研究与单周期倒数矩](PUBLIC_TRANSFER.md)。**考拉兹猜想尚未证明。** 参见[证明链与条件审计](../audits/AUDIT_CHAIN.md)。表中已完成部分指具体 Lean 命题。右栏包括尚未形式化的纸笔论证，以及仍待数学证明的目标。所有外部研究均未作为本工程公理导入。

**共同目标**　证明反例集合下密度为零。[DensityTargets.ZeroLower](../../External/DensityTargets.lean) 要求对任意自然数 C、L，存在 N > L，使 C × badPrefix(N) < N。计数范围是 1 ≤ x < N。由[外部密度桥](../../External/Density.lean)，只要存在一个正整数反例，上式就会对某个 C 和所有充分大的 N 失败。

| 分工 | 仍需无条件证明的估计 | 接口 |
| --- | --- | --- |
| 一号 | 剩余边界 rest 的逐壳归一化质量可和 | [fromBoundary](../../External/DensityTargets.lean) |
| 二号 | 未认证终点加权支持量除以 3^d 后下极限为零 | [fromSupport](../../External/DensityTargets.lean) |
| 三号 | 任意晚的时刻仍能找到通过固定预算测试的窗口 | [fromWindow](../../External/DensityTargets.lean) |

任一路成立都足够。[DensityWindowTrim.fromReject](../../External/DensityWindowTrim.lean) 允许第三路扣除第一路已经证明可和的 reject 集合，并只计算前 H 层。H 和起始时刻 T 都须任意大，二者无需保持固定比例。扣除后剩余质量的一致上界仍待证明。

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

[ForestDelay.bound](../../External/ForestDelay.lean) 对 U≥1 给出从 U² 层起、差不超过 K 的来源质量上界 C(K+1)²/U，常数与截止高度无关。[ForestSix.paid](../../External/ForestSix.lean) 按差值分桶证明 (g+1)⁵≤j 部分可和。[IslandPortQuarterPool.paid](../../External/IslandPortQuarterPool.lean) 另给出接近四分之一次幂的门槛。两项对筛选后来源成立，不能解释为每一条假想反例轨道的逐点性质。

[ForestWindowGrid.forced](../../External/ForestWindowGrid.lean) 在晚期来源质量可和时允许再删除任意预设的可和例外。对每个入选父点及其指定短扩展，只在父点截止层之前计算 [ForestRatio.score](../../External/ForestRatio.lean)。分母是尚未通过同步合流检查的标签数，分子只计筛选后真实高差返回。分母为零时比值按 Lean 的实数除法取零。该分数按层差平方根加一的倒数加权。另见 [GuardRatioRepeat](../../External/GuardRatioRepeat.lean) 的重复访问条件，其截止层未指定，不能直接移用到上述有限窗口。

**按奇步数差与截止层分解后代质量**　[ForestDichotomy.forced](../../External/ForestDichotomy.lean) 对任意单调截止函数 T 和固定自然数 K 给出反例必须满足的二分。记 g 为父点两臂在读完其低位前缀后的奇步数差绝对值。以下两种情形至少一种发生。

- 在最早出现的合格祖先中，截止层及以后的高差后代（差大于 K）累计条件质量除以 1+g 后没有统一上界。祖先和求和上限可以随目标值变化。
- 对任意预设 C ≥ 0 和短扩展宽度 w，每个充分晚的显式分段都有一个壳层。对每个精度 64 ≤ L ≤ 1024，可在这一层选择相应网格。对网格中的每个父点及其全部 w 位扩展，在同一个 T(h) 之前，仅奇步数差大于 K+⌊√(1+g)⌋ 的真实后代就贡献超过 C(1+g) 的条件质量。同时 [加权返回量](../../External/GuardWalkWeight.lean) 也超过 C(1+g)。

[ForestLow.bound](../../External/ForestLow.lean) 对非例外前缀给出差不超过 K 的后代质量上界 14(K+1)(1+D.B+K)，不依赖截止高度。[ForestLowMass.cap](../../External/ForestLowMass.lean) 给出全局归一化质量的 O(K+1) 界。[ForestGapWeight.paid](../../External/ForestGapWeight.lean) 由此证明对所有层和来源按 2^(−h−1)/(1+g)² 加权的总和有限。这没有给出不加奇步差权重的可和性。

[ForestLane.paid](../../External/ForestLane.lean) 使用最早祖先的加权和控制晚期质量。[ForestHigh.forced](../../External/ForestHigh.lean) 在晚期质量可和时把大差返回和加权返回放到同一截止层之前。需对同一个 T 排除两种情形。单独把截止层提前或推迟只会改变两边各自需要估计的范围。

**短前缀的累计质量与长前缀的可达比例**　[ForestMassGrid.forced](../../External/ForestMassGrid.lean) 允许预先固定 C ≥ 0 和短前缀宽度 w。在反例假设下，每个充分晚的显式分段内都有网格，其每个入选点 x 的全部 2ʷ 个扩展，都能在各自有限截止前累积超过 C 的真实后代条件密度。根点可依赖 C 和 w。[ForestDecay.bound](../../External/ForestDecay.lean) 给出同一来源池上可调的长扩展比例上界，无需另删例外。

[ForestReturn.volume](../../External/ForestReturn.lean) 在前缀长度 i+1 下，把第 j 层固定余类中的来源数除以 2^(j−i)，再对 i ≤ j < H 求和。短扩展取 i=h+w。该和可以超过 1。[ForestAll.paid](../../External/ForestAll.lean) 证明在固定一个扩展标签后，所有截止下该和都不超过 C 的父点质量可和。没有给出单个固定父点在任意阈值下都成功的结论。

对 h ≥ 2¹²⁸ 和任意 x ∈ DepthPool.pool h，取 m=4(radius(h)+1)+⌊log₂(h+1)⌋+1，其中 radius(h)=7(⌊√((h+1)(⌊log₂ h⌋+1))⌋+1)。存在统一自然数 K，对任意正整数 A，只要 W ≥ (KAm)²+50m，可达的 W 位标签占比就至多为 1/(2A)。[ForestRate](../../External/ForestRate.lean) 先估计未同步合流标签，[ForestDecay](../../External/ForestDecay.lean) 再用低位投影推广到所有更长标签。该估计对固定 A 在 h 上的长度量级为 O(h log h)。固定 h 反解仅给出 W 的负二分之一次幂量级，不能据此证明跨层求和有限。

[ForestExit.sufficient](../../External/ForestExit.lean) 仍需证明满足这些条件的来源能由有限预测器覆盖。[IslandPortJointFresh.joint](../../External/IslandPortJointFresh.lean) 要求观测窗口落在稀疏前缀之后，未证明所有后代群都满足这个时钟要求。旧版 [IslandPortJointCost](../../External/IslandPortJointCost.lean) 保留其原有命名空间。

**完整扩展宽度的线性上限**　[GuardRankGap.merge](../../External/GuardRankGap.lean) 对每个 m 位前缀给出一个 77m+4 位扩展，使这一余类中的每个 y 都满足 y 和 y+1 在 78m+4 步后合流，且奇步数相同。因此 h 层完整分支宽度严格小于 77(h+1)+4。这个单一缺口适用于所有前缀，没有可和例外。取 m=h+1+b，分别处理 2ᵇ 个中间前缀，[ForestHoles](../../External/ForestHoles.lean) 给出长度 b+77(h+1+b)+4 时至少 2ᵇ 个缺失标签。此界对应的比例仍然很小。

**长扩展的可达比例与预测限制**　令 i=⌊log₂ h⌋，W₀=(2^(i+1)·(i+1)³)²−(h+1)。[ForestProfile.forced](../../External/ForestProfile.lean) 在反例假设下给出同一网格的两项性质。每个入选来源的 k 位扩展全部存在，但任意 W ≥ W₀ 时，能在 DepthPool.pool 中实现的 W 位扩展比例严格小于 1/(i+1)。在 64 位精度下，即使允许 2^(39B) 个预测器，也不能覆盖整张网格的 B 个偏差坐标。

[ForestPairs.count](../../External/ForestPairs.lean) 对父点和可达标签组成的二元组计数。[ForestSparse.paid](../../External/ForestSparse.lean) 按二倍区间求和，证明超出比例阈值的父点构成可和例外。[ForestMonotone.bound](../../External/ForestMonotone.lean) 用低位投影将结论推广到更长扩展。另一路 [StripQuartic.forced](../../External/StripQuartic.lean) 对固定 p<1 在 (h+1)⁴ 位给出 (h+1)^(−p) 的同步合流筛选后比例上界。

预测器可读取全部长时钟、坐标编号和该坐标时钟前 L 位以外的已知低位，输出一个宽度 2^(−L) 的半开区间。每个来源须由同一个预测器命中全部坐标，不同来源可以换预测器。[充分条件](../../External/ForestProfile.lean) 尚缺从长扩展稀疏到有限预测覆盖的证明。当前上界针对扩展标签占比，未限制实际后代在这些标签上的集中程度。

**同一来源的分支上下界**　[ForestGap.forced](../../External/ForestGap.lean) 在反例假设下对每个充分大的显式段 k 选出壳层 h 和超过 2^(h+1)/(h+1)² 个真实来源。每个来源在 DepthPool.pool 中有所有 k 位扩展，但在 (h+1)⁴ 位中至少缺少一种扩展。缺失按 Ext 定义，允许任意 j > h+(h+1)⁴。该限制仅针对指定的来源池。两个宽度不同，尚无矛盾。

[ForestFill](../../External/ForestFill.lean) 将完整扩展注入未同步合流的剩余类。[ForestCap.cap](../../External/ForestCap.lean) 给出 r|S|/2^(h+1) ≤ C，要求 h+1 ≤ r² ≤ h+1+w 且 S 属于具有共同截止的完整 w 位分支根集。[ForestCeiling](../../External/ForestCeiling.lean) 用有限稳定性去掉截止条件。令 r=(h+1)²，就能把四次方宽度的完整根集作为可和例外，从 [BandClean](../../External/BandClean.lean) 的每一代删去。现有定理没有估计缺失的分支比例。

[ForestClear](../../External/ForestClear.lean) 保留同一参数集合的早期提升限制和真实后代群。[ForestImage.bound](../../External/ForestImage.lean) 对具有共同 h+1+w 位前缀的后代群 A，记新增位数为 b=j−h−w。对固定平移量和任意 m，走完共同前缀再走 m 步所得不同终点数 N 满足 2^b < N·8·2^⌈17m/24⌉·(b+1)²。此界随 m 增大而减弱，不能保证任意晚期的终点分离。

**删去可和例外后的分支树**　[BandClean.twice](../../External/BandClean.lean) 与 [BandGrid.forced](../../External/BandGrid.lean) 允许事先指定任意例外集 E，只要求 ∑ₕ |E(h)|/2^(h+1) 有限。若有反例，在每个充分靠后的[显式分段](../../External/GuardBloomBands.lean)内，仍可选到避开 E 的完整树及满足两项覆盖下界的网格。整棵树每一代都避开 E。起始段可依赖 E。网格中不同来源可以使用不同的局部参数集合。

[BandAvoid.forced](../../External/BandAvoid.lean) 取 E 为 [StripParents.marks](../../External/StripParents.lean)。局部参数集合 T 中任意两个父点的左、右臂分别加上任意非负倍的 2^(h+1)，在两时钟均不超过 h−n−10(⌊log₂ h⌋+1) 时仍不能相遇，减法按自然数截断。父点本身有全时钟不交性。对任意提升没有得到全时钟不交性。

[BandGrid.sufficient](../../External/BandGrid.lean) 允许选择一个可和例外集，只需在无穷多个分段上把剩余合格网格的覆盖数压到 2^⌊h/256⌋ 以内。该上界尚未证明。[抽象反模型](../../External/GuardBloomBarrier.lean) 说明，仅凭不可和性无法推出这种预设增长分支。本证明还使用了 [真实边界质量增量](../../External/GuardBloomTower.lean)。

**共同截止层与局部异色集**　[TreeLate.forced](../../External/TreeLate.lean) 将持续分支和局部计数放在同一批起点上。若有反例，无穷多个 h 各有一个 H > h 和一组参数 t ∈ T，满足 8(h+1)²|T| > 2ⁿ。任取 t,u ∈ T，起点 r+2ⁱt 和 r+2ⁱu+1 的轨道在任意两个时刻都不会相遇。每个左起点又属于 [共同截止树](../../External/GuardBloomGrid.lean)，分支位数为 level H，深度为 level H+1。

[速率定理](../../External/GuardBloomRate.lean) 在反例假设下给出 level H 趋于无穷。上界约束的是累计质量 M(H)，尚无相应的 H/h 上界。[局部排斥](../../External/StripLate.lean) 表明两时钟均不超过 i+n 且相差不超过 ⌊h/8⌋ 时，局部算术本身已经排除碰撞。因此若想用碰撞反证，需要在该区域之外迫使碰撞，或另行证明这样的分支集合过小。这里没有断言偏差向量覆盖下界也对同一个 T 成立。

**多深度偏差与永久异色后代**　[TreeGrid.forced](../../External/TreeGrid.lean) 合并了三个条件。若有反例，预先固定低位分支宽度 w 和剩余层数 d 后，无穷多个 h 同时适用于每个整数精度 64 ≤ L ≤ 1024。对每个 L，可另选来源集 S 和 B 个共同深度，满足下列性质。

- 这些深度位于 [⌊h/16⌋,⌊h/8⌋]，相邻深度至少相隔 L，且 h ≤ 128LB。所有选定来源在每个选定深度的两臂首次到达时差都至少为 L。
- 给每个来源记录这 B 个深度的偏差。用边长 2^(−L) 的半开盒覆盖这些向量，盒数严格大于 2^⌊h/256⌋，并且大于 2^((L−32)B)。L=64 时后一界可提高到 2^(39B)。每个来源只选一个同时覆盖所有坐标的盒。
- 每个来源 x 的低 h+1 位之后，任意 w 位组合都有更大壳层中的真实异色延伸。该延伸继承父节点在时钟不超过 h+1 时已经确定的首次到达时刻和偏差，还能继续分支 d 层。这里的后代按二进制低位关系定义，不是沿考拉兹轨道的后继。后代不必在同一层，也没有证明固定根拥有无限树。

[DepthBill.paid](../../External/DepthBill.lean) 对全部候选深度汇总例外成本，用 h+1 归一化。[DepthPool](../../External/DepthPool.lean) 和 [DepthGrid](../../External/DepthGrid.lean) 保留足够多来源与共同深度。[IslandPortSubgrid](../../External/IslandPortSubgrid.lean) 再按可用深度集合分组，[IslandPortFrameCost](../../External/IslandPortFrameCost.lean) 计入分组和记录时钟的损耗。[DepthTree](../../External/DepthTree.lean) 先要求有限分支，再做上述提取，避免拼接不同来源集。

[TreeGrid.sufficient](../../External/TreeGrid.lean) 仍需独立证明一个联合覆盖上界。仅从后代复制父节点记录，无法推出每一代付出独立代价。[IslandPortLiftMulti](../../External/IslandPortLiftMulti.lean) 还显示某些有限延伸本身就有很高的联合覆盖下界，因而须区别永久异色条件和有限测试。

**有限轨道测试的局限**　[ExplicitStart](../../External/ExplicitStart.lean) 证明任意 g > 0 均可从 0,1 取得深度和早时钟均为 2g 的 Start。令 0 < t < 2^(16g)，取相邻正整数 2^(2g)t 与 2^(2g)t+1。[StripExtensions.Full](../../External/StripExtensions.lean) 约束奇步差、两臂首达时差、仿射关系和截距排除。[StripPrice.dense](../../External/StripPrice.lean) 对包含 t=0 的全部提升给出通过比例至少 1−4 exp(−g/2048)。该下界仅在 g 足够大时有效。

[LiftResolution.bound](../../External/LiftResolution.lean) 去掉 t=0 后，若用 M 个长度 2^(−L) 的左闭右开区间覆盖所有通过 Full 的偏差值，L ≤ 7g−5，则

    (1 − 4 exp(−g/2048) − 2^(−16g)) 2^L ≤ (18g+1) M.

这个族没有要求永久异色、同一壳层或实际来源池的全部筛选。它说明只靠这些有限测试无法保证偏差值集中。对真实来源，[IslandPortMetric.many](../../External/IslandPortMetric.lean) 在 Transition 成立且 L ≤ K+1 时要求 2^L < 4(h+1)²(h+2) M。两者的参数、来源范围不同，不能直接相减或认定反例存在。

[GuardSourceTower.forced](../../External/GuardSourceTower.lean) 则说明，在反例假设下，仅保留低位截断多次落入较小壳层 core 的来源，归一化质量依然不可和。这里是二进制低位截断，并非沿轨道逆向追溯。

**同一批来源的深度变化**　令 D 为乘性下降深度，I 和 J 为相邻来源两臂首次达到该深度的时钟。用 [IslandPortAverage.err](../../External/IslandPortAverage.lean) 表示归一化仿射修正量，令 skew 为右臂修正量减左臂修正量。[SafeSources](../../External/SafeSources.lean) 从 keep 来源再剔除两侧 occurred 例外。若有反例，无穷多 h 的剩余来源数超过 2^h/(h+1)²。

[DepthTransition](../../External/DepthTransition.lean) 对这些充分大的 h 保留至少半数来源作为代表 x。考虑与 x 的低 ⌊h/2⌋ 位相同的全部剩余来源。对每个 D ≤ ⌊h/16⌋，该类内部共享 I、J 与 skew。到 D = ⌊h/8⌋，同一类中不同 skew 的数量必须严格大于 2^K/(2(h+1)²)，其中 K = 2^⌊log₂(⌊h/8⌋)/5⌋。不同代表可能属于同一类，后一个深度的时钟允许随来源变化。标签数量下界不等于数值跨度下界。

**强制位与覆盖**　[PathBudget.bound](../../External/PathBudget.lean) 允许每个来源 x 有自己的强制位集合 F(x)。若在该集合每一位上，所有拥有相同更低位的同类来源都只能取同一个下一位，那么 ∑ 2^|F(x)| ≤ 2^H，其中来源均小于 2^H。[SkewBudget.total](../../External/SkewBudget.lean) 按多深度偏差向量分类，每个来源的强制位取两臂时钟之间区间的并集。[LockGoal.sufficient](../../External/LockGoal.lean) 给出按位计费的分数覆盖条件。当前没有证明全部覆盖成本可和。细分标签越多，单类越小，类数仍可能抵消全部节约。

**精确直线的加强**　[SeriesPencil.forced](../../External/SeriesPencil.lean) 给出一批壳层，每层的每个 Fits 尺度 n 都能选出匹配 T，满足 2^n < 2^debit(h) |T|，其中 debit(h) = span(h)+1+8(⌊log₂ h⌋+1)。半尺度可取 |T| > 2^⌊h/3⌋。在同一 T 上成立 Pencil、Locked 和某一方向的 Series。[StripSource.Series](../../External/StripSource.lean) 将整数截距、时钟、奇步数和来源仿射常数绑定在同一个见证内。不同 n 可以重选 T。该加强版没有附带旧版的跨层互斥量词。

**精确直线与共同绝对时钟**　[ClockPencil.forced](../../External/ClockPencil.lean) 在反例假设下、每个充分晚的合格壳带中选出总价格至少 δ、数量至少 δ⌊√k⌋ 的壳层。不同选定壳层的半尺度端点互斥。对每个入选 h 都有严格超过 2^⌊h/4⌋ 条真实匹配边。必要时一致交换两侧后，它们满足同一条整数直线 2^d z − 3^b y = c，且受 [StripFiber.valid](../../External/StripFiber.lean) 的轨道排除条件约束。在原方向上，可以为每条边选择相邻来源 x,x+1，使两侧的到达时钟 I,J 及奇步总数 A,B 在该壳层内分别相同。此处 Shared 是存在见证，不保证所有可能来源都共用这些参数。各层允许不同参数。

**局部计数**　[PhaseDensity](../../External/PhaseDensity.lean) 将同一相位的匹配规模压到明确的下界。记 D(h)=8(2 span(h)+1)(h+1)²。[LocalPhase](../../External/LocalPhase.lean) 要求超过 h 条边能同时落在左宽 8hD(h)、右宽 16hD(h)+12 step(h)+4 的矩形内。[JointClock.frequent](../../External/JointClock.lean) 进一步在任意晚的壳层中保留任意指定数量以上的边，共享时钟、奇步数和取整直线。此处没有证明同一个局部矩形内还保留上述指数数量或同一精确整数截距。

**仍需解决**　[TileCycle](../../External/TileCycle.lean) 约束短交替环上的标签和，但匹配本身可以无环。精确直线上的格点数也可能远超已证下界。需要利用同一条边具有相邻来源、真实轨道和相反收敛状态，限制同时可实现的边数。尚无无条件矛盾。

**端点匹配与跨层重用**　将左侧收敛、右侧不收敛的实际端点对视为二分图的边。[PortMatching](../../External/PortMatching.lean) 取最大匹配，其所有端点赋单位权可覆盖全图。[MatchingPower.dual](../../External/MatchingPower.lean) 反向证明任意匹配的基数不超过任意可行分数覆盖的质量。两种计数因此相差至多因子 2。[MatchingFloor.square](../../External/MatchingFloor.lean) 给出反例下严格的整数基数下界。[IslandPortFull](../../External/IslandPortFull.lean) 只给出特定全覆盖费用的下界，不能用它替代最优覆盖的下界。

[StripClock](../../External/StripClock.lean) 和 [StripNarrow](../../External/StripNarrow.lean) 将正常来源的到达时间因子从 6h+1 压到 span h。[ScaleFloor.forced](../../External/ScaleFloor.lean) 表明，若有反例，对每个非负可和预算 b，在每个充分晚的合格壳带都能找到同一批壳层 S。每个 h ∈ S 在每个 Fits h n 尺度上都能找到匹配 M，满足

    b(h) < (6 step(h)+2) span(h) · 2 |M| / (2^n · ⌊√(h−n)⌋).

匹配可随尺度而变。[DisjointMatching.forced](../../External/DisjointMatching.lean) 取 n = ⌊h/2⌋，所选壳层之间连单个端点都不共用，仍保留至少 δ⌊√k⌋ 层及固定正的价格总和。这里 k 是合格壳带的起始参数。端点可用范围随层扩大，未证明匹配的总容量不足。

[MatchingLabels.forced](../../External/MatchingLabels.lean) 又在上述半尺度匹配的每条边上使用 [IslandPortUnique.witness 和 unique](../../External/IslandPortUnique.lean)。同一对端点的合格来源必须共享 (i−j, O(x+1,j)−O(x,i))。这里 i,j 为两侧首次到达时刻，O 是奇步计数。该定理只断言每条边各有唯一标签，允许不同边共用同一标签，也允许同一标签对应多个起点。它使用半尺度上的短时间区间，因而不需要猜测哪些壳层落入下述唯一性区间。

**相位唯一性**　[StampIntervals.intervals](../../External/StampIntervals.lean) 无条件证明存在任意晚的整数区间 [N,N+⌊N/2⌋]，其中每个尺度对于同一端点对至多有一组满足 Stamp 的整数标签。证明使用[跨尺度共线](../../External/StampCross.lean)和[固定方向最终被排除](../../External/StampLimit.lean)。此处尺度是 Stamp 的参数，不能直接当成上述壳层 h 或壳带参数 k。标签唯一不保证原像唯一。

**持续测试与有限分离**　[统一窗口极限](../../External/UniformMinimum.lean) 固定 T 后允许同时处理 H ≤ T+1 的截断。[移动截断](../../External/MovingGoal.lean) 允许 H(T) 在该范围内任意缓慢地趋于无穷。未提供统一稳定速度。[时钟筛选](../../External/GateDiagonal.lean) 中可增长的门数由证明选取。

**壳带下界**　[StripTower.linear](../../External/StripTower.lean) 在存在反例时给出截至 level n 的累计边界占比至少为 εn。这里 n 是递归层数，level n 增长极快。[GuardClockPacking.packed](../../External/GuardClockPacking.lean) 允许在每带按给定价格删点，选定有限多带后再取充分晚的共同时间。

**待攻克的计数**　[MeshPort](../../External/MeshPort.lean) 保留两侧在 6h 步内降至小端点的真实边界。[MeshTest](../../External/MeshTest.lean) 对固定有限壳带最终精确恢复这些点。[MeshApart](../../External/MeshApart.lean) 则用有限深度内任意两个时刻均不相遇来放宽条件。[MeshCriterion](../../External/MeshCriterion.lean) 证明后者的壳带占比和下极限判据。[IslandPortJoint.weighted](../../External/IslandPortJoint.lean) 对满足 Pair 条件的点给出加权覆盖上界。应用时需要核对参数、另计例外并控制总权重。小端点的数量本身不能控制所有原像。

[IslandPortPhase.fit](../../External/IslandPortPhase.lean) 把端点限制在 |z − λy| ≤ 6k+2 内。首次达到指定尺度的时差相同且两侧尺度排序一致时，rigid 保证 λ 相同。尚未控制每条窄带中有多少原像。[GuardClockOneBand.floor](../../External/GuardClockOneBand.lean) 允许逐壳选深度，并将每壳未相遇占比按 price 截断。反例会迫使每个充分晚的大块仍有固定正下界。

**边界级数路线**　[边界占比级数判据](../../External/TurnSeries.lean) → [孤立奇点](../../External/OrbitBirthSeries.lean) → [十步外臂分离](../../External/IslandTenDeep.lean) → [联合判据](../../External/TenJoint.lean)。幂次门槛已提升至 [4b < a](../../External/ActiveJoin.lean)。全收敛等价于联合筛选后剩余点的占比可和，仍缺这一可和上界。下文按研究过程记录，早期引理的前提和参数范围以各自源码为准。

| 研究方向 | 已有 Lean 范围 | 尚缺内容 |
|---|---|---|
| 两种映射与等价判据 | TripleRigidity、GateTest、Proofs/Bridge，普通步和快捷步逐点等价，两个判据互推 | 尚未证明测试对所有参数成立 |
| 首次落点与合流 | FirstJoin、CutCollision、RecordBarrier、OrdinaryFirst，门槛分类及无界轨道导致的不可见合流 | 推广至全体样本的加权分量统计、周期修正标签的密度与熵差 |
| 三点跨支与残余 | LandingMargins、DeepTriple、WordTriples、ResidualTriple、ResidualBudget | 从公开 first_landing 到 Margin 的极限接口。固定未知端点的相对覆盖仍未证明 |
| 高度收益 | HeightGain、PeakRatio、Proofs/HeightIteration | 整数轨道有限偏移界到乘法词极限之间的误差传递，controlled_descent 的导入。固定比例总遗漏收缩仍未证明 |
| 发散主干 | BoundedBasin 的共同界和单项比较、SlowCylinder、SixReturn、CompetingBridge 的具体路径 | 单项判据的乘积展开、分层计数与极限。排除发散仍未证明 |
| 竞争词 | CompetingBridge 的具体等成本族、[有限预算与双重计数](../counting/COMPETITION.md)、[指数词双射](../../Proofs/WordClock.lean)、[有符号有限预算](../../Proofs/SignedBudget.lean) | 无限加权求和、一般签名递推、最低成本稀疏界、大组质量、原子比、局部复杂度与 173 号稿的衔接 |
| 三倍坏边 | SignEdges、BoundaryDescent、NineDescent、DeepReturn 的算术部分 | 坏边倒数和传递、尺度极限、无理旋转、正下密度应用。可和性仍未证明 |
| 高频与多点 | ScaleVariance、OverlapShift、SingleShift、ProgressionCuts、PhaseFork 等的有限引理 | 方差矩界、单平移联合律、傅里叶与 Gowers 一致性、等差数列乘积律及多点覆盖熵，需先复核纸笔论证 |
| 多对合流与有限图 | BandPair 与相关落点引理 | 有限图停止性、尾质量、最大可行质量收敛及标签完备性。指定配对次指数覆盖仍未证明 |
| 外部解析结果 | [Mazur 反例正下密度](../../External/README.md) 已在独立工具链中接入 | Banthia 工程仍需锁定版本并接通。PT、CLT 条件与 355 号稿复核不能当成无条件 Lean 定理 |

## 步进与高度归约

1. `ordinary_iff_shortcut` 对所有自然数成立。普通步奇数分支需要两步对应一次快捷步，证明单独处理只剩一步的情形。
2. `gates_iff_pairs` 组合两个快照命题，避免对两种迭代定义作隐式替换。
3. `heightIteration` 假设每层计数在统一误差 e 内可分解为固定量 f 和暂时遗漏，且暂时遗漏满足 PeakRatio.transfer 的比例条件。若第 t 轮总遗漏为 M(t)，则
   $$4^t(M(t)-f-7e)_+\le 3^t(M(0)-f-7e)_+.$$
   这是自然数计数版本，不要求将误差项设为零。

## 审计后保留的缺口

已补有限预算和合并质量公式。正表条件下的归一化、前缀到壳层的计数转换均已有证明。任意有限深度的正尺度表已构造。[外部接入](../../External/Density.lean) 已证明 density 输入，仍需独立证明 sparse。分析层另行评估 Mathlib 和外部代码的版本兼容性，明确区分条件接口和已经接通的证明。发布前核对作者署名、许可、外部来源和 CI 首次运行。

## 窗口、反链与有限覆盖

[WindowBridge](../../Proofs/WindowBridge.lean) 衔接窗口偏移、反链、覆盖和预算。

- RealWindow.offset 经 wordOffset 推到全部合法指数词，允许偶终点。EntropyCut.sameClock 经 syncAntichain 推出无重复主线的同步源在共同深度上彼此不能经正步数到达。这里的映射是参数。该路线所需的首落和固定截断密度结果、窗口渐近式及最低点尾界尚未接入。
- ExitSieve 给出越界分支和计数传递。FoldShell.permanent 给出永久遗漏上界，StrictFold.strict 在无界尺度族上证明相对未扣锚点的界严格改善。严格性本身不保证正比例改善。
- WordCover.partition 将未覆盖精确拆成终点遗漏和终点安全但无低高度前缀匹配。coveredWords 把奇数候选池中的覆盖等价改写成合法指数词的存在性。CoverBudget 使用整段整数，不能默认该段全为奇数。
- uncoveredBudget 合并 CoverBudget.few 与 transfer。令 B 为正区间长度，区间 [b,b+B) 满足 b+B ≤ 2N，且 2^d ≤ N。若至少八分之一的候选满足 Early，记 U 为未覆盖数，M 为 d 步终点在高度 2N 下的遗漏数（按起点计），F 为不满足 EqWord 的有序对数，L 为 Late 候选数，则
  $$B U \le B M + 16(F + B L).$$
  要由此推出 U=o(B)，足够证明 M,L=o(B) 且 F=o(B²)。这些条件均未证明。尤其 F 统计所有不匹配对，即使每行都有很多伙伴也可能很大。分组后的有限恒等式已证明，仍缺相应的渐近控制。

## 有限等价类和覆盖质量

[WordClasses](../../Proofs/WordClasses.lean) 在区间 [b,b+B) 的偏移量 Fin B 上建立 EqWord d 的 Setoid。keys 无重复地枚举实际出现的 (run, odds)，members 返回偏移量。group 和 weighted 允许任意自然数权重，包括零权重和空区间。每类质量为该类各点权重之和。

[ClassMass](../../Proofs/ClassMass.lean) 对同一区间内的 Safe H 证书证明整类覆盖。若类 C 的质量为 m(C)，则

- coverageMass 和 uncoveredMass 分别把已覆盖、未覆盖点的总权重写成相应类别的质量和。
- squareSum 把各类质量平方和 E(d) 写成所有匹配有序对的权重乘积和。offDiagonal 单列自配对。gain 对任意 t ≥ d 给出 E(t) 与 E(d) 之差，恰为新增匹配有序对的权重乘积和。
- failureComplement 对单位权重证明 E(d)+F=B²，F 使用 CoverBudget.failures 的定义。
- uncoveredSquare 证明 U² ≤ K₀ E₀，其中 U 为未覆盖总权重，K₀ 为没有安全证书的类数，E₀ 为这些类的质量平方和。单位权重下，若 K₀ E₀=o(B²)，即可推出 U=o(B)。该渐近条件尚未证明，总平方和无法单独判定哪些类有证书。

可用 lake build Proofs.ClassMass 验证以上两模块。例子覆盖空区间和 [4,7) 在深度 0、5 的合并。


## 近期补入的有限结论

- [ClassMerge](../../Proofs/ClassMerge.lean) 给出等时未覆盖质量的减少量及新增配对的三项分解。[ResidualMass](../../Proofs/ResidualMass.lean) 给出未覆盖类的大小分组界、永久与暂时遗漏的精确分解及固定区间的最终稳定性。
- [ShellBridge](../../Proofs/ShellBridge.lean) 在标准二倍壳层证明终点决定奇步数，接通等时与错时未覆盖数之差、单步越界及后段筛选。[MultiCover](../../Snapshot/MultiCover.lean) 在正指数二幂长度及所列区间、时钟条件下使用 SeedMass.seeds 消去早期种子比例假设。
- [SignedBudget](../../Proofs/SignedBudget.lean) 定义整数成本及负预算，给出累计差式和非负上限的二进加权分子递推。未定义无限级数。
- [AntichainMass](../../Proofs/AntichainMass.lean)、[ClockTransfer](../../Proofs/ClockTransfer.lean)、[FreshMass](../../Proofs/FreshMass.lean) 覆盖有限事件互斥、截断原子传递和首次时刻筛选。
- [EnergyIteration](../../Proofs/EnergyIteration.lean)、[AtomBridge](../../Proofs/AtomBridge.lean)、[PoolBridge](../../Proofs/PoolBridge.lean) 对满足递推等前提的原子表给出能量和高度池估计，未完成实际无限质量及极限接口。

## 审计后修复与最新快照

- [DensityBridge](../../Proofs/DensityBridge.lean) 接通翻倍不变性、前缀计数到壳层下界及条件结论 convergenceFromShells。核心的第一个输入已由 CollatzDensity.density 提供。尚缺任意稀疏度与起始尺度下可找到的终点遗漏小壳层。深度可依赖壳层，量词见[证明链审计](../audits/AUDIT_CHAIN.md)。
- [ClockSafety](../../Proofs/ClockSafety.lean) 接通 [PhaseTransfer](../../Snapshot/PhaseTransfer.lean)、ScaleVariance、OverlapShift 与主时钟的步进和奇步计数。coveredConverges 证明被覆盖起点收敛。高度至少为 2 时，已覆盖起点的限高安全性还等价于其自身前缀不越界。
- [PooledCertificate](../../Snapshot/PooledCertificate.lean) 对齐有限源池、原子和周期能量的缩放。[PositiveEnergy](../../Proofs/PositiveEnergy.lean) 在 PositiveTables 假设下消去正尺度因子。该假设要求给出正比例常数、递推与各层条件。
- [PackingEnergy](../../Snapshot/PackingEnergy.lean) 给出长度为 2^d 的区间上的加权类大小平方和界。[JointEntry](../../Snapshot/JointEntry.lean) 将 EndKey 的首次新增与 Fresh 对应。[PortalWeights](../../Snapshot/PortalWeights.lean) 验证有限周期权表的逐点不等式，[PortalCount](../../Snapshot/PortalCount.lean) 将其推至逆像与访问计数上界。以上有限结论尚未推出 sparse。

## 跨类收益与首次合流前的门户计数

- [CrossBound](../../Proofs/CrossBound.lean) 中，设深度 d≤t，总权重 W，未覆盖权重减少量 Δ，旧覆盖与旧未覆盖两组在 t 时的交叉项 X（含两个方向）。总有 X≤2WΔ。若区间中每个 Safe 见证的权重均为正，另有 2Δ≤X。单位权重自动满足这一条件。两个界均未证明 X 的非平凡下界。
- [PortalUnion](../../Snapshot/PortalUnion.lean) 在无重复主线上证明首次合流前到达同一门户的时刻约束，并对有限多个门户合计。[PortalMass](../../Snapshot/PortalMass.lean) 将此界转换为固定奇步数下的起点计数上界。适用范围和量词见[证明链审计](../audits/AUDIT_CHAIN.md)。

## 有限原子表与计数界

- [TableConstruction](../../Proofs/TableConstruction.lean) 的 positiveExists 从模三幂的翻倍周期构造任意有限深度的共同正分母。absolutePool 无需传入表格。absoluteCut 仅保留源截断足够大的条件。详见[修复记录](../audits/RISK_FIXES.md)。
- [WidePacking.pull](../../Snapshot/WidePacking.lean) 将固定奇步数及终点筛选的计数平方界扩展到长度 q·2^d 的完整区间，右端费用相应乘 q。
- [DensityBridge.sparseIff](../../Proofs/DensityBridge.lean) 证明任意深度可选的 sparse 输入与永久遗漏比例的下极限为零等价，以整数不等式表述。该等价性本身不提供稀疏估计。
- [JointEntryMass](../../Proofs/JointEntryMass.lean) 证明正切点、奇源的联合终点计数等于首次新增量的有限和，支持与首次时刻无关的固定权重。未将定长逆向词的渐近覆盖假设作为已证输入。

## 主线时钟与入口

[ClockCap](../../Snapshot/ClockCap.lean) 对给定奇步数和有限时长作合并计数。[EntryClock](../../Proofs/EntryClock.lean) 将 EntryWindow 对接主工程。Entry 要求第一次进入主线值域，允许两侧时钟不同。FirstClock.Fresh 则要求第一次同下标相遇，两者不可互换。

[SpineShift](../../Snapshot/SpineShift.lean)、[SpineMass](../../Snapshot/SpineMass.lean)、[SpineMedian](../../Snapshot/SpineMedian.lean)、[SpinePort](../../Snapshot/SpinePort.lean) 分别处理时钟差、有限质量预算、双目标路径和首次入边。SpinePort.incompatible 在无重复主线且已有等时见证的前提下限制抵达另一前驱的时钟。这里没有把该前提推广到周期轨道。

[ClockSection](../../Snapshot/ClockSection.lean) 处理允许两侧不同快捷时长、奇输入次数相差一次的奇数截面。antichain 需要无重复主线，不能用来排除非平凡周期。通过主线入边和截面得到的计数不自动成为全体反例密度估计。

## 2026-12-28 终点遗漏

在壳层 [2^d, 2^(d+1)) 走 d 次快捷步。若终点从此不能在高度 2^(d+1) 内到 1，记为未认证。M 是相应起点数。按终点去重后，每个终点对应唯一奇步数 s（WordClasses.uniqueEndpoint）。令 U 为未认证终点的 3^(-s) 之和。Lean 中以 W = 3^d U 表示，见 [support](../../Proofs/CoverProgress.lean)。未认证包括将来会越界的收敛轨道。

- CoverProgress.uniform 对任意正整数 A 给出 M/2^d ≤ 50/A + A² U。证明以 fee 的平方控制加法修正及一个源间距，配对相差 2^i 的起点来界定平均 fee，再截去 fee 大的起点。这个界没有深度损失。
- [DepthBarrier.supportLower](../../Proofs/DepthBarrier.lean) 取 A = 51c。若 M/2^d ≥ 1/c，则 U ≥ 1/(51c)^3。[外部接入](../../External/Support.lean) 用反例正下密度推出每个充分大 d 都满足同一个正下界。因此沿无界深度使 U 趋零即可推出猜想。尚无这个上界。固定深度也有障碍，floorBound 对任意 N>0、k≥max(d,2) 给出 tail N d N N ≥ ⌊N/2^k⌋。
- [EnergyProgress.persistent](../../Proofs/EnergyProgress.lean) 与 necessaryBands 给出跨高度的单带必要下界。bad 统计整个三进制区间，含未被壳层命中的点。高于安全门槛的点自动计入，故该下界单独不能迫使实际命中的低层聚集。
- [ClockProgress.portPacking](../../Proofs/ClockProgress.lean) 在无重复主线上合并不同入边及双时钟标签的平方和预算。[NegativeRoute](../../Snapshot/NegativeRoute.lean) 收入切点旋转、分离和记录分解。无重复前提不适用于周期。
- 新笔记《高度势函数与固定时钟的密度分解》《固定首次入边_双时钟重数与修正覆盖》的无限密度换权、祖先尾衰减与修正弧渐近估计仍未完整形式化。有限时钟预算没有给出这些极限。

## 2026-12-28 实际可达支持与中心窗口

[ReachSupport](../../Proofs/ReachSupport.lean) 的 highAny 给出 s≥5d/8 的加权支持上界 (5/6)^(d/8)，权为 3^(-s)。低侧的 lowDecay 和 ninths 控制起点比例，不能直接换成去重终点权重。

[CentralSupport](../../Proofs/CentralSupport.lean) 在任意连续 2^d 个起点上证明 (2s-d)² 的平均值恰为 d。若永久遗漏起点比例至少 1/c，则窗口 (2s-d)²≤2cd 内仍有至少 1/(2c) 的起点为永久遗漏。经统一修正尾界，窗口内永久遗漏终点的去重权重至少为 (102c)^(-3)。[necessaryCenter](../../External/Support.lean) 从反例推出同一 c 对每个充分大 d 均适用。convergenceFromWindow 改用高度 2^(d+1) 的安全判定作为可检验的充分条件。对每个正整数 c，仍须在任意大深度找到一次低于该阈值的窗口。Lean 中 c=0 的测试自动成立。

[ReachEnergy](../../Proofs/ReachEnergy.lean) 的 exactSupport 仅保留实际命中且在相应高度未认证的点。necessaryReachBands 已接外部密度。[ClockResidue](../../Proofs/ClockResidue.lean) 证明整商定位及单位源余类周期。单位源限制未推广到全部源。

新增快照 AncestorPressure、MovingCeiling、LateGap、MinimumSpread。最低祖先约束、晚入边避开固定低区、有限计数及短逆分支已接入。两篇新笔记涉及的密度倍率、移动时钟渐近估计未全部形式化，不能直接替代中心窗口上界。截面稿 W 与这里的加权支持定义不同。

验证还包括 scripts/audit_support.py。它以独立整数递推核对 Lean 的终点、奇步数、偏差平方及修正量，并检查完整壳层的去重和高侧界。有限枚举不验证渐近结论。

## 首次越界、最低祖先与逐组计数

新增 [ForkCollision](../../Snapshot/ForkCollision.lean) 和 [FloorUnion](../../Snapshot/FloorUnion.lean)。前者处理相同首次越界时刻下的相遇与分叉，后者选择最小祖先及其首次到达时刻并证明有限覆盖界。

[AncestorExit](../../Proofs/AncestorExit.lean) 的 exitGap 组合相遇对齐、奇步时钟与分离不等式。belowUnit 将最低祖先选择接到三进制单位祖先界。transfer 给出整数缩放的两个常数界，单位祖先下界仍是输入。listLower 从单组质量占比和逐格上界推出名单长度限制。临界联合审计中的渐近筛选与逐组上界本身尚未证明。
后续同步的 FloorUnion.sparse 给出具有小祖先的壳层起点数上界。该计数与中心窗口坏终点的加权支持量不同。

## 三会话整合与收敛对照

[FloorUnion](../../Snapshot/FloorUnion.lean)、[FloorBand](../../Snapshot/FloorBand.lean)、[FloorTernary](../../Snapshot/FloorTernary.lean) 与 [FloorDensity](../../External/FloorDensity.lean) 已串联。SparseScreen 与全体收敛等价。该条件要求对每个 c 和起始深度 L 都能找到合适尺度与筛选证书，目前没有无条件构造。[FlowCover](../../Proofs/FlowCover.lean) 将混合深度的三进制余类名单转成守恒权重树。若对每个 c、L 都能覆盖全部相关未认证源且名单成本满足严格预算，则 CoverCertificate.convergence 推出全体收敛。没有证明这样的名单总是存在。

[ClockEscape](../../Snapshot/ClockEscape.lean) 给出无重复主干下的缺额约束。[FloorVisits](../../Snapshot/FloorVisits.lean)、[FloorRoot](../../Snapshot/FloorRoot.lean)、[LandingTile](../../Snapshot/LandingTile.lean)、[MobileLedger](../../Snapshot/MobileLedger.lean) 支持固定目标与移动首落分析。通过 [FloorRootDensity](../../External/FloorRootDensity.lean) 接入指定目标的前驱密度。

[FloorCheck](../../External/FloorCheck.lean) 中 SweepAudit.ordinaryBasin 对目标 1 无条件证明，中心窗口、祖先及三进制筛选后，再按 rootSweep 预算删除两组时钟格，依然保留正加权支撑。它计入的是能到 1 的终点。试图仅凭这些筛选推出支撑消失，会遇到这个对照。需要额外使用例如最小反例的未来避低区条件。该对照不涉及所有轨道收敛的假设。

## 最小反例的逆向余类与未来轨道

- [FutureFloor](../../Proofs/FutureFloor.lean) 对最小不收敛三进制单位 a 给出未来每个点的所有正向前驱 y 必须满足 2a≤3y+1，若 3 不整除 y 则 y≥a。这里没有假设轨道无重复。
- [ReverseSieve](../../Proofs/ReverseSieve.lean) 将任意有效逆向证书提升至整个同余类。[ReverseExact](../../Proofs/ReverseExact.lean) 证明对每个固定深度 d，此类证书恰好检测存在三进制单位祖先且该路径满足 2^d<3^s。它不检测全部异时合流。到达最小根的单位路径的每段终止于根的后缀都满足反向不等式。
- [ReverseTable](../../Proofs/ReverseTable.lean) 用 Lean 内核核验 40 条证书。运行 python3 scripts/generate_sieve.py 可再生表。脚本枚举出这些类覆盖模 6561 的 2044 个单位余类，共有 4374 个单位余类。该计数来自 Python，Lean 证明的是逐条排除及其适用范围。不能从有限覆盖率推断极限。
- [FiniteCorridor](../../Proofs/FiniteCorridor.lean) 联合 MobileFuture.exclude73、有限逆向表、三进制名单和移动首落名单，证明新计分不高于 CorridorTest.screen。[外部桥接](../../External/FloorCheck.lean) 以 CorridorAudit.equivalence 证明加强测试与全体收敛等价。尚未证明所有候选 a 和参数 c,L 都有得分严格低于阈值的证书。InverseExit、MobileOctaves 的有限互斥性及跨门槛费用界尚未推出这种全称结论。

## 原始前驱筛选与前向检查时限

这里称不被 3 整除且没有更小三进制单位前驱的正整数为 MinimalUnit。它不必是全局最小反例。即使它不收敛，也不能直接说它未来不会下降到自身以下。

- [PrimitiveRoots](../../Snapshot/PrimitiveRoots.lean) 与 [PrimitiveDensity](../../External/PrimitiveDensity.lean) 将反例正下密度转移到 MinimalUnit 中不收敛的部分。PrimitiveAudit.pressure 给出相应有限筛选的必要下界。
- [PrimitiveAll](../../Snapshot/PrimitiveAll.lean) 用 exactDepth 证明所有深度的扩张逆向余类证书共同使用，仍有至少 1/600 的起点留下，截点为 2^d 且 d≥216。PrimitiveTail 和 PrimitivePeriodic 量化长逆前缀与短程过滤的计数误差。
- [ScreenHorizon](../../Proofs/ScreenHorizon.lean) 证明当 d≥1500000、R≤d+⌊3d/4⌋ 时，至少 2^d/1200 个小于 2^d 的起点通过 [PrimitiveSieve.Screen](../../Proofs/PrimitiveSieve.lean)。证明用 MinimalUnit 的下界减去小起点和前 d 步奇步数过少的例外。其余点在规定时限内不能到达 1。这里不假设反例存在，常数未优化。通过筛选不能证明永不收敛。
- 移动落点侧新增 MobileCount、MobileSuffix、MobileLists、MobileGap。逆向出口侧的 ExitBarrier 给出固定出口下排除短扩张前驱的条件。两者还没有给出全体反例所需的无条件稀疏性。

## 前驱集合的自然密度与跨会话接口

[UnitDensity.existsDensity](../../External/NaturalDensity.lean) 给出 MinimalUnit 的自然密度 p≥1/600。周期近似为 ShortPass (9k) 在长度 3^(9k+1) 的一个周期内的占比，误差至多 44(9k+1)(19/20)^k。它统计所有没有更小三进制单位前驱的三进制单位，未要求轨道不收敛。[PeriodicApprox](../../Proofs/PeriodicApprox.lean) 处理任意前缀，[DyadicSampling](../../Proofs/DyadicSampling.lean) 给出步长 2^r、偏移 b<2^r 的有限计数误差，误差项包含倍率 2^r。

| 研究方向 | 工程接口 | 下游使用时需保留的限制 |
|---|---|---|
| 一号的低区后越界 | [InverseExit.disjoint](../../Snapshot/InverseExit.lean)、[ExitBarrier](../../Snapshot/ExitBarrier.lean) | 固定逆向奇步深度的互斥不能直接跨深度求和 |
| 二号的移动名单 | [MobileTail.primitiveClock](../../Snapshot/MobileTail.lean) | 须给出前驱步数上限 H。固定名单和逐门槛改变的名单需区别处理 |
| 三号的多时刻下降 | [ForwardDensity.necessary](../../External/ForwardDensity.lean)、[ForwardFloors.Falling](../../Snapshot/ForwardFloors.lean) | 对给定 d,m 需 378(B+m)≤d。下降发生在后续点的前驱中，不断言轨道值逐步下降 |

接下来的共同问题是让多时刻下降和移动落点计数作用于同一批源，并在例外集依赖整张名单的情况下控制共享尾段。纸笔审计中的四块回传和渐近上界尚未全部落入 Lean。

## 同一批起点的共享首落约束

[SharedShell](../../Proofs/SharedShell.lean) 在前缀中选出一个二倍壳层。选择期间谓词固定。对计数下界常数 C 和起始深度 l，所选深度 d 满足 l≤d<l+2C，不能据此认定每个深度都满足壳层结论。

[SharedDensity.necessary](../../External/SharedDensity.lean) 连接 ForwardDensity.necessary 和 SharedGate.batch。若存在反例，先固定前驱下降的长度 m 并选择壳层，再允许选择任意门槛 B、时间 n 和 r 个锚点 U。记 N=2^d。当 2n≤B、2nN<BW 且 4C·2W(n+1)r≤N 时，同一壳层仍有超过 N/(4C) 个满足 Selected 和 Falling 的起点未被名单计入。未计入的原因包括 n 步内未首落，以及与给定锚点没有符合 HighFloor 的合流见证。没有推出这些起点永远不合流。

| 会话给出的工具 | 计数对象 | 适用边界 |
|---|---|---|
| [ExitDeadline.stage](../../Snapshot/ExitDeadline.lean) | 限时内一直不低于门槛的起点 | 给出一次门槛变化的误差，迭代需保留每步参数 |
| [SharedGate.project](../../Snapshot/SharedGate.lean) | 高前驱下界处合流的两个单位源 | 两侧时钟可以不同，不要求主干无重复 |
| [GatePacking.packing](../../Snapshot/GatePacking.lean) | 至少与名单中一个锚点满足 Link 的源 | 需要半径和宽度预算 |
| [SharedFloors.clock](../../Snapshot/SharedFloors.lean) | 首落值替换到原始单位前驱后的时钟 | 排除 Fault，并要求该首落值实际到达所选最小反例 |

[TraceWindow](../../Proofs/TraceWindow.lean) 证明 SharedTrace.Captured 与存在某个名单锚点满足 SharedWindow.Reached 等价。两种计数的预算参数相同时，TraceWindow.batch 可替代 SharedWindow.batch。对乘以 20^k 的计数，旧上界比新上界多出 2W(n+1)·22·19^k·2^l·9k。这是上界之差，未声称实际覆盖数减少。该改进依赖截点前相遇的定义，不能直接移到任意未来相遇。

### 首落后的相遇与名单规避

[SharedDensity.afterLanding](../../External/SharedDensity.lean) 在存在反例的假设下先选壳层，再允许按该壳层选择名单和参数。满足 [DeadlineTrace](../../Proofs/DeadlineTrace.lean) 的时间、尺度与费用条件时，壳层中超过 2^d/(4C) 个起点同时满足 Selected 与 Falling，按时首落，且从出发至首落后 H 步均未碰到名单中任何轨道。名单一侧的时钟没有上限。更换名单可以改变保留下来的起点。

[DelaySchedule.allTimes](../../Snapshot/DelaySchedule.lean) 计入任意首落时刻，源侧相遇截止于首落后 9k 步。[OrbitCharge.uniform](../../Snapshot/OrbitCharge.lean) 计数首落值本身落在名单轨道上的情形。[PairTrace.finite](../../Snapshot/PairTrace.lean) 给定有限门槛后才取得首次合流值上界，仍缺少随门槛增长的有效控制。

[FloorLadder.ladder](../../Snapshot/FloorLadder.lean) 从后段 HighFloor 沿满足间隔条件的时刻反推更高的前驱下界。应用到 [ExitTransport](../../Snapshot/ExitTransport.lean) 的出口簇时仍需证明后段高度条件。上述结果没有排除任意晚的首次合流。

[SharedDensity.scheduleOutside](../../External/SharedDensity.lean) 使用 [ScheduleShell.retain](../../Proofs/ScheduleShell.lean)。同样先选壳再选名单，保留超过 2^d/(4C) 个起点，但结论允许两种情况。

* 从未在门槛 2^j 首落。
* 有首落，且从出发至首落后 9k 步均避开名单轨道。

内层数值条件的一个可行例为 d=50000，J=1200，k=3600，w=12，b=35613，j=46423，T=129600，W=(4T+1)·2^(d−j)，V=(4T+1)·2^(d−b)，M=2^(b−100)，C=1000000。该例仅用于说明预算，未断言外部密度定理给出的常数或壳层恰取这些值。要从此分支单独取得已首落者，还须扣除未首落者或从计数证明中直接保留按时首落条件。

### 同一预算内保留按时首落

[TimedSchedule.rejected](../../Proofs/TimedSchedule.lean) 直接估计 Catch 与 Late 的并集。Late 表示截至 T 仍未严格低于 2^(d+1−w(J−1))。沿用 ScheduleShell.cost 即可同时去掉这两类起点。[SharedDensity.scheduleLanded](../../External/SharedDensity.lean) 因此加强了 scheduleOutside，保留相同的数量下界，并给出每个保留点在 T 步内首次到达不超过 2^j 的值。名单可以在选壳后确定，但必须对整批源共用。

[DelayChain.chain](../../Snapshot/DelayChain.lean) 和 [ChainFirst.gates](../../Snapshot/ChainFirst.lean) 给出相邻门槛指数相差 3k+11 时跨 m 层的时间下界 m(9k+1) 以及例外数上界。[PairDelay.reduce](../../Snapshot/PairDelay.lean) 在双方均首落、双方均避开对方轨道至自身首落后 9k 步时，将首次合流点的性质等价转移到截断后的两条轨道。该等价本身不保证存在合流。

### 从固定名单到双向规避

[PairRetention.lower](../../Proofs/PairRetention.lean) 对有序对作双重计数。固定任一集合内的伙伴，若至多 R 个起点违反单向条件，则双向合格的集合内有序对至少有 (|P|−2R)|P| 个，减法截断到零。此处无需独立性，抽象计数允许对角线。

[TimedPair.retain](../../Proofs/TimedPair.lean) 将单向坏事件取为逾期或在窗口内撞上另一方轨道。对角线自动排除。取单锚点预算时，[SharedDensity.pairLanded](../../External/SharedDensity.lean) 在反例存在及参数条件下选出同一壳层内两个不同的 Selected 且 Falling 起点。两者均按时首落，至各自首落后 9k 步仍避开对方完整轨道。两个方向分别计算的首次相遇事件都可等价转移至截断后。没有假设两方向首次相遇值相同，也没有保证这两个起点属于同一盆地。[PairCycle.shiftValues](../../Snapshot/PairCycle.lean) 另给出对两个相遇值的联合谓词的转移。

[JointDelay.joint](../../Snapshot/JointDelay.lean) 在排除 Loss 后联合控制跨门槛的总时钟和奇步时钟。下层须在 T 以内到达，且需满足指数间距和参数范围。

[CycleArms.criterion](../../Snapshot/CycleArms.lean) 表明，两个大于 1 的起点若沿各自方向的首次相遇点不同，则存在不收敛的正周期轨道。命题没有断言这种不一致必然发生。

[TimelyJoint.retain](../../Snapshot/TimelyJoint.lean) 对单个源在原时间预算以外加计 JointDelay.billAt 乘壳层指数 d，保留按时首落且避开联合例外集的样本。extend 从较高门槛的首落时刻 r 起给出至 r+m(9k+1)+9k 的规避窗口。[WindowCatch.sandwich](../../Snapshot/WindowCatch.lean) 用下一次低门槛首落所需时间和落点是否在名单轨道上，给出窗口覆盖的充分条件和必要条件。多层约束尚不能自动用于 pairLanded 选出的那一对。

### 多层门槛与周期分支

[JointPair.retain](../../Proofs/JointPair.lean) 使用 [JointPair.column](../../Proofs/JointPair.lean) 同时删除逾期、窗口内相遇与联合时钟例外。把预算增加到单锚点费用加 d·JointDelay.billAt 后，[SharedDensity.jointLanded](../../External/SharedDensity.lean) 在反例存在和相应参数条件下选出同一对不同的 Selected 且 Falling 源，双方均满足 Strong 与首次相遇转移。[FastChain.avoid](../../Snapshot/FastChain.lean) 可用于这对源的每一侧。在满足层高与步长条件时，跨 m 层至少增加 m(27p+1) 个快捷步和 m(12p+1) 个奇步。

[CycleDensity.equivalence](../../External/CycleDensity.lean) 将非平凡周期的存在等价为所有充分大的双壳层中双向首次相遇点不同的有序对占固定正比例。它不检测无重复的发散轨道。[PairPrune.retain](../../Proofs/PairPrune.lean) 可直接从任意有序对事件中删除双向例外，不要求该事件分解成两个单点条件。

### 消去费用假设后的结论

[EffectiveFee.small](../../Snapshot/EffectiveFee.lean) 控制归一化费用，[EffectiveScale.fit 与 scale](../../Snapshot/EffectiveScale.lean) 提供具体整数参数。对固定密度常数 C，当 d≥1120000 且 d≥C 时，选 r≥100 满足 11200r≤d≤2^r，令 J=112r、j=64J、k=6J。单锚点情形无需另行假设费用不等式。

* [SharedDensity.jointEffective](../../External/SharedDensity.lean) 在存在反例时，对给定的合格前驱时钟范围选壳，给出双向 Strong 的两个不同起点。结合 [EffectiveClear](../../Snapshot/EffectiveClear.lean)，[clearShell](../../External/SharedDensity.lean) 在充分大尺度得到更简单的表述。选好壳 [2^d,2^(d+1)) 后，任取至多 d 条完整轨道，超过 2^d/(4C) 个 Selected 且 Falling 的源从时刻 0 到 3d 均避开它们。每个源在 20d 步内累计至少 5d/4 个奇步。同一壳还有两个不同的此类源，彼此在各自前 3d 步内避开对方完整轨道。不同名单的保留集可以不同。
* [SharedDensity.cycleEffective](../../External/SharedDensity.lean) 在存在非平凡周期时，对每个充分大的 d，都有至少 2^(2d)/(2C) 个同壳有序对满足 [JointMismatch.Kept](../../Proofs/JointMismatch.lean)。这些对的首次相遇点不同，并且双方都通过联合筛选。reduce 在底层指数不高于 j 时保留截断后的不同相遇点。数量按原始有序对计算，不能当作不同截断落点的个数。
* [AdjacentDensity.equivalence](../../External/AdjacentDensity.lean) 进一步将周期判据缩到有向相邻入口 z、v，要求 z 为奇数、2v=3z+1、v 模 9 余 8 且 z<v。[AdjacentPacking.sparse](../../Snapshot/AdjacentPacking.lean) 在每条候选边至少一端质量小的假设下给出上界。尚未证明这个小质量假设。cycleEffective 针对一般错位事件，不自动保证相邻入口。

上述筛选没有排除在有限窗口以后合流，也没有证明发散轨道不存在。

[MutualFamily.select](../../Snapshot/MutualFamily.lean) 给出从二元条件选取有限族的通用引理。若每列坏点数乘 A 至多 R 且 2mR 小于 A 乘候选数，则可选 m 个位置，使不同位置间双向均非坏。要推出所选值互异还须排除对角线。

### 指数规模族与固定相邻入口

令 N=2^d，m=2^⌊d/224000⌋。[FamilyDensity.necessary](../../External/FamilyDensity.lean) 在存在反例时给出无界多个壳层，每层能选出 m 个不同的 Selected 且 Falling 起点。[EffectiveScale.disjoint](../../Snapshot/EffectiveFamily.lean) 证明任意两个不同成员若相交，双方相交时钟都严格大于 3d。m 对 d 指数增长，占整个壳层的比例趋零。[FamilyControl.one](../../External/FamilyControl.lean) 表明最终到达 1 的轨道也能满足同样的早期分离性质。

[SharedDensity.lateRectangle](../../External/SharedDensity.lean) 证明下述条件等价于存在非平凡周期。可以固定相邻入口 z、v 和两个目标 b、c，使所有充分大的壳层都能选出两族各 m 个起点，分别到达 b、c，族内满足上述分离。每一对跨族起点沿各自轨道首次接入对方轨道的值分别为 z、v，两个时间都严格大于 3d。这里 z 是奇数，z<v，2v=3z+1，v 模 9 余 8。

[ArmFamilies.cross](../../Proofs/ArmFamilies.lean) 利用同族另一成员必经相同入口推出时钟下界。两侧首次相遇值不同，不能将其描述为两个起点在同一时刻相遇。该判据保留跨族全部配对的入口信息，尚未排除这样的两族，也不处理无重复发散。

### 正比例的迟合流与首次稳定

[SharedDensity.lateMass](../../External/SharedDensity.lean) 给出了比仅计数稀薄子族更直接的壳层估计。存在非平凡周期，等价于有固定的相邻入口 z、v 和常数 C、L，使任意 d,e≥L 及左右两份长度分别小于 d、e 的名单，都有超过 2^(d+e)/C 对起点满足 LatePair。左侧至 3d、右侧至 3e 均避开各自名单中的完整轨道，双向首次接入分别在 3d、3e 之后，接入值恰为 z、v。证明在两侧分别用 [LateBasin.retain](../../Proofs/LateBasin.lean) 将入口加进名单，再用 [RectMass.strict](../../Proofs/RectMass.lean) 计数整个笛卡尔积。入口固定，保留的源可以随名单改变。

[StableDensity.baseDensity](../../External/StableDensity.lean) 先给出指定奇单位根 a 的前驱中满足 MinimalUnit 的前缀计数下界。[StableDensity.necessary](../../External/StableDensity.lean) 在存在反例时可把指数规模族限定到同一个最小单位反例根 a 的前驱中。Base a x 表示 x 到达 a，且 x 自身没有更小的三进制单位前驱。它本身不保证 x 不收敛。StableDensity.one 对根 1 仍能构造 Base 与 Falling 同时成立的族。

[StableSplit.classify](../../Proofs/StableSplit.lean) 在 Minimum a、Base a x、a<x 下分类。首次稳定指首次到达根 a 的轨道上且 a 为该点的最小单位前驱。若 a 没有正时间返回，首次稳定必经 2a 到 a。若 a 有正时间返回，首次稳定值 z 满足 2z≥3a+1、z 模 9 余 2 或 8。两个条件分别与对应的返回性质等价。这里的最小性只针对不被 3 整除的正整数。该二分针对选定的根，不能据其中一支排除其他分量。

[MovingFrame](../../Snapshot/MovingFrame.lean) 和 [PortSuffix](../../Snapshot/PortSuffix.lean) 提供有限时钟及跨门槛计数。[ArmPort](../../Snapshot/ArmPort.lean) 区分入环前的名单覆盖。研究稿中的渐近临界指数及依赖首落表比较的结论未在此列为已形式化。

[SharedDensity.stableMass](../../External/SharedDensity.lean) 将上述二分施加到同一壳层的正比例来源。若存在反例，固定 a,C,B,L 后，任给 s≥L 与 378(B+m)≤s 的 m，可选 s≤d<s+2C，使超过 2^d/(4C) 个起点同时满足 Base、Selected、Falling、Guard，并避开 a 的完整轨道至 3d。每个起点都在有限时间首次稳定，时刻严格晚于 3d，此后一直稳定。该正比例结论没有要求这些来源之间两两规避。

### 指定前驱分支的密度

[BranchDensity.mass](../../External/BranchDensity.lean) 在 Minimum a 下适用于任意固定的 b，要求 b 不被 3 整除且最终到达 a。[UnitLift.bounded](../../Proofs/UnitLift.lean) 为 b 找到不超过 6b 的奇单位前驱，至多四个快捷步即可到 b。因此 b 可以是偶数。常数 C、B、L 可以依赖 b。给定 s≥L 与 378(B+m)≤s，可先选 s≤d<s+2C，再任取少于 d 条轨道作为名单。超过 2^d/(4C) 个壳内起点满足 StableSource、至 3d 避开名单，并在 3d 以后到达 b。若 a 的轨道不访问 b，[StablePort.splice](../../Proofs/StablePort.lean) 保留从 b 到首次稳定的整段时钟。换 b 可以换壳，不能直接求和这些下界。

* 无正返回时，[freePort](../../External/BranchDensity.lean) 配合 [PortTable](../../Snapshot/PortTable.lean) 从候选根模 9 条件选出 j 属于 {1,2,5} 的分支。源的末次奇步从 b 到 2^j·a，再经 j 次减半首次到达 a。[PortCover.count](../../Snapshot/PortCover.lean) 另给出未被奇单位分支覆盖的例外计数。
* 有正返回时，[periodicPorts](../../External/BranchDensity.lean) 取 u=a 和 u=T(a) 两侧。每侧可用 b=4u+1（u 模 3 余 1）或 b=16u+5（其他情形）。到达 b 后再经 3 或 5 步首次稳定在 T(u)。两侧分别有正比例的壳层，尚未据此推出同一壳层的同时下界。
* [PortControl.control](../../Snapshot/PortControl.lean) 的 7 有若干相同的局部性质，却收敛到 1。[GuardControl.seven](../../Proofs/GuardControl.lean) 排除一切到达 7 的 Guard 7 来源。Guard a a 且 a>1 本身已蕴含不收敛，故不能从假设 Guard 就宣称已构造反例。

[BranchFrameBridge.mass](../../External/BranchFrameBridge.lean) 提供带额外时钟条件的版本，需要另证壳层基数与损失界。普通壳层临界指数仍按纸笔结果处理。

### 无返回分支的高位迟合流

[PortCross.sources](../../Snapshot/PortCross.lean) 表明，若根 a 不正时返回，且两个末次奇步分支的减半次数为 j<k，则沿双方轨道首次接入对方时的值均为 2^j·a。两侧时钟可以不同。[HighPorts.high](../../Proofs/HighPorts.lean) 用模 9 周期表选择任意高的固定合流点。

[BranchDensity.highMass](../../External/BranchDensity.lean) 假设 Minimum a、Free a 且 a 模 3 余 1 或模 9 余 5。给定任意高度 H，可以固定 j、C、L，使 2^j·a>H。对所有 d,e≥L，左右名单长度分别小于 d、e 时，超过 2^(d+e)/C 个有序对同时满足以下条件。

* 两个源最终都访问 a，且都满足 Guard a。
* 截至 3d、3e 各自避开对应名单的全部轨道。
* 双向首次接入分别晚于 3d、3e，且接入值恰为同一个 2^j·a。

[PortMinimum.escapes](../../Snapshot/PortMinimum.lean) 使 [highAncestorMass](../../External/BranchDensity.lean) 还能要求该点的最小单位前驱超过 H。C 和 L 允许随 H 变化。对每个固定 H 有正比例下界，仍与高位质量随 H 趋零相容。这里没有给出与 H 无关的统一下界，也没有断言这些有序对中的每个起点都是 MinimalUnit。

### 固定合流值的质量限制

[FirstBudget.total](../../Proofs/FirstBudget.lean) 只使用从左侧源看向右侧整条轨道的首次接入值。一个有序对最多贡献一个该方向的值。因此同壳上若每个互异值的占比都严格大于 1/C（C 为正整数），这样的值少于 C 个。

[FirstBudget.threshold](../../Proofs/FirstThreshold.lean) 将这一限制用于所有充分大的同壳尺度。即使给每个值单独选择起始尺度，对固定 C 也只有有界多个值能持续超过 1/C。[FirstBudget.weights](../../Proofs/FirstWeights.lean) 允许每个值使用不同分母 Cᵢ。任取整数 D，有限多个互异值的 ⌊D/Cᵢ⌋ 之和至多为 D。

[BranchDensity.densityWindow](../../External/BranchDensity.lean) 将此上界与无返回根的高位迟合流下界合并。在 highAncestorMass 的假设下，给定 H 和正整数 K，可选最小单位前驱大于 H 的固定接入值，以及 C>K。该值的左侧首次接入占比最终大于 1/C，却在任意远处的某些同壳尺度上至多为 1/K。不同值的小质量尺度未必相同。这排除了无界多个单点各自持续享有统一正比例的思路。仍可研究整段高值的合计质量。

### 周期双链、分支筛选和逆向计数

[TwinMinimum.cross](../../Snapshot/TwinMinimum.lean) 在最小单位反例正返回时，把两条链上最低单位祖先的双向首次相遇时刻与首次稳定时刻对应起来。[TwinSaving.pair](../../Snapshot/TwinSaving.lean) 有模 27 导出的例外分支。[TwinCapacity.budget](../../Snapshot/TwinCapacity.lean) 对严格小于对应链上点的不同祖先计数，每个来源至多计一次。同一最低祖先覆盖多层时不得重复累加。

[ResidueBranch](../../Snapshot/ResidueBranch.lean)、[BranchScale](../../Snapshot/BranchScale.lean) 与 [PortPlateau](../../Snapshot/PortPlateau.lean) 把指定余类的首落下界传到分支质量。到达平台末端所需的预算取决于平台祖先 u。移动门槛下的 Lower 和名单损失界仍是前提。

[SpineLowMass.joint](../../Snapshot/SpineLowMass.lean) 对给定轨道在壳层内的不同访问值累加逆向权重，限制总长度 L 和奇步数 q。在 252q≤d 时，总量除以 2^L 后至多为 92·2^d/2^q。该估计对 L 一致，但未覆盖无界奇步数。旧模块 SpineMass 保留原文件和命名空间。

[TwinWeights.weights](../../Proofs/TwinWeights.lean) 对任意正样本量 N，假设池内每个 x 的前驱获得至少 N/C(x) 个合格来源，则有限池内 ⌊D/C(x)⌋ 的和至多为 D。这里只证明条件计数，未得到与 x 成反比的统一前驱密度下界。[PortFrameBridge.plateau](../../External/PortFrameBridge.lean) 已接入分支桥接和依赖审计。

[SpineLowWords.bound](../../Snapshot/SpineLowWords.lean) 将实际的有限词权重与递归上界连接。[SpineLowTail.shell](../../Snapshot/SpineLowTail.lean) 在第 d 层取奇步上限 ⌊d/252⌋。jointTail 对满足 Paid 的 F 给出从第 r 个区块起任意有限段的上界 46368·R/2^r，每个区块含 252 层。将该估计用于具体反例来源仍须构造 Paid 证明。

### 固定门槛与移动门槛

[TwinDensity.fixedCut](../../External/TwinDensity.lean) 统一周期根和无正返回根。给定 a>1 和 B，GuardedHigh 要求 x 到达 a、满足 Guard a x，并且满足 [SpineFan.HighMinimum](../../Snapshot/SpineFan.lean)。最后一个条件要求 x 访问根轨道某点 z 的倍增值 2^j·z。记该目标的最小单位前驱为 u，要求 x 不被 3 整除且 u>B，或 2u>3B+1。来源不必经过 u。

令 Q(a,B,N) 为 [N,2N) 内满足上述条件的起点数。两种命题的区别在于何时选 B。

* **固定门槛**。每个 a>1 存在 B，使任意 C,L 都有 N≥L 满足 C·Q(a,B,N)<N。此命题等价于全体正整数收敛，尚未证成。若有反例，[HighBranch.existsTarget](../../Proofs/HighBranch.lean) 对选出的最小单位反例 a 和每个固定 B 给出整棵合格前驱树，因而 Q 在充分大壳层中有正比例下界。
* **移动门槛**。每个 a>1 和任意 C,L，都存在 B 和 N≥L 满足同一不等式。[FanDeadline.moving](../../Snapshot/FanDeadline.lean) 使用 B=2^(5040r)−1。若这个 B 的下界 N≤C·Q(a,B,N) 对所有 N≥L 成立，则 [FanOnset.onset](../../Proofs/FanOnset.lean) 给出 r≥100 时 L>2^(2^r) 或 C≥2^(3r)。这容许每个固定 B 有自己的密度常数和生效尺度。

[FanWindow](../../Proofs/FanWindow.lean) 和 [FanSquare](../../Proofs/FanSquare.lean) 将同一目标的双侧首次接入计数接到 [FanActual.minimum](../../Snapshot/FanActual.lean)。两侧都访问该目标，所以在 2u>3B+1 时可用两侧上界相乘。各自的时间、深度、门槛条件仍须满足。[ChainTrace.many](../../Snapshot/ChainTrace.lean) 对多条倍增链合并计费。

### 双链池的遗漏

[TwinDensity.missing](../../External/TwinDensity.lean) 在 Minimum a 且 a 正时间返回自身时成立。对两个指定入口的倍增链，只计严格小于目标的最低单位祖先。所有访问这些祖先的来源合起来，在每个充分大的壳层里仍比访问 a 的来源少至少 N/C 个。这里使用了无截断的 [TwinDeficit.full](../../Proofs/TwinDeficit.lean)。sequence 还给出无穷多个互不相交的遗漏盆地，各自有迟稳定正比例子群，常数可以不同。遗漏的是对祖先池的访问，这些来源仍到达 a。

[TwinDecay.decay](../../Proofs/TwinDecay.lean) 由 [MinCount.two](../../Snapshot/MinCount.lean) 取 d=5n+1+t 给出不同祖先的计数节省。[FutureMinima.sparse](../../Snapshot/FutureMinima.lean) 扩展到根轨道上所有倍增链。[FutureWeights.guardedTotal](../../Snapshot/FutureWeights.lean) 以 Charge 为前提，要求同一祖先按值只计一份，且 W(y)·y≤R。该值域权重不等同于真实来源质量。

[GuardedJoin.count](../../Proofs/GuardedJoin.lean) 将模 36 筛选用于所有能与根轨道相遇的单位源，不要求先给记录表。若 Guard a a、a≤B 且 3B+1<4a，则不超过 B 的此类源仅可能模 36 余 7、19、23、31，数量至多 4(⌊(B−a)/36⌋+1)。[GuardedWeight.tail](../../Snapshot/GuardedWeight.lean) 的平方权重界仍要求 Table 和 Billed。

[TwinDensity.cycleBypass](../../External/TwinDensity.lean) 进一步证明，若最小单位反例在周期上，每个固定 B 都存在正比例的 GuardedHigh 来源，它们没有访问双链池，并且在整条根轨道的倍增链上，凡是它们实际访问的严格较小最低祖先均不超过 a。该结论阻止直接把祖先的稀疏性当作访问相关目标的来源稀疏性。

## 2026-12-28　从前驱集转向候选根

[GuardFront.same](../../Snapshot/GuardFront.lean) 证明，只要 x 能抵达 a，Guard a x 与 Guard a a 等价。[GuardCriterion.raw](../../External/GuardCriterion.lean) 表明，若 3 不整除 a，每个固定门槛 B 下，满足 HighMinimum 的前驱都在充分大的壳层占正比例。这也适用于 1。加入 Guard 后，Small 对这类根等价于集合为空，也等价于某个有限深度出现更小单位源的合流。改变固定 B 不影响判定。此处未讨论随壳层变化的 B。

[GuardTwo.band](../../Proofs/GuardTwo.lean) 把大于 1 且通过两步检查的单位根限制到模 36 余 7、19、23、31。[GuardSparse.shell 与 criterion](../../Proofs/GuardSparse.lean) 再要求通过深度 ⌊log₂ a⌋ 的检查。在 [2^d, 2^(d+1)) 中，当 126r ≤ d 时，候选数量至多 48·2^d / 2^r。全体正整数收敛等价于每个候选在某个更深的有限检查中失败。这个计数针对候选根，一个根仍可拥有正比例的前驱，故不能据此直接套用反例正下密度。

[RiseClock.reject](../../Snapshot/RiseClock.lean) 用短词的合流与奇步数条件排除整族具有长初始上升段的根。[GuardImpostor.delayed](../../Snapshot/GuardImpostor.lean) 给出互补限制。每个正整数 r 都有 1 < a < 2^(10r)，通过深度 2r 的检查，却在第 6r 步低于自身。因此不存在适用于所有单位根的常数检查深度。该定理本身未断言这些 a 通过 ⌊log₂ a⌋ 深度的检查，也未证明它们全部收敛。

[RiseExact.sharp](../../Snapshot/RiseExact.lean) 进一步确定一族根的临界检查。若 a > 1，a+1 = 2^(h+2)q，q 为奇数且 3^(h+4) 整除 a−1，则深度 h+3 必通过，深度 h+4 通过当且仅当 3^(h+1)q 模 4 余 1。

## 有限检查的首次失败与轨道重复

[GuardEdgeTime.sharp](../../Snapshot/GuardEdgeTime.lean) 对每个 r 构造模 36 余 19 的根。记 n = 2r+2，根位于 [12·6^n,24·6^n)，通过 n+1 步检查，在 n+2 步失败，且 n+2 ≤ ⌊log₂ a⌋。这族根会被 Candidates 筛掉。

[RiseReturn.clock](../../Snapshot/RiseReturn.lean) 的首次合流只针对指定较小源和固定两步时差。[ReturnRise.toll](../../Snapshot/ReturnRise.lean) 则把限制移到受 Guard 保护的根 a 的任意轨道点 b。若 b 起至少连续两步奇步后紧接两次减半，则 4(a+1) ≤ 3(b+1)。residue3 另给至少三步奇步后落到 2^h·a 时 h 的同余限制。

[GuardPacking.disjoint](../../Proofs/GuardPacking.lean) 排除两个不同单位根在共同通过的检查窗口内异步合流。若同壳层每个入选候选根可在窗口内各取 k+1 个互异值，且这些值均落入同一宽度 W 的整数区间，则入选数乘 k+1 不超过 W。

[GuardRepeat](../../Proofs/GuardRepeat.lean) 处理同一根的重复。大于 1 的根若通过深度 d 的检查且在前 d 步内重复，所有未来值都可在重复前找到，因此它不能到达 1。若根为单位，basinRoot 在相应前驱集中取到通过全部检查的最小单位根。这个根未必就是周期最小点。这里没有证明实际存在这样的重复。

[GuardOverflow.witness](../../Proofs/GuardOverflow.lean) 把上述两种情况合并。若 [2^d,2^(d+1)) 中有 M 个候选，其前 k+1 项均落在同一宽度 W 的区间，k ≤ d 且 M(k+1)>W，则壳层中存在不收敛候选。证明未假设轨道无重复，也未给出满足此不等式的实例。

[GuardCycle.equivalence](../../Proofs/GuardCycle.lean) 补齐逆向。存在非平凡周期，当且仅当存在候选根 a 和某个有限 d，使 Check a d 成立，且有 i < j ≤ d 满足 run a i = run a j。正向必须允许 d 大于 ⌊log₂ a⌋，也允许 a 有入环前的尾轨。此判据仍未排除非平凡周期。

[GuardRise.allMore 与 allFar](../../Proofs/GuardRise.lean) 对候选根给出额外筛选。若 a+1 = 2^(h+2)q 且 3^(h+4) 整除 a−1，则 3^(h+1)q 模 256 不为 185，模 512 不为 121、237，模 1024 不为 473、761、877。若 a+1 = 2^(h+4)q 且 3^(h+6) 整除 a−1，则同一表达式模 16384 不为 7293、10417。均不要求 h 足够大。

[GuardTreeTest.sample](../../Snapshot/GuardTreeTest.lean) 用内核计算验证 2147483647 通过深度 38 的检查。[GuardExample.survivor](../../Proofs/GuardExample.lean) 因而给出 Candidates 的具体成员。后续 first39 给出了第 39 步失败的独立证书，见下表。

[RiseGain.far](../../Snapshot/RiseGain.lean) 在指定两个余类、共同轨道与 Guard 条件下给出 32(a+1) ≤ 3(b+1)。[ReturnRise.excluded](../../Snapshot/ReturnRise.lean) 在精确首次抵达和 Guard 等条件下排除五升三降末段。[BasinRise.ratio](../../Snapshot/BasinRise.lean) 使用整个周期前驱集的最小单位根，保留它与周期点的数值差异。

## 逆向树扫描与首次失守

[GuardTreeComplete.scanIff](../../Proofs/GuardTreeComplete.lean) 补全了 [GuardTreeTest](../../Snapshot/GuardTreeTest.lean) 的逆向。对不被 3 整除的 a，扫描返回真等价于 Check a n。返回假等价于存在 0 < y < a 且 3 不整除 y，两个不超过 n 的时钟使 y 与 a 合流。因此全收敛等价于每个候选都有某个大于 ⌊log₂ a⌋ 的深度返回假。尚未证明这种搜索对每个候选都会结束。

[GuardFourCases.each](../../Proofs/GuardFourCases.lean) 将 [GuardTwelve.four](../../Snapshot/GuardTwelve.lean) 接到 Candidates。四个余类都含通过对数深度检查、随后失守的成员。下表给出已证明的首次失败深度，即此前一层通过、此层失败。由 Check 的单调性可排除全部更浅层。

| 根 | 模 36 | 首次失败深度 | 证书 |
|---:|---:|---:|---|
| 35839 | 19 | 21 | GuardFourCases.first21，第 21 步到达 27247 |
| 835583 | 23 | 26 | GuardTwelve.four |
| 59899903 | 7 | 29 | GuardTwelve.four |
| 503840767 | 31 | 31 | GuardTwelve.four |
| 2147483647 | 19 | 39 | GuardTreeTest.first39，与 1811939327 的第 34 步相遇 |

这些证书排除相应根作为最小单位反例的可能。仅有一个更小合流源并不直接证明该源收敛。

[GuardLift](../../Proofs/GuardLift.lean) 利用合流两侧的奇步数与时钟差，把有限见证扩展到等差数列。特别地，2147483647 + 2^39·m 在深度 39 均失败。若还要保持单位根，可以取公差 3·2^39。另有 [GuardMersenne.reject](../../Proofs/GuardMersenne.lean) 证明 k = 31+64m 时，2^k−1 在深度 k+8 已失败，见证为 27·2^(k−5)−1。上述推广没有断言首次失败深度相同。

[BasinDoor.reach](../../Snapshot/BasinDoor.lean) 处理盆地最小单位根 b 严格低于周期最小点 z 的情况。首次入环的末段减半次数 s 为偶数。若 s 非零，入环点 W 必满足 3z+1 ≤ 2W，且 W 模 9 余 2 时 s ≥ 2，余 8 时 s ≥ 4。

[GuardSummit.summit](../../Snapshot/GuardSummit.lean) 对每个至少为 3 的奇数 n 取能到达 3^n−1 的最小单位源 a。该源小于 2^n，满足 Candidates，而且在根时钟不超过 n 时，可完全取消较小源的时钟上限。这里的 a 未必是 2^n−1。

[GuardSummitEscape.alternative](../../Proofs/GuardSummitEscape.lean) 证明候选集无界，或存在满足 Guard 且轨道趋于无穷的固定候选。这两种情形并未证明互斥。特别地，若全体正整数收敛，候选集必然无界。因此即使已有壳层稀疏上界，也不能把证明目标设为消灭所有充分大的对数深度候选。

[RiseLift](../../Snapshot/RiseLift.lean) 与 [RiseFamilies](../../Snapshot/RiseFamilies.lean) 同时控制首次失守前的通过和失守时的见证。对 (a,t) 取 (1084415,23)、(22851583,25)、(219201535,28)、(745471999,30)、(973635583,31)，每条数列 a + 6^t·m 的首次失败深度均为 t。这不表示整条数列都通过对数深度检查。

[BasinPeak.far](../../Snapshot/BasinPeak.lean) 在定理指定的起段、入环余类和峰值条件下，将末段减半次数限制为 0，且起段时钟至少为 9。条件包含峰值模 16384 余 302 或 2730，不能推广到一般入环点。

## 候选根无界与相邻峰值

[SummitConflict.unbounded](../../Snapshot/SummitConflict.lean) **无条件证明 Candidates 无界**。对每个 k，指数 29+64k 和 31+64k 对应的两个不同峰在八步后相遇。若两个峰的最小单位根不同，较大根失去 Guard。若最小单位根相同，它在不同时刻访问两峰，八步后的重复使其轨道有界。固定根如已失去 Guard，或轨道有界，能作为最小单位根的峰指数均有上界。因此所有这样的峰对不能只靠有限多个根覆盖。这里的 BadEnd 是失去 Guard 或轨道有界，不能读成已证明收敛。

[SummitPacking.distance](../../Proofs/SummitPacking.lean) 从 [SummitGap](../../Snapshot/SummitGap.lean) 得到任意两次峰值访问 i < j 的间隔约束 3n < 4(j−i)，其中 n 是第一次的峰指数。后一个峰更高时还满足 38n < 33(j−i)。[SummitFixed.fixed](../../Proofs/SummitFixed.lean) 只在有限范围内反复出现相对指数任意迟的最小根时，提取一个固定的逃逸根。该条件尚未证明。

[DoorClock.sharp](../../Snapshot/DoorClock.lean) 精确给出指定环外源的合流截止深度 min(max(n,m),n+t−m)，其中 n 是首次入环时间，m 是入口在周期 t 上的相位。它不保证其他源不会更早合流。[DoorWindow.lowDoor](../../Snapshot/DoorWindow.lean) 在低入口及指定模 9 条件下，用通过深度 D 的检查推出 2D < t。

[Rise265.smaller](../../Snapshot/Rise265.lean) 在相应初始奇段和峰值余类下得到 8(y+1)=3(b+1) 的更小单位源。[GuardGainTail.cascade](../../Snapshot/GuardGainTail.lean) 对 V 模 2^153 余 3^33 的情形，把三段匹配串联，证明 V−1 与 3^6·V−1 在 153 步后相等。

[SummitDichotomy.alternative](../../Proofs/SummitDichotomy.lean) 证明至少一种情形成立。其一，有任意大的候选根 a，属于某个峰指数 n 的 Family，且在 d > n > ⌊log₂ a⌋ 的某个有限深度失败。其二，非平凡周期的最小值无界。第一项是存在任意大实例，仍弱于每个候选都失守。

[SummitRange.deficit](../../Proofs/SummitRange.lean) 对 D 个指数 2D+1+2i（0 ≤ i < D），给出至少 D−BK 个峰的最小单位根 ≥ B 或首次命中时间 ≥ K(D+1)。该形式不再假设候选根有界。

[PeakWindow](../../Snapshot/PeakWindow.lean) 将指定短词合流的可见性同窗口深度、周期相位联系起来。[CascadeMin.least](../../Snapshot/CascadeMin.lean) 中的最小性限于最多 52 步抵达 Z(n) 的单位源。[SummitLift.both](../../Snapshot/SummitLift.lean) 为成对指数给出可同时满足的高次 3 整除条件，单独这一算术条件未断言某个候选根永久通过。

## 三峰同步与有限检查的深度限制

[Summit16.sync](../../Snapshot/Summit16.lean) 给出 n=1885+16384k 时，指数 n、n+2、n+4 的三个峰在 16 步后同步相等。[SummitTripleGeneral.impossible](../../Proofs/SummitTriple.lean) 证明更一般的限制。若三个不同指数均至少为同步时钟 d 的两倍，则同一轨道无法访问三个同步峰。否则，按访问时间排序，第一个峰与第二个峰的同步迫使轨道最迟在首次访问后 d 步进入周期。由访问间隔界，后两峰都在周期上，两个不同周期点无法同步相等。

[SummitTripleFailure.pick](../../Proofs/SummitTripleFailure.lean) 将上述限制应用到三个峰各自的最小单位根。三个根同时满足 Guard 将迫使三根相同，因此至少一个根失守。[SummitTripleLocal.unbounded](../../Snapshot/SummitTriple.lean) 无条件证明前述 Failures 分支成立。这并不排除另有周期或发散轨道。

[SummitFrequency.count 与 tail](../../Proofs/SummitFrequency.lean) 在 1885+2i、0 ≤ i < 8192D 中给出至少 D 个指数，其最小单位根通过指数深度检查，随后失守。指定任意 B 后，从充分靠后的组开始还可要求这些根大于 B。计数对象是指数，不能直接换成不同根的数量。

[SummitFlex.batch](../../Snapshot/SummitFlex.lean) 与 [SummitMargin.small](../../Snapshot/SummitMargin.lean) 允许同时调节有限多个峰的指数。[SummitBatch.batch](../../Proofs/SummitBatch.lean) 对任意 K、B、D 找到连续 D 个三峰组，每组都有一个指数 n，其最小单位根 a > B，且 ⌊log₂ a⌋+K < n。该根通过深度 n 的检查，仍会在更深处失败。取 D=1 即可排除任何固定加法余量作为完全判定 Guard 的深度。[SummitFirst.boundary](../../Proofs/SummitFirst.lean) 还证明首次扫描失败深度 d 必有一对时钟 i,t 满足 max(i,t)=d，且根时钟 t > n。未证明 t 必等于 d。

[SummitRunBound.failures](../../Proofs/SummitRunBound.lean) 结合 [SummitRuns](../../Snapshot/SummitRuns.lean) 与 [SummitRunCount](../../Snapshot/SummitRunCount.lean) 给出另一项有限计数界。对从奇指数 s 开始的 N 个连续奇指数，若 2 ≤ d 且 2d ≤ s，至少 N−2·tally(Miss s d,N) 个指标的最小单位根不满足 Guard。没有假定外部同步速率。

## 四峰与不同失守根的计数

[SummitThreeMargin.first](../../Snapshot/SummitThreeMargin.lean) 直接控制根轨道上首次遇到更小单位源的时刻，允许较小源走任意步。[CascadeShort.source](../../Snapshot/CascadeShort.lean) 另给出满足指定余类和单位条件时 64(y+1)=a+1 的具体来源。

[SummitDoubleFail.common](../../Snapshot/SummitDoubleFail.lean) 证明两个不同指数的峰在 d 步后同步、且指数均至少为 2d 时，若最小单位根相同，该根必满足 Guard。理由是较晚抵达的峰已经位于周期中，而该根是通往该峰的最小单位源。由此可知同一同步终点下失守的根不能重复。

[SummitDistinct.lower 与 injOn](../../Proofs/SummitDistinct.lean) 表明同一终点有 M 个指标时，其中至少 M−2 个指标失守，且这些指标的根两两不同。[Summit20](../../Snapshot/Summit20.lean) 的四峰同步证书在 20 步实现。[SummitFlexPeriod.batch](../../Proofs/SummitFlexPeriod.lean) 可让平移量被指定的二次幂整除。[SummitFourMargin.batch](../../Proofs/SummitFourMargin.lean) 因而对任意 K、B、D 给出连续 D 个四峰组，每组有两个不同且大于 B 的根，各通过超过其对数深度加 K 的检查后才失守。不同组之间可能有相同的根。

[SummitRootCount.distinct](../../Proofs/SummitRootCount.lean) 处理跨终点重复。记 R 为 N 个指标中实际出现的不同失守根数量，M 为 Miss 的指标计数。在 s 为奇数、d ≥ 2 且 s ≥ 2d 的条件下，N ≤ (2+R)M。每个失守根在同一同步终点至多出现一次，每个终点用其首次出现的指标计费。[SummitResidue.cost](../../Snapshot/SummitResidue.lean) 在 d=m+3、N ≤ 2^m 时用二进制坏余类数加一控制 M。这个界需要进一步估计坏余类数量，不能据此直接宣称失守根占正比例。

[SummitDistinct.distinct](../../Snapshot/SummitDistinct.lean) 加强了跨终点结论。若两个不同指数的峰分别在峰后 d、e 步已有更小单位源命中，且 4d ≤ 3n、4e ≤ 3r，那么两个最小根不同。否则同一根先访问其中一峰，由峰值间距，较小单位源也能赶在另一峰之前接入，这与最小性矛盾。由此 [SummitRootCount.additive](../../Proofs/SummitRootCount.lean) 在上述条件下得到 N ≤ 2M + R。这里取不满足 Keep 的指标做注入，未声称所有最终失守的指标均可直接去重。

[SummitLateCount](../../Proofs/SummitLateCount.lean) 给出时间方向的另一限制。若某根在根时钟 T 以内已同较小单位源相遇，则它作为指数至少 2D 的峰的最小根，出现次数最多为 ⌊T/(D+1)⌋+1。[SummitSlice.exactCount](../../Snapshot/SummitSlice.lean) 在大奇起点 s、完整长度 2^m 的窗口内，把失败同步边的数量精确化为模 2^(m+4) 中 16 倍数切片上的 Bad 计数。

[SummitRecurring.recurring](../../Proofs/SummitRecurring.lean) 把三峰组的起始位置推广到任意 L。在 [L,L+3^(depth K 3)) 内至少有一组含超过对数深度加 K 才失守的根，depth 由 [SummitBudget](../../Snapshot/SummitBudget.lean) 定义。

[SummitSixLoss.four](../../Snapshot/SummitSixLoss.lean) 将 [六峰同步](../../Snapshot/SummitSix.lean) 接到 [SummitMany](../../Snapshot/SummitMany.lean)。六个峰在 34 步后同步，除至多两个指数外，其他指数都对应各自不同的失守根。

[SummitSpeed.first](../../Snapshot/SummitSpeed.lean) 使用 [SummitRate](../../Snapshot/SummitRate.lean) 的四次迭代整数对数 logs。对任意 B、D，存在 a>B，其首次被较小单位源接入的根时钟超过 ⌊log₂ a⌋ + max(D, bonus(a))，其中 bonus(a) 为自然数运算 (5·logs(a)−50)/6。它随 a 无界但增长极慢。这给出了失守时间下界，未给出所有候选的失守时间上界。

[SummitInjectiveBatch](../../Proofs/SummitInjectiveBatch.lean) 补足三峰组之间的去重。对任意 K、B、D，可选连续 D 个三峰组，每组选一个大于 B 的根，全部两两不同，且各自在超过对数深度加 K 之后才失守。另有独立的范围保证：小于 2^(1889+16384D) 的候选中至少 D 个不同根最终失守。后一界未附加任意 K 的要求。

## 六峰组、切片计数与一般逆向来源

[SummitFourSelect.sequence](../../Snapshot/SummitFourSelect.lean) 为每个六峰组选择四个不同根，跨组仍互异。[SummitSixMargin.batch](../../Proofs/SummitSixMargin.lean) 加入深度要求。对任意 K、B、D，存在连续 D 个六峰组，选出的 4D 个根互异、均大于 B 且通过超过对数深度加 K 的检查后才失守。[SummitExactRate.first](../../Snapshot/SummitExactRate.lean) 另将首次接入时间的额外下界提高到 max(D,logs(a)−9)，其中 logs 是四次迭代整数对数。该结果只保证存在任意大的例子，未断言每个六峰组的四个根都满足这个随根变化的界。

[SummitMultiplicity.double](../../Snapshot/SummitMultiplicity.lean) 用连续两次成功同步的余类对计数。[SummitSliceRoots.blocks](../../Proofs/SummitSliceRoots.lean) 在多个完整窗口间统一去重。[SummitSliceSample.unconditional](../../Proofs/SummitSliceSample.lean) 给出无条件下界：任意自然数 k，区间 [0,2^(39+131076k)) 中至少有 127k 个不同根满足 Candidates 且不满足 Guard。证书列举了 m=16 的 127 个合格余类，未要求穷尽。这个下界随整数范围的对数增长，不能解释成整数集合的正密度。

[SummitUniversal](../../Proofs/SummitUniversal.lean) 直接适用于任意不被 3 整除的根 a。每个 k 都存在 j,q 满足 2^j·a+1=3^(k+1)·q。单位源 2^k·3q−1 在 k+j 步后抵达 a。若 k>0 且 Check a (k+j)，则 31k<53j。要用这一条件排除某个根，还需找到 j 足够小的解，仅有解的存在性不够。

[SummitDoubleLog.first](../../Snapshot/SummitDoubleLog.lean) 使用 [三段共享常数的词](../../Snapshot/SummitSharedWord.lean)，用一次三进制提升同时处理三个峰。对任意 B、D，存在 a>B，首次接入的根时钟严格大于 ⌊log₂ a⌋ + max(D,⌊log₂⌊log₂ a⌋⌋−121)。减法按自然数截断。这是对存在例子的下界。较早的四次迭代对数估计保留供比较。

[SummitWordCost.common](../../Proofs/SummitWordCost.lean) 将共享常数用于直接筛选。若 a ≥ 2^23，d 为 22、24 或 26，且存在自然数 m 使 2^d·(a+1)=120455405+3^67·m，则 a 通不过深度 76 的检查。

[SummitOrbitCost](../../Proofs/SummitOrbitCost.lean) 在 Check a N 下考察 t ≤ N、k+j ≤ N，且 3^(k+1) 整除 2^j·run a t+1。若前 t 步含 p 个奇步、h 个偶步且 p < k，则 31(k−p) < 53j；若 2^h ≤ a+2，还满足 31(k−p)+53h < 53(j+1)。

[SummitTree](../../Snapshot/SummitTree.lean) 给出切片未同步项的二叉递推。[SummitPairTree.growth](../../Snapshot/SummitPairTree.lean) 证明连续成功的余类对提升一位时，原有成功项各产生两个成功项，并精确计入新增项。[SummitSeed](../../Snapshot/SummitSeed.lean) 提供 m=16 的另一份 127 项证书。两份证书不能相加计数。

[GuardPeakFamily.lower](../../Snapshot/GuardPeakFamily.lean) 与 [GuardPeakClock.early](../../Snapshot/GuardPeakClock.lean) 约束满足 Guard 的根。若 2^j·a+1=3^(r+1)q，q>0，r≥2，且 3q−1 与 2^j·a 在同一时钟 d ≤ j 合流，则 3q−1 的前 d 步奇步数严格介于 2a 和 r 之间。尚未证明此类同步必然出现。

[SummitDelayProgression](../../Proofs/SummitDelayProgression.lean) 把三峰组的共同提升延伸到无限等差数列。[SummitDelayCount.count](../../Proofs/SummitDelayCount.lean) 对任意 K、D，在小于 2^(1889+16384·3^(68+2K)·D) 的整数中给出至少 D 个不同候选根 a。它们在根时钟不超过 ⌊log₂ a⌋+3K 时，即便不限制较小单位源时钟也无合流，随后仍会失守。

## 相邻整数与反例边界

[GuardAdjacent.criterion](../../Proofs/GuardAdjacent.lean) 与 [AdjacentChoice](../../Proofs/AdjacentChoice.lean) 将全收敛化为一对相邻数的两种时差。对每个候选根 a=4q−1，令 x=6q−2。只需证明存在 i 和 δ∈{0,1} 使 run x i = run (x+1) (i+δ)。因为 x/2=3q−1 是更小单位，而 x+1 是 a 的第一步。反向若全收敛，两数最终进入 1、2 的周期。对正整数两种时差互斥。[AdjacentLagRoot.needsLag](../../Snapshot/AdjacentLagRoot.lean) 的候选 239 给出必须保留时差 1 的实际例子。[AdjacentLag](../../Proofs/AdjacentLag.lean) 表明固定时差 1 在固定深度的命中起点受到余类唯一性约束。

[OrbitBoundary](../../Proofs/OrbitBoundary.lean) 假设存在正整数反例，从每个充分大的二进制壳层取距离至多 2 的单位对，左侧收敛而右侧不收敛。[OrbitAnchor](../../Proofs/OrbitAnchor.lean) 反复选取保持收敛性质的前驱，用倍增将各对放回可比尺度。[AnchorSpacing](../../Proofs/AnchorSpacing.lean) 与 [OrbitWindows](../../Proofs/OrbitWindows.lean) 证明放置区间互不重叠，每个区间内都有相邻的收敛与不收敛整数。

[OrbitCount.count 与 quadratic](../../Proofs/OrbitCount.lean) 由此证明，若存在反例，对所有充分大的 h，满足 2^h ≤ 4t 且 t < 2^(h+1) 的 t 中，至少 ⌊(h−2)/10⌋+1 个满足 t 收敛而 t+1 不收敛。对充分大的 D，前缀 t < 2^(13D) 内至少有 D² 个。这些相邻轨道在任意两个时钟下均不相遇。此下界不依赖反例是周期还是发散。

[OrbitCriterion.criterion](../../Proofs/OrbitCriterion.lean) 给出等价形式。对任意大的 h（只需无界多个），可选共同截止时间 d，允许上述窗口内至多 ⌊(h−2)/10⌋ 个相邻对同时错过时差 0 和 1 的合流，等价于全体收敛。d 可以依赖 h。现在缺少的是无条件的遗漏数上界。有限检查能排除一个给定深度的命中，不能单凭这一点判定永不相遇。

## 逆向来源的有限窗口

[GuardHalfCharge](../../Snapshot/GuardHalfCharge.lean) 与 [GuardHalfWindow](../../Proofs/GuardHalfWindow.lean) 给出单段逆向来源的有限检验。当轨道点 b=run a t ≥ a，若测试失败，则 Check a 在深度 max(t,⌊(8⌊log₂ a⌋−1)/5⌋) 已失败。该检验没有覆盖所有来源。[GuardTwoRuns](../../Snapshot/GuardTwoRuns.lean) 为四类各给出一个单段检验仍通过而两段已找到更小来源的样例。[GuardRunWindow](../../Snapshot/GuardRunWindow.lean) 将满足所列条件的两段见证长度限制在 6⌊log₂ a⌋+2 以内。

[GuardPeakBand](../../Snapshot/GuardPeakBand.lean) 在 Guard a b、1<a、2≤r≤a、j>0 和 3^r(y+1)=2^j·b+1 下证明，若 y 与 2^j·b 在时钟差至多 1 时相遇，后者时钟必超过 j。该条件仍允许迟合流。

[GuardRunWindow.tight](../../Snapshot/GuardRunWindow.lean) 在同样前提下进一步给出 25(h+s+k+j) ≤ 104⌊log₂ a⌋+92。[AdjacentLagExact.full](../../Snapshot/AdjacentLagExact.lean) 证明，对满足 6·3^(D+1−⌊log₂ a⌋) ≤ a 的候选根，指定相邻对在深度 D 以内以时差 0 或 1 相遇，等价于左端点模 2^D 的余类不满足 Bad。此处指数减法按自然数截断。

## 反例会迫使无穷多个二进制壳层出现平方根量级的边界

记 B(M) 为 M ≤ t < 2M 中 t 收敛而 t+1 不收敛的整数个数。[TurnDensity.dyadic](../../External/TurnDensity.lean) 证明，若有正整数反例，存在固定正整数 C，对每个 H 都能找到 h ≥ H 满足

```
2^h ≤ (C · B(2^h))².
```

这对反例成环和发散两种情形都适用。它加强了此前的对数级下界，但只保证无穷多个尺度。没有使用未形式化的对数比丢番图指数，也未在全部充分大的尺度上证明同样的下界。

1. [BoundaryDensity.both](../../External/BoundaryDensity.lean) 将 1 的前驱集正下密度与反例正下密度放到同一壳层，给出同一个比例常数。
2. [OrbitTurn](../../Snapshot/OrbitTurn.lean) 与 [OrbitProject](../../Snapshot/OrbitProject.lean) 控制旋转一步改变收敛状态的格子数并投影到单个壳层。[TurnBudget.total](../../Proofs/TurnBudget.lean) 在有限整数路径上计数，若没有足够多的一步变化，则存在整条路径都收敛的起点，不收敛目标只能靠近变化位置或窗口两端。
3. [LogApprox.dense](../../External/LogApprox.lean) 用 log₂3 的无理性与有理逼近给出无界的分母 q。[TurnPath](../../External/TurnPath.lean) 和 [TurnMesh](../../External/TurnMesh.lean) 将实数旋转变成满足有限计数要求的路径。各步由实数相位直接取整，避免反复取整的误差累积。
4. [TurnDyadic.scale](../../Proofs/TurnDyadic.lean) 将 q² 向下取至二次幂 N。取覆盖半径 5q，结合 [OrbitPower.compress](../../Snapshot/OrbitPower.lean)，在 M=4N 上得到上式。

[TurnDensity.criterion](../../External/TurnDensity.lean) 给出全收敛等价于 B(2^h) 为 o(√(2^h))。[TurnDeadline.asynchronous](../../External/TurnDeadline.lean) 将其改为有限检查。对任意 C，在每个充分大的 h 上允许选取 d，统计未在 i≤d、j≤d+1 下相遇的相邻对数 R，要求 (C·R)² < 2^h。没有给出足以达到该上界的 d 或无条件的边界上界。

[TurnDebit.residual](../../Proofs/TurnDebit.lean) 将边界数与相邻时差计数衔接，2B 与两类已相遇对的计数之和不超过给定深度的坏余类数。有限时钟结束时未相遇，不足以判定两侧收敛性不同。

### 从粗格到细格的单向变化

令 N = 2^d K。对 N ≤ n < 2N，[OrbitMix.Leak](../../Snapshot/OrbitMix.lean) 只统计 n 收敛而 ⌊n/2^d⌋ 不收敛的细点。在粗层有足够多不收敛点、细层有足够多收敛点时，旋转路径必须遇到这种细点或遇到收敛状态变化。[OrbitMix.bound](../../Snapshot/OrbitMix.lean) 给出二者的联合下界，要求路径网覆盖半径满足 2R < 2^d，路径长度 q ≤ 64K。

[OrbitLeak.carry](../../Snapshot/OrbitLeak.lean) 将上述细点数控制在 debt K d 以内。每次细化先把旧预算加倍，再加本层偶数 t 不收敛而 t+1 收敛的数量 born。除以细层长度后，旧预算系数变成 1。由 born_le，各层新费用至多为 (2B(N)+1)/N，其中 B(N) 统计 [N,2N) 上 t 收敛而 t+1 不收敛的点。

[InversePrefix.cell](../../Snapshot/InversePrefix.lean) 在满足高度条件时去除固定长度的前缀，保留首次越界出口，同时扣除已经使用的奇步并限制后续起点的三进制余类。这个转移还需要对余类内的剩余轨道作计数估计。

[GuardRunPack.residual](../../Snapshot/GuardRunPack.lean) 控制命中指定终点名单的分段路径数。应用到边界点时，名单长度和允许段数可以随壳层增长。这里的段数与总迭代步数不同。

### 归一化壳层判据

记 B(N) 为 [N,2N) 上 t 收敛且 t+1 不收敛的点数。[TurnSeries.criterion](../../External/TurnSeries.lean) 证明

> 每个正整数都收敛 ⇔ ∑_{h≥0} B(2^h)/2^h 有限。

正向每项都为零。反向假设有反例，利用两种状态都占正比例，先选足够大的粗层 K 和匹配的旋转分母 q，再固定它们并细化。若级数可和，[LeakSeries.uniform](../../External/LeakSeries.lean) 保证细化产生的归一化费用一致小，末层误差也能小到足以抵消固定的 q，违反 OrbitMix.bound。这里没有证明级数可和，也不能由发散推断单层占比有正下界。

[OrbitBirth.split](../../Snapshot/OrbitBirth.lean) 精确分解 B(2N) = B(N) + islands(N)。新增量来自 t、t+1 同色而 2t+1 异色的位置，颜色指收敛状态。[OrbitPrefix.bounds](../../Snapshot/OrbitPrefix.lean) 分别用两种方向的变化和上述新增量控制缩放后的有限前缀和。

[GuardRunDeep.deep](../../External/GuardRunDeep.lean) 允许每层独立给出长度至多 2^⌊h/4⌋ 的终点名单，只剔除能在规定段数内命中名单的点。由 [GuardRunSeries.loss](../../External/GuardRunSeries.lean)，每层最多损失 2^⌊h/2⌋ 个边界点，归一化损失可和。所以若有反例，剩余点占比之和也必须发散。该结论不排除更长路径最终命中名单。

[AdjacentBand.skew](../../Snapshot/AdjacentBand.lean) 将奇步数差转为输出高度比，并允许两臂再独立前进若干步。要通过上述判据证明猜想，还需要能对所有剩余边界求和的上界。

### 三连点与局部限制

[OrbitBirthSeries](../../External/OrbitBirthSeries.lean) 证明若存在反例，偶数起点的两个方向变化数和 islands 数分别归一化后均不可和。[OrbitBirthPeaks.peaks](../../External/OrbitBirthPeaks.lean) 进一步给出，对任意自然数 C 和下限 H，三类计数各自都存在 h ≥ H 使计数超过 C·2^h/h²。三个 h 可以不同。

[GuardRunIsland.deep](../../External/GuardRunIsland.lean) 在同一个三连点 2t、2t+1、2t+2 上同时要求避开名单，归一化计数仍不可和。这里 t 在第 h 层，名单长度至多 2^⌊h/4⌋，路径段数上限是 ⌊√((h+1)/128)⌋。注意 Avoid 的参数比实际路径起点小 1。

[AdjacentSmall.pool](../../Snapshot/AdjacentSmall.lean) 把有限层中奇步数差小的未相遇对计数转为共同模空间中的出现次数。它还没有给出跨所有层的可和上界。[AdjacentIsland.duplicate](../../Snapshot/AdjacentIsland.lean) 说明在 16k+8 起始的三连点上，两条外臂四步后重合且奇步数相同，两侧的差值不能当成独立限制。

### 三点的大奇步差与真实收敛路径

[IslandGap.split](../../Proofs/IslandGap.lean) 对壳层内任意孤立奇点子集成立。去掉在 m+1 步时至少一边奇步数差不超过 R 的点，损失至多为同深度完整余类表中 active 的数量。母下标壳层长度为 2^m，余类表长度为 2^(m+1)，因此归一化后要乘 2。

[IslandEscape.deep 与 peaks](../../External/IslandEscape.lean) 以 **Summable (activeRate R)** 为显式前提。若有反例且此前提成立，三点同时避开名单并且两侧奇步数差均大于 R(m) 的数量除以 2^m 后仍不可和，且在任意靠后的某层超过 C·2^m/m² 个。[IslandHeight.directions](../../Proofs/IslandHeight.lean) 给出两侧高度关系，方向在追加步数前由奇步数决定。对 r+i+j ≤ R(m)，追加 i、j 步后仍有至少 3^r 倍的高度比。这里未假定两侧独立。

[GuardRunEscape.actual 与 peaks](../../External/GuardRunEscape.lean) 不需要上述可和性前提。若 t 收敛则取 t，否则取 2t+1。对孤立奇点这个选择必收敛。对每个固定 k，反例会迫使任意靠后的某层有超过 C·2^h/h² 个同时避让的孤立奇点，使所选起点到 1 的任一分段路径都满足
`i / 2^k + 2(k+1)r > h - 2(⌊log₂ h⌋ + 1)`。
这里 i 是总步数，r 是段数，除法和减法按自然数计算。这个下界允许总步数很大，不能单独推出段数下界。

### 有限检查与编码参数

[IslandFinite.total](../../External/IslandFinite.lean) 是可执行的合计数。第一项在 2^m ≤ t < 2^(m+1) 内检查两条相邻边各自在任意 i,j ≤ d 下都未相遇，且两边在 m+1 步的奇步数差都大于 r。第二项统计完整余类表中奇步数差至多 r 的 active 项。两项分别从不同集合计费。

[IslandFinite.peaks](../../External/IslandFinite.lean) 若有反例，则任意 C、H 都存在同一个 m ≥ H，使所有 r、d 都满足 m²·total(r,m,d) > C·2^m。因此只需找到固定 C、H，在每个 m ≥ H 上选到一对 r、d 使不等式反向即可证明全收敛。该充分条件无需先证明小差可和。只检查有限多个 m 仍不够。

[GuardRunStack.transfer](../../External/GuardRunStack.lean) 把固定 k 的路径费用下界改为同一批点对每个 k 都满足下界，阈值相应改成 h − 4(⌊log₂ h⌋ + 1)。[IslandStack.safeStrong](../../External/IslandStack.lean) 直接应用到三点同时避让的集合。[IslandStack.wide](../../External/IslandStack.lean) 再要求两边大差时仍需 activeRate 可和。

### 外臂六步分离与线性段数的共同子集

[IslandCert.rows](../../Snapshot/IslandCert.lean) 对模 288 的 45 个余类分别给出有限推导。[IslandCount.bound](../../Snapshot/IslandCount.lean) 把第 h+9 层孤立奇点数控制在区间 [2^h,2^(h+17)) 内 Clean 点数的 32768·288 倍以内。Clean 要求是孤立奇点，且不属于模 8 余 4 或模 32 余 5 这两族。[IslandWindow.transfer](../../External/IslandWindow.lean) 和 [IslandClean.deep](../../External/IslandClean.lean) 再把有限宽度窗口转成单层占比不可和。

[IslandJoint.deep](../../External/IslandJoint.lean) 合并了以下条件。若有反例，任意给定每层长度至多 2^⌊h/4⌋ 的终点名单，满足所有条件的 t 在 [2^h,2^(h+1)) 中的占比之和仍然发散。

- t 满足 Clean。由 [IslandTripleSeries.lift](../../External/IslandTripleSeries.lean)，t ≥ 32 时，中心与任一外侧轨道在任意两个时钟下都不相遇，外侧两条轨道在各自任取 0 至 6 步时也都不相遇。第 7 步以后外侧两条轨道仍可能相遇。
- 三个起点同时满足 [IslandFilter.triple](../../External/IslandFilter.lean) 的低段数避让。选出的收敛起点满足所有 k 的编码费用下界。
- 记 B = h − 4(⌊log₂ h⌋ + 1)，按自然数截断。由 [GuardRunPrefix.transfer](../../External/GuardRunPrefix.lean)，从 2t、2t+1、2t+2 中任一点出发，凡经过至少 h+1 步到达任意终点的 r 段路径，都有 4r + ⌊(h+1)/2⌋ > B。该限制不要求预先指定终点或到达时刻。

[IslandJoint.wide](../../External/IslandJoint.lean) 进一步加上两边大差，前提仍是 activeRate 可和。[ActiveCost.capital](../../External/ActiveCost.lean) 在相对仿射状态树上构造非负函数 V，使两分支 V 的均值加当前费用不超过 V。下节给出已通过验证的阈值选取。

### 趋于无穷的统一阈值

[ActiveBranch](../../External/ActiveBranch.lean) 把相邻两臂的仿射状态接回实际分支。[ActiveSeries.event](../../External/ActiveSeries.lean) 将完整余类表上的 active 占比表示为状态树均值。weighted 对任意门槛序列 K 给出带 0.99^K 权重的可和性，固定 K 时权重可消去。shiftedFixed 使用 m+1 时钟和 2^(m+1) 分母，直接满足 [IslandFixed.small](../../External/IslandFixed.lean) 的接口。

[IslandDiagonal.select](../../External/IslandDiagonal.lean) 为每个固定 K 选择一个起点，使其后的行尾和至多为 2^(-K)，在每层从已达起点的行选取阈值。[IslandGrowing.uniform](../../External/IslandGrowing.lean) 的量词顺序如下。

1. 存在同一个 R(h) 趋向无穷，且 activeRate R 可和。选取与反例、名单和检查深度无关。
2. 若有反例，则对每组符合容量限制的名单，满足 IslandJoint 全部条件并且两侧在 h+1 步时奇步数差都严格超过 R(h) 的三连点，归一化计数仍不可和。
3. 若有反例，则对任意自然数 C、H，存在 h ≥ H，使所有有限深度 d 都满足 h²·IslandFinite.count(R(h),h,d) > C·2^h。这一次只需统计两边在深度 d 内各自未相遇且奇步差大的三连点，无须另加小差余类费用。有限筛选允许额外点，并不判定其真实收敛性。

这里没有给出 R 的显式增长率，不能替换成任意预设的发散函数。仍缺足以否定上述结论的统一上界。

### 后续估计的接口

- [IslandSlope.bound](../../Snapshot/IslandSlope.lean) 若每个源点 x 都能送到满足 Q 的 y，且某个正斜率参数 p 满足 |px−9y| ≤ pE，则每个 y 至多承担 L(2E+1) 个源点，L 为可选参数数。这个重数不直接依赖证书的余类模数。实际应用仍须提供覆盖全部源点的映射。
- [ActiveReserve.existsBudget](../../External/ActiveReserve.lean) 给相对状态树的非负费用函数增加上界，便于从任意中间状态重新计费。
- [GuardArmWalk.transfer](../../External/GuardArmWalk.lean) 在任意占比不可和的集合中进一步要求三臂联合偏差满足 aD − a²V/2 ≤ 2 log(h+1)，仍保留不可和性。s 固定，a 可以逐层选取。它没有保证对任意无限多组参数同时成立。

### 同一组三点的奇步差上下界

[IslandBand.combined](../../External/IslandBand.lean) 将 [GuardArmRange.joint](../../External/GuardArmRange.lean) 与增长阈值接在一起。假如有反例，满足 IslandJoint 的三连点还能同时满足以下两条限制，归一化计数仍不可和。记第 h+1 步两侧奇步数差的绝对值为 g₀、g₁。

- g₀ > R(h) 且 g₁ > R(h)，其中 R(h) 趋于无穷。
- g₀ + g₁ ≤ 2 + 4√(h log(h+1))。

两条限制目前相容。只知道 R(h) 趋于无穷，不足以让前一条违反后一条。上界适用于筛选后仍保留不可和性的子集，并非对所有三连点逐点成立。

[IslandNine.exampleShell](../../Snapshot/IslandNine.lean) 给出了算术上的限制。在第 s+8 层存在通过两个余类排除条件、两侧奇步差都超过 s、但外臂第九步合流的例子。它没有断言这些点的收敛状态不同，也没有证明这个例子族能通过上述奇步差总和限制。

### 显式增长率与九步合流对照

[ActiveTail.tail](../../External/ActiveTail.lean) 给出与截止时间无关的估计。对 H ≥ 1，从 H³ 开始的任意有限时间段内，奇步数差至多 K 的 active 占比之和至多为 C(K+1)³/H。[ActivePower.shiftedPower](../../External/ActivePower.lean) 由此得到显式门槛。取自然数 a、b 满足 9b < a，令
`R(h) = 2^⌊b·⌊log₂(h+1)⌋/a⌋`。
此时 activeRate R 可和。若 b > 0，这是随 h 增长的幂次门槛，如 a=10、b=1。结合 [GuardArmJoint.band](../../External/GuardArmJoint.lean)，两边奇步差之和至少为 2(R(h)+1)，至多为 2 + 4√(h log(h+1))。指数 b/a 严格小于 1/9，所以上下界仍然相容。

[GuardArmJoint.reject](../../External/GuardArmJoint.lean) 排除了第 s+8 层两边差都大于 s 且通过 Safe 的情形，适用于 s ≥ 152。但这不排除所有九步合流点。[IslandNineMass.lower](../../External/IslandNineMass.lean) 无需假设存在反例，在第 h ≥ 8 层，母下标模 256 余 29 且中心奇步数多于左臂的点至少占 1/(256(h+1))。这个对照族不要求两侧收敛性不同，不能当作反例。

[IslandPower.deep](../../External/IslandPower.lean) 对每对满足 9b < a 的参数给出上述联合筛选的不可和性。[IslandPower.peaks](../../External/IslandPower.lean) 使用相同的显式阈值，在任意 C、H 下给出一个 h ≥ H，对所有 d 同时满足 h²·IslandFinite.count(R(h),h,d) > C·2^h。两条定理均以存在正整数反例为前提。

### 九步合流对照排除了哪些证明路线

[GuardArmNine.control](../../External/GuardArmNine.lean) 没有反例假设。对同样的幂次阈值和名单，存在归一化计数不可和的三连点集合，其母下标模 256 余 29，外臂在第九步时已合流且累计奇步数相同。它们满足两边大差、差值总和上界、三点避让、编码费用和线性段数限制。[GuardArmFilter.iffNonSum](../../External/GuardArmFilter.lean) 解释了为什么这些额外限制不足以单独迫使可和。

[GuardArmNine.both](../../External/GuardArmNine.lean) 还保证当 |i−j| + 2·max(0,min(i,j)−(h+1)) < R(h) 时，两边都不会在 i、j 时钟相遇。这个范围不含任意大的时钟。对照点没有被证明满足 Island，尤其没有证据说明中心与外侧收敛状态不同。对所有到达 1 的路径限制费用也不保证存在这样的路径。

因此，若仅使用这些算术筛选而忽略真实收敛状态，所得候选集合的占比之和已知会发散。下一步需要利用中心与外侧的长期轨道关系，或找到能进一步区分两类点的条件。

### 四分之一次幂以下与八步合流族

[ActiveSharpTail](../../External/ActiveSharpTail.lean) 将起算时刻提前到 H²，并把尾和界改成 C(K+1)²/H。[ActiveJoin](../../External/ActiveJoin.lean) 将显式阈值范围从 9b < a 扩大到 **4b < a**，真实异色点、有限检查下界和算术对照三者均适用。没有包含端点 b/a = 1/4。[ExitWindow](../../External/ExitWindow.lean) 允许逐时刻改变低截断所用的壳层偏移，控制相邻出口记录不同且奇步差小的起点倒数和。[ActiveClock](../../External/ActiveClock.lean) 进一步以实际追加奇步数和沿途倒数和限制合流，不覆盖任意迟相遇。

[IslandEight.first](../../Snapshot/IslandEight.lean) 证明 t=256k+29 时两条外臂首次等时合流为第八步，三点变为 (162k+20,162k+19,162k+20)。[EightControl](../../External/EightControl.lean) 从保留奇步差方向的同一族点出发，同时得到精确八步公式、两侧大差以及中央若到达 1 所需的时钟下界。合流时刻和下界不证明任何点的收敛状态。

[EightResidue.equal](../../Proofs/EightResidue.lean) 给出第 h+8 层中母下标模 256 余 29 的 Clean 点数量，恰等于第 h 层中使 162k+19 与 162k+20 异色的 k 的数量。归一化比例相差 256 倍。[EightCriterion](../../External/EightCriterion.lean) 先把这部分从联合筛选中分出。

[IslandTenLift](../../Snapshot/IslandTenLift.lean) 将真正异色的固定余类对送到其他余类的 Clean 点。目标外臂各自取 0 到 10 步都不相遇，且由目标能唯一恢复源参数。[TenRemove.deep](../../External/TenRemove.lean) 因而证明，若存在反例，删去模 256 余 29 后，剩余 Clean 点的归一化计数仍不可和。[ResidualCriterion](../../External/ResidualCriterion.lean) 再对余下的点应用大差、名单、段数和联合偏差限制。全收敛等价于这一剩余计数的占比可和。这里没有断言所有剩余点的外臂都已分离十步。

[IslandRouteSeries](../../External/IslandRouteSeries.lean) 支持其他传播规则。逐层变化的反推重数要保留在级数中，统一有界时可以去掉权重。定理仍需对所选目标族提供覆盖证明。

### 删除所有前十步外臂合流点

[IslandTenRows](../../Snapshot/IslandTenRows.lean) 给出 22 条模 512 和 15 条模 1536 的局部推导。[IslandTenCount.transport](../../Snapshot/IslandTenCount.lean) 控制反推重数至多为 129。[IslandTenDeep](../../External/IslandTenDeep.lean) 把该传播界和固定宽度窗口求和结合，说明若有反例，要求 Clean 且两外臂在任意 0 ≤ i,j ≤ 10 都不相遇，余下点占比之和仍然发散。这里可以把异色关系转移到其他母下标，未断言原来的合流点不可能异色。

[TenJoint.criterion](../../External/TenJoint.lean) 将十步分离、幂次大差、三臂联合偏差、指定名单避让、编码费用与线性段数限制施加在同一批点上。对任意 4b < a 及满足容量条件的名单，全体正整数收敛等价于这批点的归一化计数可和。该计数仍涉及真实收敛状态。第八步等时合流的对照族由十步条件直接排除，但并未排除其他较晚合流的对照族。

### 只用有限轨道的晚时钟判据

[DriftTest](../../External/DriftTest.lean) 检查相邻两臂经过 d 步后奇步数差的绝对值是否至少为 9d/152。异色时最终始终满足，两数都收敛时最终始终不满足。两数都不收敛时未作判定。证明使用 [GuardArmDrift](../../External/GuardArmDrift.lean) 给未收敛臂的下界，不需要假设其趋向无穷。

[DriftCriterion.criterion](../../External/DriftCriterion.lean) 记第 h 壳层通过上述检查的起点数为 count(h,d)。全收敛等价于存在自然数 C、H，使每个 h ≥ H 在任意给定的时间下限 D 后都能找到 d ≥ D 满足 h²·count(h,d) ≤ C·2^h。只检查某个预选的早时刻不能满足这组量词。

[GuardArmLayers](../../External/GuardArmLayers.lean) 给出另一种共同观察时钟。先固定有限个壳层，当 T 充分大时，测试结果精确还原这些壳层的有向边界。[GuardArmCommon](../../External/GuardArmCommon.lean) 证明若有反例，对任意趋于无穷的壳层数 H(T)，测试占比总和趋于无穷。全收敛只直接保证每个固定壳层最终清零，不可据此交换极限。

### 连续观察与整数计数

[GuardArmStrip](../../External/GuardArmStrip.lean) 要求同一个起点 x 在 T 到 T+L 的每个时刻通过 Test，而非每个时刻重新选取起点。若有反例，对每个常数 C，所有充分大的 T 以及任意 L 都有总质量超过 C。若全收敛，固定 T 后总质量随 L 增长最终为零。

[GuardArmMeter.finite](../../External/GuardArmMeter.lean) 将总质量比较化为整数运算。全收敛等价于存在一个自然数 C，使任何下限 H 之后都能找到 T ≥ H 和 L 让 pass C T L 返回真。每次测试有限，但 H 没有上限。[GuardArmExample.ordinary](../../External/GuardArmExample.lean) 给出具体例子，40 和 41 都收敛，起点 40 在时刻 6、7、8 都通过 Test，到时刻 9 才被排除。

### 不同时钟、同时钟与大差出现频率

[IslandCopyCount](../../Snapshot/IslandCopyCount.lean) 给出三点精确复制的计数界。两条外侧时钟都不超过 H，中央时钟可任意长，非平凡复制的目标数至多 2(H+1)²·2^H。[ClockSpread](../../Proofs/ClockSpread.lean) 用同一数量级控制另一类例外，即某两个不同的时钟 i,j ≤ H 使相邻轨道值之差小于 2^(H−max(i,j))。编码时把输出距离和起点余类放在同一份 H 位预算内。[SpreadSeries](../../External/SpreadSeries.lean) 取 H 为 h 减去 4(⌊log₂ h⌋+1)，可同时去掉母下标和两条相邻边的这类例外。

[GapsOften](../../Proofs/GapsOften.lean) 与 [GapSeries](../../External/GapSeries.lean) 将单时刻的小差估计转为下半段时钟的出现次数界。固定 t 时只需给 t ≤ h ≤ 2t 的层分摊费用，各层权重 1/(h+1) 的总和至多 2。[ClockProfile.both](../../External/ClockProfile.lean) 证明存在同一个趋于无穷的 C(h)，对于满足 4b < a 的门槛以及给定名单，下面两类点的占比之和分别发散。

- 无条件的八步合流对照点。
- 若存在反例，保留十步外臂分离的真实异色点。

在各自保留的点上，C(h)>0 时，⌈h/2⌉ 至 h 之间至少 ⌊h/2⌋+1−⌊h/C(h)⌋ 个时钟，两边奇步数差都严格超过各自时钟的门槛。没有声称两族点相交。

[ClockSeparation](../../External/ClockSeparation.lean) 还允许给两族同时增加 [TripleWall](../../External/TripleWall.lean) 的前缀偏差限制。令 n=h+1≥128，K 为第 n 步幂次门槛。对每一条相邻边，两个时钟在 [n−K,n] 中独立选择时，轨道值之差严格大于 2^⌊n/3⌋。两个时钟不等时，[GuardClockWall.wall](../../External/GuardClockWall.lean) 还适用于从 0 到 n+⌊n/128⌋ 的整个时段。这个下界不限制更晚的相遇。

### 低祖先与共同观察时钟

[ExitRecord](../../External/ExitRecord.lean) 和 [ExitPrune](../../External/ExitPrune.lean) 证明移动门槛下重复命中能记在较早的祖先名下。[ExitFrequency.batch](../../External/ExitFrequency.lean) 控制倒数质量超过指定阈值的门槛个数，这尚不足以控制任意指定门槛。[ExitPivot.associate](../../External/ExitPivot.lean) 另给出经过固定上门槛首次落点的条件性归约。

[GuardClockMeter.criterion](../../External/GuardClockMeter.lean) 在连续观察窗口中仅保留前缀偏差合格的起点，并把求和范围缩短为 h < max(128,⌊3T/5⌋+1)。若有反例，剩余部分仍会在所有充分大的 T 上对任意窗口长度超过任意指定常数。还需控制这部分较低的壳层。

### 总目标与两次重启后的缺口

[FinalBound](../../External/FinalGoal.lean) 只是命题定义。[StripRoot.allTimes](../../External/StripRoot.lean) 证明每个 T、L 上总质量至多为 2+C(⌊√(T+1)⌋+1)。常数与 T、L 无关，整个上界仍会增长。

[IslandRestartClock](../../External/IslandRestartClock.lean) 与 [IslandRestartMass](../../External/IslandRestartMass.lean) 控制两次重启后的单臂奇步数偏差，失败集合的壳层占比可和。取 k=⌊h/8⌋，控制长度 14k+2⌊k/3⌋ 约为 1.833h。[GuardClockRestartFinal.late](../../External/GuardClockRestartFinal.lean) 对 h≥4096 且满足 Track 的测试点推出 12h<5T。vanishing 进一步证明 12h≥5T 的高壳总质量随 T 增大对任意 L 一致趋零，不再需要逐点假设。

[LowShellGoal](../../External/LowShellGoal.lean) 因此将主目标等价地改写为存在固定实常数，在任意晚的某些 T 上选择 L，使 12h<5T 的低壳总质量不超过该常数。剩余壳层数仍与 T 同阶。单纯把截断系数再次缩小到某个固定正数，无法直接把平方根上界改为统一常数上界。

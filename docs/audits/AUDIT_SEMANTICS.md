# 数学语义与边界审计

2026-12-28。首轮复查了 Proofs 目录中 17 个模块的计数对象、结论和适用范围，检索了该目录的减法表达式。对 Snapshot 重点回查 GateTest、TripleRigidity、WordCover、OptimalShell、HeightPool、FirstClock、TernaryBand、TernaryEnergy 等接口，未对全部快照逐行复证，也未独立验证笔记中的无限极限。未发现本次复查范围内需要改写 Lean 定理的错误。以下限制会改变数学解释。

## 三处尤其容易误用的结论

1. **整类覆盖仅传递收敛，不能传递同一高度的安全性。** 例取区间 [4,6)、H=5、d=3。两条路径分别为 4→2→1→2 和 5→8→4→2，都有一次奇输入。4 安全，5 已越界，5 仍由 4 覆盖。[ClassMass.covered](../../Proofs/ClassMass.lean) 和 [WordCover.closed](../../Snapshot/WordCover.lean) 支持此解释。若给 4 权重 0、5 权重 1，深度从 0 到 3 时未覆盖质量由 1 降到 0，混合项却为 0。任何用混合项反推覆盖收益的论证都要处理零权重。
2. **固定区间的稳定深度依赖区间。** [ResidualMass.stabilizes](../../Proofs/ResidualMass.lean) 的顺序是每个正 N 存在 D，此后尾部遗漏数等于 [N,2N) 的永久遗漏数。没有给出 D 的一致上界或可计算停止准则，永久遗漏本身也可非零。这里的 tail 与等时覆盖 rem 之差由 [ShellBridge.exactGap](../../Proofs/ShellBridge.lean) 描述。不能把 tail 的稳定性移给 rem。
3. **能量界需要实际输入。** [AtomBridge.Tables](../../Proofs/AtomBridge.lean) 允许 C=0、各层恒为零；若要消去公因子，须证明 C>0。cutEnergy 和 [EnergyIteration.iterate](../../Proofs/EnergyIteration.lean) 需要有限层共同缩放、相应递推及层条件。第 i 个 layer 对应 F(i+1)，并非 F(i)。[PoolBridge.poolBound](../../Proofs/PoolBridge.lean) 给出 C·pool ≤ 2^k·F，直接把 F 用作 HeightPool.total 中未缩放的上界会漏掉归一化因子。三进制表的平方和与按匹配类分组的能量求和对象不同。

## 截断、时钟与有限和

| 接口 | 核查结果 |
|---|---|
| [Bridge](../../Proofs/Bridge.lean)、[HeightIteration](../../Proofs/HeightIteration.lean) | 步进等价命题允许 x=0，此时两种到达 1 的断言均假。高度迭代中的自然数减法表示超出 floor+7err 的正部，低于该线时不提供向零收缩。 |
| [Competition](../../Proofs/Competition.lean)、[WordClock](../../Proofs/WordClock.lean) | Y 为排他上界。n=0 时 exactCount 在 t=0 恒为 1，即便 Y=0，这是空词约定。源枚举与人数等式使用 n=k+1。零时长允许偶终点。prev 和 undo 的逆向解释须有对应模 3 合法性；末段可未除尽。lastExponent 使用 i<L，保证 i+1≤L。shortBudget 用 p+e=h+2，E=1 单走 firstBudget。 |
| [SignedBudget](../../Proofs/SignedBudget.lean) | 绝对时钟 p+e+d 用 Int；负时钟返回零。累计项数取 max(0,p+e+L+1)。t<e 时不能扣除整段，t≥e 才取 t−e。positiveCost 包含 d=0。numerator 只允许自然数 L，覆盖负成本并以 2^L 为公分母，未建立无限和。 |
| [ClockTransfer](../../Proofs/ClockTransfer.lean)、[FreshMass](../../Proofs/FreshMass.lean) | cutMass 使用 n>v 和 B>2^v·a，故 n−odds b v≥1。两个 atom 分母分别为 2^(D+v) 与 2^D。freshTransfer 另需 v<t。v=t 时主线 19 与起点 56 首次在第 4 步同到 11，替换为 176 后第 2 步就已同到 44。 |
| [WordClasses](../../Proofs/WordClasses.lean)、[ClassMerge](../../Proofs/ClassMerge.lean) | 成员是 Fin B 对应的偏移值，实际点为 b+i，右端 b+B 排除。空区间总质量为零。gain 计有序对，初始对角项是权重平方和。mergeGain 按旧深度的标签拆分；remaining 按新深度获证类内的旧未覆盖质量计新增量。uncoveredThreshold 在 T=0 时仍成立，但不能除以 T。 |
| [AntichainMass](../../Proofs/AntichainMass.lean)、[WindowBridge](../../Proofs/WindowBridge.lean) | 反链需主线无重复，visitMass 还要求同深度目标互异。不同编号指向同一目标时必须先去重。未覆盖预算需要正区间长度。coveredWords 限于奇数候选池。 |
| [ShellBridge](../../Proofs/ShellBridge.lean)、[PoolBridge](../../Proofs/PoolBridge.lean) | 由共同终点推出等奇步数要求对应二倍壳层及指定深度。optimalDrop 依赖 N>0；最长余时刻须属于所考察集合。freshCount 以 2^(d+2)≤Y 覆盖完整壳层，band 的奇步数为 s+1。 |

## 独立数值抽查

在工作区用 Python 整数直接枚举快捷轨道，未调用 Lean 定义。以下均通过，仅为有限交叉检查。

- signedDifference 共 21,240 组。Y=100，z 取 1 至 59 的奇数，e=1 至 7 并筛选恰一次奇输入，p=0 至 4，n=0 至 3，L=−10 至 7。逐个枚举总时钟和奇源，扣除能完整容纳末段且回溯 e 步为 z 的项，同两项预算比较。
- cutMass 共 4,200 组。Y 取 0、1、7、42、100，n=1 至 5，0≤v<n，D=0 至 7，a=1 至 7。按 2^(D−t) 的整数权重计数，比较切分前后的分子，切点枚举至 2^v·a（含端点）。

## 后续接口复查

在首轮基础上补查 Proofs 的三个新模块及下列快照。未发现结论超出 Lean 前提的实现错误。以下说明区分已验证的推论和仍需另外提供的输入。

### 密度归约与步进

- [DensityBridge](../../Proofs/DensityBridge.lean) 的 badPrefix N 统计 [1,N)，N=0 或 1 时为空。prefixShell 和 shellLower 要求 N>0。若 N≤c·badPrefix N，则 c=0 不可能，2c≤2^m 的条件也排除了 m=0。shells 在 a≥N 时使用截断得到空和。
- convergenceFromShells 明列两个前提。density 要求存在反例时，所有充分大的前缀都有统一的正比例下界，仅有正上密度不足。sparse 要求任给 A、L 都能找到 N>L 及某个深度 d，使 A·tail<N。深度可依赖 N，并无 d≤log₂N 的要求。结合 residualSplit 及 stabilizes，sparse 与把同一不等式中的 tail 换为该壳层永久遗漏并去掉 d 在数学上互推。前者给出后者用永久遗漏≤tail，反向逐个 N 选稳定深度。该等价性已由 sparseIff 证明，只说明前提强度，尚未独立证明稀疏性。固定壳层最终稳定本身不能满足 sparse。
- [ClockSafety](../../Proofs/ClockSafety.lean) 的 reversedClock 交换参数次序，不反演轨道。phaseClock 比较相同快捷步时长和奇输入数，不自动识别最低点。coveredConverges 无需高度下界。coveredSafe 需要已有 Covered 及 H≥2，安全性等价于本起点从 0 到 d（含两端）的前缀均未超高。若 H=1，起点 1 在 0 步已安全，1 步后到 2，即使由自身覆盖也不满足 Low。

### 能量与缩放

- [PositiveEnergy](../../Proofs/PositiveEnergy.lean) 的 PositiveTables 增加 C>0，并显式要求到第 k+1 层的递推和正深度层结构。initialScale 推出 F(1,1)>0、C=3F(1,1) 和首层能量 5F(1,1)²，故 normalizedPool 约去正平方合法，系数 9 与 40 分别来自 3² 与 8×5。该定理仍以给定表为输入，后续 [TableConstruction](../../Proofs/TableConstruction.lean) 为每个有限 k 构造了合格的表并推出 absolutePool。这里的正性指公分母，不要求每个表项严格为正。
- [PooledCertificate](../../Snapshot/PooledCertificate.lean) 的 certificate 保留比例因子 C，compare 要求 s>0、Band s z 且 2·2^D≤Y。K 计三进制带 [3^(k+1),3^(k+2)) 中在高度 2^(lo+1) 下未认证的终点。M 为多深度加权整数分子，除以 2^D 后每个深度 j 的系数为 2^(−j)，只含 1≤j≤D、lo≤j 以及该层高度下未认证的项。D=0 或 lo>D 时 M 为零。K 同时包含永久反例和暂时未获证的终点，M 也不能直接解释为互异起点数。
- [PackingEnergy](../../Snapshot/PackingEnergy.lean) 的 gap 依赖完整键相等以及 x<y，loss 的非负性由 ordered 支撑。triangular 的 R 要对该类所有实际成员成立。all 与 restricted 取任意起点 b，但窗口长度固定为 2^d。restricted 针对满足 P 的键要求奇步数同为 s，计数使用 size；不能直接推广到混合 s 或任意权重。空选择时两侧均为零。

### 首次合流与有限入口

- [JointEntry](../../Snapshot/JointEntry.lean) 的 EndKey 比较 y 侧 d+t 步与主线 t 步。oneFirst 要求 y 奇且 d>0 才排除零时刻，右端为存在时刻 1 至 n，唯一性需另外用 freshUnique。
- [PortalCount](../../Snapshot/PortalCount.lean) 的 cnt 计 x<Y 且 3 不整除 x 的所有起点，含偶数。prev 在奇前驱分支要求目标模 3 为 2，保证 (2a−1)/3 未截断。entry 需要主线无重复、同 s 和 t 的见证在时刻 n 到达 a。若 n≥t，任何被计起点都将由 clock 迫使 i=n，与 i<t 冲突，此时计数为零。该界限制可达起点数量，未给出命中下界。
- 独立用 Python 整数解码 [PortalWeights](../../Snapshot/PortalWeights.lean) 的 27 位权重，枚举全部 729 个输入余类，复核 cert 三项和 strict 两个整数幂不等式。单位余类最小权重 27,981,990，最大值 100,000,000，3 的倍数权重全零。枚举 729 类覆盖了奇前驱除以 3 后对模 243 取值的依赖。
- 另查工作区 PortalUnion.lean 的源码。lock 锁定同一入口的时刻 i 与首次时刻 t，以及加上前缀奇步数后的修正量，未要求原始奇步差相同。whole 传递 Via，不能自动传递 unit。unionBound 对 a<R 作并集上界，不要求不同入口互斥；它仍依赖无重复主线。该项源码检查不替代工程导入检查。

### 有限表与首次时刻复核

[TableConstruction](../../Proofs/TableConstruction.lean) 允许每个最大深度使用不同的正分母。absolutePool 无表格假设，absoluteCut 保留源截断条件。二者不声称已构造单个适用于无限层的整数公分母。[JointEntryMass](../../Proofs/JointEntryMass.lean) 在 exactEntries 中要求主线已出现正数个奇输入，避免误用空词计数。累计滤子由同一个 w 固定，不能依首次时刻重新选取。

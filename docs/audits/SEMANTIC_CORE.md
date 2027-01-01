# 核心定理的条件、语义和边界

2026-12-29，Lean 4.19.0。审计对象是 [核心导入入口](../../CollatzResearch.lean) 下的 Snapshot 和 Proofs。External、工作区中的纸笔猜想、上游预印本均不在本次范围内。

**结论**　未发现可直接推出全部正整数收敛的无条件定理。全称收敛接口仍需独立的定量估计或等价判据右侧的证明。下列同名异义、逻辑互斥与退化边界在所检查的证明中均有明确含义，本轮没有改写任何 Lean 源码。

## 范围和方法

| 目录 | Lean 文件 | 公开具名定理 | 有外层命题参数 | 无外层命题参数 | 私有定理 | 其中有命题参数 |
|---|---:|---:|---:|---:|---:|---:|
| Snapshot | 302 | 1674 | 1329 | 345 | 83 | 83 |
| Proofs | 136 | 586 | 405 | 181 | 17 | 11 |
| 合计 | 438 | 2260 | 1734 | 526 | 100 | 94 |

- 逐声明读取已编译环境，按 [Audit.lean](../../Audit.lean) 中的方式用 Lean 的 `forallTelescope` 打开外层参数并检查其类型是否为命题。另按源文件与声明名匹配私有定理。目录中的 14 个匿名 `example` 及编译器生成引理不在这 2360 条内。下方索引按文件逐一枚举，外层命题参数以数字标记。证明中间步骤和全部纸笔动机没有逐行重证。
- 参数数目包含变量的范围、非零性及最终结论中 `0<x → …` 的前件。没有外层命题参数也可能仅得到一条等价式、一个析取或一个嵌套条件。公开定理中有 139 个外层参数展开后以 `Iff` 为首，67 个类型中直接出现 `GateTest.Converges`。这个语法筛选不会展开别名或发现全部逻辑等价命题。
- 对 1828 个有外层命题参数的定理，逐一在临时目标 `False` 上只给这些参数调用 Lean 的 `Omega.omega`，不引入定理本身。未自动推出矛盾。另设 `x<y` 与 `y≤x` 的阳性对照，能推出矛盾。这个筛查只检测能被该策略识别的矛盾，**不能证明前提可满足**。本身结论为 `False` 的 19 个公开定理恰好说明这个限制。
- 另写 16 个临时 Lean 示例测试边界与接口，全部通过。独立检查 `CollatzResearch.convergenceFromShells`、`CoverProgress.convergence`、`GuardCycle.equivalence` 的公理集合均为 `propext`、`Classical.choice`、`Quot.sound`，`GuardExample.survivor` 只用其中第一、第三项。临时测试没有写入工程。

## 直接收敛结论与量词

外层参数展开后结论的首常量为 `GateTest.Converges` 的公开定理共有六个。

| 定理 | 额外输入和限制 |
|---|---|
| [GateTest.forUnit](../../Snapshot/GateTest.lean) | 需要 `Test`、正数及三进单位条件。`GateTest.equivalent` 给出 Test 与猜想的等价。 |
| [CollatzResearch.fromStep](../../Proofs/Bridge.lean) | 假设一步后的点收敛。 |
| [CollatzResearch.coveredConverges](../../Proofs/ClockSafety.lean) | 需要同词类中存在满足高度安全的见证。 |
| [OrbitMix.all](../../Snapshot/OrbitMix.lean) | 需要给定网格、源点范围和 `Clear`，输出限于网格内 `i<q` 的点。 |
| [CollatzResearch.convergenceFromShells](../../Proofs/DensityBridge.lean) | 需要反例存在时前缀计数满足最终正下界，还需对任意 A、L 存在 N>L 及 d 使 `A * MultiCover.tail N d N N < N`。 |
| [CoverProgress.convergence](../../Proofs/CoverProgress.lean) | 同样需要正下界，再要求对任意 A、L 存在 d>L 使 `A² * support (2^d) d (2^d) * (d+2) < 2 * 3^d`。 |

最后两项中必须允许 A 任意大。只验证 A=0、只验证某个终止尺度，或者对每个尺度选一个较小 A，都不足以调用。核心模块把正下界列为显式输入，独立工程接入该输入不自动提供另一个稀疏性前提。[ResidualMass.stabilizes](../../Proofs/ResidualMass.lean) 中稳定深度依赖固定区间。[CollatzResearch.sparseIff](../../Proofs/DensityBridge.lean) 保留了永久遗漏数的估计任务。

### 等价判据的方向

- [TriplePath.collatz_iff](../../Snapshot/TripleRigidity.lean) 以通常步的命中 1 与全部指定相邻对的相交建立等价。[Bridge](../../Proofs/Bridge.lean) 转到快捷步时钟，两种命中不要求步数相同。
- [GuardDescent](../../Proofs/GuardDescent.lean) 允许两条轨迹在不同时刻相交。[GuardTwo](../../Proofs/GuardTwo.lean)、[GuardSparse](../../Proofs/GuardSparse.lean)、[GuardTreeComplete](../../Proofs/GuardTreeComplete.lean) 都要为每个候选找到失败深度。后两者要求深度超过该候选的 `log2`。
- [GuardAdjacent](../../Proofs/GuardAdjacent.lean) 与 [AdjacentChoice](../../Proofs/AdjacentChoice.lean) 限定时差为零或一。互斥只能给出至多一个，仍须证明至少一个。`AdjacentChoice.obstruction` 等价刻画有反例时两者都失败的候选。
- [OrbitCriterion](../../Proofs/OrbitCriterion.lean) 的量词是任意 L 后找到 h≥L 和一个公共 d。允许漏项至多 `(h-2)/10`，自然数截断。它没有对所有晚期 h 提供统一 d。
- [GuardCycle.equivalence](../../Proofs/GuardCycle.lean) 的左侧是存在非平凡周期。定理中的 `i<j≤d` 是通过检查的区间内存在重复，未要求 i 为零。排除这类重复仍留下无重复轨道。`window` 明确假设无非平凡周期。
- [GuardSummitEscape.alternative](../../Proofs/GuardSummitEscape.lean) 保留析取。`unbounded` 以全称收敛为前提推出候选无界。候选稀疏与无界相容。[GuardRise.sufficient](../../Proofs/GuardRise.lean) 仅推出 `h+s+d≤a.log2`。

## 空真与退化输入

下列 19 个定理的外层结论是 `False`。每组联合前提已由相应定理证明不可同时满足。它们可用于排除配置，不能把整组前提当成独立可实现的输入。索引中以 × 标出。

`AdjacentLagWindow.exclusive`、`BandPair.noReuse`、`CycleArms.notOne`、`DistantPair.obstruction`、`GuardImpostor.blocker`、`GuardImpostor.check`、`GuardTreeTest.sound`、`IslandCopyBarrier.pair`、`PhaseFork.disjoint`、`PhaseFork.fork`、`PhaseFork.jointFork`、`PortGap.skipped`、`ReturnRise.excluded`、`SiblingHub.exclude`、`SummitTripleGeneral.earliest`、`SummitTripleGeneral.impossible`、`SummitTripleLocal.impossible`、`SummitTripleLocal.ordered`、`TwoShifts.two`。

[ReachEnergy](../../Proofs/ReachEnergy.lean) 的 `impossible` 则是支撑数为零的边界 D≤k，和直接推出 False 的 19 项不同。`obstruction` 要求 D>0 且结论取 k<D。如果 pooled 为零，平方下界退化。`persistent` 另要求整个区间上逐层剩余量下界。`ReachEnergy.support` 在实际命中时刻 d 以高度 2^(d+1) 测试不安全，不能换成最低层统一高度，也不同于 [CoverProgress.support](../../Proofs/CoverProgress.lean) 的三进加权和。

## 接口与实际边界测试

| 主题 | 临时 Lean 测试的结论 |
|---|---|
| 正数与循环 | 归纳证明 `¬GateTest.Converges 0`。1 在第零步已到达，快捷步 `run 1 2=1`、`run 3 5=1`。 |
| 前驱唯一性 | `T 1=T 4` 且两个输入不同。目标 2 正好不满足 [CrossScale.unique_back](../../Snapshot/CrossScale.lean) 的模 3 限制。 |
| 参数顺序 | 对所有 x,n，`ScaleVariance.run n x` 和 `OverlapShift.run n x` 都等于 `CrossScale.run x n`。对所有 x,n，`EntryWindow.run x n` 与 `EntryWindow.oddCount x n` 分别等于同序的快捷轨道与 `Clock24.odds`。 |
| 命中方向 | 对所有 x,y，`FloorRoot.Hits y x ↔ SiblingFlow.Hits x y`，直接定义等价。 |
| 安全含义 | `MovingFrame.Safe 100 0 1` 成立而时间参数换成 1 时不成立。这里是前 t 步严格高于下界，t=0 空真。[HeightGain.Safe](../../Snapshot/HeightGain.lean) 则是到 1 为止不超过上界。 |
| 整类覆盖 | `WordCover.EqWord 3 5 4` 成立，4 满足 `HeightGain.Safe 5`，5 不满足。传递收敛不传递同高度安全。 |
| 空词与零表 | `Competition.exactCount 0 0 0 0=1`，奇步数改为 1 得 0。任意 k 的全零表满足 [Competition.Tables](../../Proofs/AtomBridge.lean) 的 C=0 情形。要约去 C 必须另证正性。 |
| 自然数除法 | 对所有 d，`EffectiveScale.count d 1=0`。此处除以零的 Lean 结果为零，[EffectiveScale.Fits](../../Snapshot/EffectiveScale.lean) 的 `2≤J` 避免该情形。 |
| 真实候选与空支撑 | 调用 [GuardExample.survivor](../../Proofs/GuardExample.lean) 得到候选 2147483647，故候选谓词非空。这不保证通过任意深度。对任意 lo,D 有 `ReachEnergy.support lo D D=0`。 |

其余旧有计数边界和缩放细节见 [前次语义审计](AUDIT_SEMANTICS.md)。

## 逐文件定理索引

每项采用 `完整名·外层命题参数数`。† 为私有定理，× 为结论首常量 False。0 表示没有该类外层参数。列表保留全部 2360 项，便于同时核查等价式与条件命题。文件链接指向本轮所读源码。

### Proofs

| 文件 | 定理与前提数 |
|---|---|
| [AdjacentChoice](../../Proofs/AdjacentChoice.lean) | `AdjacentChoice.choice·1`、`AdjacentChoice.allPairs·2`、`AdjacentChoice.criterion·0`、`AdjacentChoice.obstruction·0`、`AdjacentChoice.first·3`、`AdjacentChoice.delayed·0` |
| [AdjacentLag](../../Proofs/AdjacentLag.lean) | `AdjacentLag.byTime·0`、†`AdjacentLag.shift·2`、`AdjacentLag.unique·3`、`AdjacentLag.interval·1`、`AdjacentLag.evenInterval·1`、`AdjacentLag.count·0`、`AdjacentLag.firstCount·0` |
| [AncestorExit](../../Proofs/AncestorExit.lean) | `AncestorExit.nearby·4`、`AncestorExit.transfer·5`、`AncestorExit.exitGap·7`、`AncestorExit.listLower·3`、`AncestorExit.belowUnit·2` |
| [AnchorSpacing](../../Proofs/AnchorSpacing.lean) | `AnchorSpacing.bounds·1`、†`AnchorSpacing.ordered·2`、`AnchorSpacing.distinct·3`、`AnchorSpacing.separate·3` |
| [AntichainMass](../../Proofs/AntichainMass.lean) | `CollatzResearch.uniqueVisit·5`、`CollatzResearch.exclusiveBill·1`、`CollatzResearch.visitMass·4` |
| [AnyHigh](../../Proofs/AnyHigh.lean) | `AnyHigh.side·3`、`AnyHigh.existsTarget·1` |
| [ArmFamilies](../../Proofs/ArmFamilies.lean) | `ArmFamilies.late·5`、`ArmFamilies.cross·6` |
| [AtomBridge](../../Proofs/AtomBridge.lean) | `Competition.atomZero·0`、`Competition.atomStep·1`、`Competition.atomDom·3`、`Competition.tableEnergy·2`、`Competition.cutEnergy·3` |
| [Bridge](../../Proofs/Bridge.lean) | `CollatzResearch.shortcutInvariant·0`、`CollatzResearch.fromStep·1`、`CollatzResearch.ordinary_iff_shortcut·0`、`CollatzResearch.gates_iff_pairs·0` |
| [CentralSupport](../../Proofs/CentralSupport.lean) | `CentralSupport.splitCost·0`、`CentralSupport.pair·0`、`CentralSupport.variance·0`、`CentralSupport.trimmed·1`、`CentralSupport.uniform·1`、`CentralSupport.centerBound·0`、`CentralSupport.concentration·2`、`CentralSupport.necessary·2`、`CentralSupport.compareWindow·0` |
| [ClassMass](../../Proofs/ClassMass.lean) | `WordClasses.covered·0`、`WordClasses.coverageMass·0`、`WordClasses.uncoveredMass·0`、`WordClasses.squareSum·0`、`WordClasses.pairsSplit·1`、`WordClasses.gain·1`、`WordClasses.diagonal·0`、`WordClasses.initial·0`、`WordClasses.offDiagonal·0`、`WordClasses.failureComplement·0`、`WordClasses.twice·0`、`WordClasses.restrictedSquare·0`、`WordClasses.uncoveredSquare·0` |
| [ClassMerge](../../Proofs/ClassMerge.lean) | `WordClasses.splitWeight·1`、`WordClasses.remaining·1`、`WordClasses.remDrop·1`、`WordClasses.partMass·0`、`WordClasses.energySplit·0`、`WordClasses.noCross·0`、`WordClasses.mergeGain·1` |
| [ClockProgress](../../Proofs/ClockProgress.lean) | `ClockProgress.visitorKey·2`、`ClockProgress.permanent·2`、`ClockProgress.visitorSize·2`、`ClockProgress.simultaneous·3`、`ClockProgress.chargeMono·1`、`ClockProgress.portLive·3`、`ClockProgress.disjoint·5`、`ClockProgress.portBudget·4`、`ClockProgress.portPacking·4` |
| [ClockResidue](../../Proofs/ClockResidue.lean) | `ClockResidue.blockBound·1`、`ClockResidue.shiftBlock·0`、`ClockResidue.reduce·1`、`ClockResidue.localize·1`、`ClockResidue.visitorBlock·3`、`ClockResidue.unitBlock·0`、`ClockResidue.supportIff·0`、`ClockResidue.periodic·1`、`ClockResidue.finiteCount·0`、`ClockResidue.supportBound·0`、`ClockResidue.twoPerPrefix·0` |
| [ClockSafety](../../Proofs/ClockSafety.lean) | `CollatzResearch.phaseClock·0`、`CollatzResearch.reversedClock·0`、`CollatzResearch.coveredConverges·1`、`CollatzResearch.coveredSafe·2` |
| [ClockSpread](../../Proofs/ClockSpread.lean) | †`ClockSpread.digit·2`、†`ClockSpread.inject·2`、`ClockSpread.count·0` |
| [ClockTransfer](../../Proofs/ClockTransfer.lean) | `Competition.oddsBound·0`、`Competition.cutCount·2`、`Competition.cutMass·2` |
| [Competition](../../Proofs/Competition.lean) | `Competition.sumEq·1`、`Competition.empty·0`、`Competition.single·0`、`Competition.sourceBound·0`、`Competition.stable·2`、`Competition.firstOdd·1`、`Competition.zeroTime·0`、`Competition.budgetZero·0`、`Competition.lastStep·1`、`Competition.budgetStep·1`、`Competition.unitCut·1`、`Competition.row·2`、`Competition.doubleCount·2`、`Competition.full·1`、`Competition.difference·0`、`Competition.excludeLast·4`、`Competition.accumulate·1`、`Competition.short·5`、`Competition.shortBudget·6`、`Competition.lastExponent·1`、`Competition.firstBudget·4` |
| [CoverProgress](../../Proofs/CoverProgress.lean) | `CoverProgress.depth·1`、`CoverProgress.layerYoung·1`、`CoverProgress.mixedSquare·2`、`CoverProgress.shellSquare·0`、`CoverProgress.fromSupport·1`、`CoverProgress.convergence·3`、`CoverProgress.trimmedClass·2`、`CoverProgress.trimmed·0`、`CoverProgress.squares·0`、`CoverProgress.feeDom·0`、`CoverProgress.feeShift·0`、`CoverProgress.feePair·0`、`CoverProgress.feeBudget·0`、`CoverProgress.exceptionalTail·0`、`CoverProgress.uniform·0` |
| [CrossBound](../../Proofs/CrossBound.lean) | `WordClasses.dropExact·1`、`WordClasses.crossUpper·1`、`WordClasses.markedMass·1`、`WordClasses.crossLower·2` |
| [DeadlineTrace](../../Proofs/DeadlineTrace.lean) | `DeadlineTrace.combined·8`、`DeadlineTrace.retain·10` |
| [DelayedTrace](../../Proofs/DelayedTrace.lean) | `PostLandingTrace.projection·0`、`PostLandingTrace.zeroDelay·0`、`PostLandingTrace.total·4` |
| [DensityBridge](../../Proofs/DensityBridge.lean) | `CollatzResearch.doubledLive·0`、`CollatzResearch.doubleInterval·0`、`CollatzResearch.inside·2`、`CollatzResearch.shells·1`、`CollatzResearch.prefixShell·1`、`CollatzResearch.shellLower·3`、`CollatzResearch.convergenceFromShells·3`、`CollatzResearch.sparseIff·0` |
| [DepthBarrier](../../Proofs/DepthBarrier.lean) | `DepthBarrier.climb·1`、`DepthBarrier.forced·5`、`DepthBarrier.floorBound·3`、`DepthBarrier.supportLower·1` |
| [DyadicSampling](../../Proofs/DyadicSampling.lean) | `DyadicSampling.shift·1`、`DyadicSampling.double·2`、`DyadicSampling.sample·2`、`DyadicSampling.boundarySample·0`、`DyadicSampling.rejected·0`、`DyadicSampling.thin·1`、`DyadicSampling.sampleGap·2` |
| [EightResidue](../../Proofs/EightResidue.lean) | `EightResidue.equal·0` |
| [EnergyIteration](../../Proofs/EnergyIteration.lean) | `TernaryEnergy.fromUpdate·4`、`TernaryEnergy.oddPower·0`、`TernaryEnergy.iterate·2`、`TernaryEnergy.point·1`、`TernaryEnergy.atomBound·3` |
| [EnergyProgress](../../Proofs/EnergyProgress.lean) | `EnergyProgress.endpoint·2`、`EnergyProgress.grouped·1`、`EnergyProgress.poolGrouped·1`、`EnergyProgress.tiny·0`、`EnergyProgress.bands·0`、`EnergyProgress.profile·0`、`EnergyProgress.obstruction·1`、`EnergyProgress.oneHeight·1`、`EnergyProgress.pooledLower·1`、`EnergyProgress.persistent·2` |
| [EntryClock](../../Proofs/EntryClock.lean) | `CollatzResearch.entryRun·0`、`CollatzResearch.entryOddCount·0`、`CollatzResearch.entryOnClock·0` |
| [EventualBudget](../../Proofs/EventualBudget.lean) | `EventualBudget.increasing·1`、`EventualBudget.simultaneous·1` |
| [FanOnset](../../Proofs/FanOnset.lean) | `FanOnset.room·1`、`FanOnset.onset·5` |
| [FanSquare](../../Proofs/FanSquare.lean) | `FanSquare.product·2`、`FanSquare.square·11`、`FanSquare.force·12` |
| [FanWindow](../../Proofs/FanWindow.lean) | `FanWindow.project·2`、`FanWindow.bound·11`、`FanWindow.window·12` |
| [FiniteCorridor](../../Proofs/FiniteCorridor.lean) | `FiniteCorridor.passes·2`、`FiniteCorridor.bound·1`、`FiniteCorridor.refines·2`、`FiniteCorridor.sharper·1` |
| [FirstBudget](../../Proofs/FirstBudget.lean) | `FirstBudget.unique·2`、`FirstBudget.single·1`、†`FirstBudget.bound·1`、`FirstBudget.total·1`、`FirstBudget.limit·3` |
| [FirstThreshold](../../Proofs/FirstThreshold.lean) | `FirstBudget.threshold·0`、`FirstBudget.smallOften·0` |
| [FirstWeights](../../Proofs/FirstWeights.lean) | `FirstBudget.common·1`、`FirstBudget.weights·2` |
| [FlowCover](../../Proofs/FlowCover.lean) | `FlowCover.digit·1`、`FlowCover.conserve·1`、`FlowCover.flow·1`、`FlowCover.cellMass·1`、`FlowCover.hot·2`、`FlowCover.zeroScreen·2` |
| [FreshMass](../../Proofs/FreshMass.lean) | `Competition.freshUnique·2`、`Competition.otherEdge·2`、`Competition.freshTransfer·3`、`Competition.firstMass·0` |
| [FutureFloor](../../Proofs/FutureFloor.lean) | `FutureFloor.absolute·3`、`FutureFloor.barrier·3`、`FutureFloor.allSuffixes·2`、`FutureFloor.entrance·4`、`FutureFloor.entranceTwo·5` |
| [GapsOften](../../Proofs/GapsOften.lean) | †`GapsOften.earlier·3`、`GapsOften.layer·1`、`GapsOften.bound·0` |
| [GuardAdjacent](../../Proofs/GuardAdjacent.lean) | `GuardAdjacent.neighbors·2`、`GuardAdjacent.collision·3`、`GuardAdjacent.disjoint·3`、`GuardAdjacent.align·2`、`GuardAdjacent.criterion·0` |
| [GuardControl](../../Proofs/GuardControl.lean) | `GuardControl.root·2`、`GuardControl.nonconverges·2`、`GuardControl.seven·1` |
| [GuardCycle](../../Proofs/GuardCycle.lean) | `GuardCycle.root·4`、`GuardCycle.equivalence·0`、`GuardCycle.noRepeat·5`、`GuardCycle.window·7` |
| [GuardDescent](../../Proofs/GuardDescent.lean) | `GuardDescent.guarded·2`、`GuardDescent.criterion·0` |
| [GuardExample](../../Proofs/GuardExample.lean) | `GuardExample.survivor·0` |
| [GuardFourCases](../../Proofs/GuardFourCases.lean) | `GuardFourCases.first21·0`、`GuardFourCases.each·1` |
| [GuardHalfWindow](../../Proofs/GuardHalfWindow.lean) | `GuardHalfWindow.exactTest·1`、`GuardHalfWindow.witness·1`、`GuardHalfWindow.reject·1`、`GuardHalfWindow.bound·2`、`GuardHalfWindow.failure·2`、`GuardHalfWindow.uniform·3` |
| [GuardLift](../../Proofs/GuardLift.lean) | `GuardLift.residue·0`、`GuardLift.lift·2`、`GuardLift.progression·3`、`GuardLift.reject·5`、`GuardLift.reduced·4`、`GuardLift.full·4`、`GuardLift.four·0`、`GuardLift.first39·0`、`GuardLift.first39Unit·0` |
| [GuardMersenne](../../Proofs/GuardMersenne.lean) | `GuardMersenne.row·0`、`GuardMersenne.residue·0`、`GuardMersenne.witness·2`、`GuardMersenne.reject·0` |
| [GuardOverflow](../../Proofs/GuardOverflow.lean) | `GuardOverflow.witness·2` |
| [GuardPacking](../../Proofs/GuardPacking.lean) | `GuardPacking.disjoint·5`、†`GuardPacking.flat·0`、`GuardPacking.pack·2`、`GuardPacking.candidates·0`、`GuardPacking.consecutive·1` |
| [GuardRepeat](../../Proofs/GuardRepeat.lean) | `GuardRepeat.reduce·2`、`GuardRepeat.nonconverges·5`、`GuardRepeat.lower·5`、`GuardRepeat.periodic·2`、`GuardRepeat.exotic·6`、`GuardRepeat.split·2`、`GuardRepeat.basinChecks·3`、`GuardRepeat.basinRoot·6`、`GuardRepeat.cycleMinimum·6` |
| [GuardRise](../../Proofs/GuardRise.lean) | `GuardRise.positive·1`、`GuardRise.depth·2`、`GuardRise.residue·4`、`GuardRise.exclude·5`、`GuardRise.sufficient·4`、`GuardRise.more·3`、`GuardRise.far·4`、†`GuardRise.full·7`、`GuardRise.allMore·3`、`GuardRise.allFar·3` |
| [GuardSparse](../../Proofs/GuardSparse.lean) | `GuardSparse.restrict·2`、†`GuardSparse.subinterval·0`、`GuardSparse.checked·1`、`GuardSparse.shell·1`、`GuardSparse.criterion·0` |
| [GuardSummitEscape](../../Proofs/GuardSummitEscape.lean) | `GuardSummitEscape.escape·1`、`GuardSummitEscape.alternative·0`、`GuardSummitEscape.unbounded·1` |
| [GuardTreeComplete](../../Proofs/GuardTreeComplete.lean) | `GuardTreeComplete.treeIff·1`、`GuardTreeComplete.scanIff·1`、`GuardTreeComplete.failure·1`、`GuardTreeComplete.criterion·0` |
| [GuardTwo](../../Proofs/GuardTwo.lean) | `GuardTwo.band·3`、`GuardTwo.criterion·0` |
| [GuardedJoin](../../Proofs/GuardedJoin.lean) | `GuardedJoin.canonical·1`、`GuardedJoin.band·3`、`GuardedJoin.count·3` |
| [HeightIteration](../../Proofs/HeightIteration.lean) | `CollatzResearch.heightIteration·2` |
| [HighBranch](../../Proofs/HighBranch.lean) | `HighBranch.existsTarget·1` |
| [HighPorts](../../Proofs/HighPorts.lean) | `HighPorts.high·1`、`HighPorts.cross·6` |
| [IslandGap](../../Proofs/IslandGap.lean) | `IslandGap.split·1` |
| [IslandHeight](../../Proofs/IslandHeight.lean) | `IslandHeight.edge·2`、`IslandHeight.directions·2`、`IslandHeight.height·3` |
| [IslandRoute](../../Proofs/IslandRoute.lean) | `IslandRoute.dyadic·3`、`IslandRoute.varying·4`、`IslandRoute.fixed·4` |
| [JointEntryMass](../../Proofs/JointEntryMass.lean) | `JointEntry.indicatorSum·2`、`JointEntry.weightedEntries·2`、`JointEntry.exactEntries·2` |
| [JointMismatch](../../Proofs/JointMismatch.lean) | `JointMismatch.strong·2`、`JointMismatch.reduce·2` |
| [JointPair](../../Proofs/JointPair.lean) | `JointPair.strongOfNotBad·3`、`JointPair.column·11`、`JointPair.retain·13` |
| [LateBasin](../../Proofs/LateBasin.lean) | `LateBasin.retain·4` |
| [NonunitBasin](../../Proofs/NonunitBasin.lean) | `NonunitBasin.power·2`、`NonunitBasin.unique·7`、`NonunitBasin.shell·1` |
| [OrbitAnchor](../../Proofs/OrbitAnchor.lean) | `OrbitAnchor.shift·0`、`OrbitAnchor.choose·1`、`OrbitAnchor.step·1`、`OrbitAnchor.anchor·1`、`OrbitAnchor.normalized·2` |
| [OrbitBoundary](../../Proofs/OrbitBoundary.lean) | `OrbitBoundary.disjoint·2`、`OrbitBoundary.adjacent·3`、`OrbitBoundary.unitPair·5`、`OrbitBoundary.shell·1` |
| [OrbitCount](../../Proofs/OrbitCount.lean) | †`OrbitCount.flat·0`、`OrbitCount.count·1`、`OrbitCount.separated·1`、`OrbitCount.quadratic·1`、`OrbitCount.quadraticSeparated·1` |
| [OrbitCriterion](../../Proofs/OrbitCriterion.lean) | `OrbitCriterion.criterion·0` |
| [OrbitWindows](../../Proofs/OrbitWindows.lean) | `OrbitWindows.unique·5`、`OrbitWindows.place·10` |
| [PairPrune](../../Proofs/PairPrune.lean) | `PairPrune.prune·1`、`PairPrune.retain·4` |
| [PairRetention](../../Proofs/PairRetention.lean) | `PairRetention.column·1`、`PairRetention.scaled·1`、`PairRetention.lower·1`、`PairRetention.witness·1`、`PairRetention.existsGood·2`、`PairRetention.existsScaled·2` |
| [PeriodicApprox](../../Proofs/PeriodicApprox.lean) | `PeriodicApprox.mono·1`、`PeriodicApprox.cap·0`、`PeriodicApprox.repeatCount·1`、`PeriodicApprox.boundaryOf·2`、`PeriodicApprox.boundary·0`、`PeriodicApprox.cutoff·1`、`PeriodicApprox.gap·1`、`PeriodicApprox.contained·0` |
| [PoolBridge](../../Proofs/PoolBridge.lean) | `HeightPool.subBill·2`、`HeightPool.freshCount·2`、`HeightPool.atomSucc·0`、`HeightPool.poolAtom·2`、`HeightPool.poolBound·2` |
| [PositiveEnergy](../../Proofs/PositiveEnergy.lean) | `Competition.initialScale·1`、`Competition.normalizedPool·1` |
| [PrimitiveSieve](../../Proofs/PrimitiveSieve.lean) | `PrimitiveSieve.forbidden·1`、`PrimitiveSieve.allowed·1`、`PrimitiveSieve.passes·1`、`PrimitiveSieve.joint·3` |
| [ReachEnergy](../../Proofs/ReachEnergy.lean) | `ReachEnergy.positiveMult·0`、`ReachEnergy.exactSupport·0`、`ReachEnergy.smaller·0`、`ReachEnergy.scaled·1`、`ReachEnergy.energy·0`、`ReachEnergy.lastHit·1`、`ReachEnergy.lastBound·0`、`ReachEnergy.impossible·1`、`ReachEnergy.obstruction·1`、`ReachEnergy.persistent·2`、`ReachEnergy.highBand·0` |
| [ReachSupport](../../Proofs/ReachSupport.lean) | `ReachSupport.paired·0`、`ReachSupport.moment·0`、`ReachSupport.high·1`、`ReachSupport.fiveEighths·0`、`ReachSupport.splitSupport·0`、`ReachSupport.highDecay·0`、`ReachSupport.highAny·1`、`ReachSupport.lowBound·1`、`ReachSupport.lowDecay·1`、`ReachSupport.sourceTilt·2`、`ReachSupport.ninths·1` |
| [RectMass](../../Proofs/RectMass.lean) | `RectMass.lower·1`、`RectMass.strict·3` |
| [ResidualMass](../../Proofs/ResidualMass.lean) | `WordClasses.residualSplit·1`、`WordClasses.eventual·1`、`WordClasses.stabilizes·1`、`WordClasses.smallLarge·0`、`WordClasses.uncoveredThreshold·0` |
| [ReverseExact](../../Proofs/ReverseExact.lean) | `ReverseSieve.exactDepth·0`、`ReverseSieve.noExpansion·1`、`ReverseSieve.suffix·4` |
| [ReverseSieve](../../Proofs/ReverseSieve.lean) | `ReverseSieve.lift·1`、`ReverseSieve.futureBound·3`、`ReverseSieve.exclude·2`、`ReverseSieve.checkRows·2` |
| [ReverseTable](../../Proofs/ReverseTable.lean) | `ReverseSieve.validTable·0`、`ReverseSieve.minimumAllowed·1` |
| [ScheduleShell](../../Proofs/ScheduleShell.lean) | `ScheduleShell.combined·11`、`ScheduleShell.retain·13` |
| [ScreenHorizon](../../Proofs/ScreenHorizon.lean) | `ScreenHorizon.cycle·0`、`ScreenHorizon.powerGap·2`、`ScreenHorizon.late·4`、`ScreenHorizon.tailCost·2`、`ScreenHorizon.survive·4`、`ScreenHorizon.rare·1`、`ScreenHorizon.survivors·1`、`ScreenHorizon.requiredDepth·2` |
| [SharedShell](../../Proofs/SharedShell.lean) | `SharedShell.cut·0`、`SharedShell.selectShell·1`、`SharedShell.remaining·4` |
| [ShellBridge](../../Proofs/ShellBridge.lean) | `WordClasses.shellEq·2`、`WordClasses.uniqueEndpoint·3`、`WordClasses.hitClass·1`、`WordClasses.endpointMass·0`、`WordClasses.suffix·1`、`WordClasses.longest·3`、`WordClasses.optimalDrop·1`、`WordClasses.exactGap·1` |
| [SignedBudget](../../Proofs/SignedBudget.lean) | `Competition.atClock·0`、`Competition.positiveCost·0`、`Competition.splitClock·4`、`Competition.shiftedBill·0`、`Competition.intSum·0`、`Competition.signedDifference·4`、`Competition.reweight·0` |
| [StablePort](../../Proofs/StablePort.lean) | `StablePort.splice·4`、`StablePort.rootTime·5`、`StablePort.firstRoot·7` |
| [StablePrefix](../../Proofs/StablePrefix.lean) | `StablePrefix.branch·3` |
| [StableSplit](../../Proofs/StableSplit.lean) | `StableSplit.classify·4`、`StableSplit.familyLate·5` |
| [SummitBatch](../../Proofs/SummitBatch.lean) | `SummitBatch.margins·0`、`SummitBatch.batch·0` |
| [SummitDelayCount](../../Proofs/SummitDelayCount.lean) | `SummitDelayCount.count·0` |
| [SummitDelayProgression](../../Proofs/SummitDelayProgression.lean) | `SummitDelayProgression.lifts·0`、`SummitDelayProgression.progression·0` |
| [SummitDichotomy](../../Proofs/SummitDichotomy.lean) | `SummitDichotomy.repeated·1`、`SummitDichotomy.cycle·4`、`SummitDichotomy.alternative·0`、`SummitDichotomy.failures·1` |
| [SummitDistinct](../../Proofs/SummitDistinct.lean) | `SummitDistinct.lower·2`、`SummitDistinct.unique·7`、`SummitDistinct.injOn·7` |
| [SummitFirst](../../Proofs/SummitFirst.lean) | `SummitFirst.boundary·2` |
| [SummitFixed](../../Proofs/SummitFixed.lean) | `SummitFixed.lower·2`、†`SummitFixed.choose·1`、`SummitFixed.fixed·1` |
| [SummitFlexPeriod](../../Proofs/SummitFlexPeriod.lean) | `SummitFlexPeriod.ternary·0`、`SummitFlexPeriod.period·0`、`SummitFlexPeriod.batch·1` |
| [SummitFourMargin](../../Proofs/SummitFourMargin.lean) | `SummitFourMargin.margins·0`、`SummitFourMargin.batch·0` |
| [SummitFrequency](../../Proofs/SummitFrequency.lean) | `SummitFrequency.group·0`、†`SummitFrequency.blocks·1`、`SummitFrequency.count·0`、`SummitFrequency.tail·0` |
| [SummitInjectiveBatch](../../Proofs/SummitInjectiveBatch.lean) | `SummitInjectiveBatch.offset·0`、`SummitInjectiveBatch.batch·0`、`SummitInjectiveBatch.count·0` |
| [SummitLateCount](../../Proofs/SummitLateCount.lean) | `SummitLateCount.before·5`、`SummitLateCount.time·3`、`SummitLateCount.countOn·2`、`SummitLateCount.count·2`、`SummitLateCount.occurrences·3` |
| [SummitOrbitCost](../../Proofs/SummitOrbitCost.lean) | `SummitOrbitCost.cost·4`、`SummitOrbitCost.height·0`、`SummitOrbitCost.product·4`、`SummitOrbitCost.powerBound·5`、`SummitOrbitCost.lower·5`、`SummitOrbitCost.evenLower·6` |
| [SummitPacking](../../Proofs/SummitPacking.lean) | `SummitPacking.distance·3`、`SummitPacking.window·8`、`SummitPacking.bucket·5`、`SummitPacking.count·0`、`SummitPacking.unique·5` |
| [SummitRange](../../Proofs/SummitRange.lean) | `SummitRange.partialCount·1`、`SummitRange.count·1`、`SummitRange.budget·2`、`SummitRange.deficit·0`、`SummitRange.late·1`、`SummitRange.superlinear·0` |
| [SummitRecurring](../../Proofs/SummitRecurring.lean) | `SummitRecurring.recurring·0` |
| [SummitRootCount](../../Proofs/SummitRootCount.lean) | `SummitRootCount.occurrences·5`、`SummitRootCount.distinct·4`、`SummitRootCount.residue·4`、`SummitRootCount.additive·4` |
| [SummitRunBound](../../Proofs/SummitRunBound.lean) | `SummitRunBound.total·4`、`SummitRunBound.failures·4` |
| [SummitSixMargin](../../Proofs/SummitSixMargin.lean) | `SummitSixMargin.margins·0`、`SummitSixMargin.batch·0` |
| [SummitSliceRoots](../../Proofs/SummitSliceRoots.lean) | `SummitSliceRoots.inject·2`、`SummitSliceRoots.single·3`、†`SummitSliceRoots.splitAtIndex·0`、`SummitSliceRoots.blocks·4` |
| [SummitSliceSample](../../Proofs/SummitSliceSample.lean) | `SummitSliceSample.sparse·2`、`SummitSliceSample.accepted·1`、`SummitSliceSample.checked·0`、`SummitSliceSample.distinct·0`、`SummitSliceSample.lower·0`、`SummitSliceSample.blocks·4`、`SummitSliceSample.unconditional·0` |
| [SummitTriple](../../Proofs/SummitTriple.lean) | `SummitTripleGeneral.earliest·13`×、`SummitTripleGeneral.impossible·11`× |
| [SummitTripleFailure](../../Proofs/SummitTripleFailure.lean) | `SummitTripleFailure.deeper·2`、`SummitTripleFailure.same·5`、`SummitTripleFailure.clash·11`、†`SummitTripleFailure.pickAt·14`、`SummitTripleFailure.pick·12`、`SummitTripleFailure.failures·1` |
| [SummitUniversal](../../Proofs/SummitUniversal.lean) | `SummitUniversal.lift·1`、`SummitUniversal.route·1`、`SummitUniversal.universal·1`、`SummitUniversal.cost·2`、`SummitUniversal.guarded·2`、`SummitUniversal.powerBound·2`、`SummitUniversal.lower·3`、`SummitUniversal.necessary·3`、`SummitUniversal.reject·3` |
| [SummitWordCost](../../Proofs/SummitWordCost.lean) | `SummitWordCost.cost·6`、`SummitWordCost.reject·5`、`SummitWordCost.uniform·7`、`SummitWordCost.common·3` |
| [TableConstruction](../../Proofs/TableConstruction.lean) | `Competition.cycleEquation·0`、`Competition.cycleLength·0`、`Competition.perMultiple·1`、`Competition.inputPeriodic·1`、`Competition.cyclePeriodic·1`、`Competition.nextLayer·1`、`Competition.scaleLayer·1`、`Competition.finiteTables·0`、`Competition.positiveExists·0`、`Competition.absolutePool·0`、`Competition.absoluteCut·1` |
| [TimedPair](../../Proofs/TimedPair.lean) | `TimedPair.transfer·3`、`TimedPair.retain·13` |
| [TimedSchedule](../../Proofs/TimedSchedule.lean) | `TimedSchedule.rejected·11`、`TimedSchedule.combined·11`、`TimedSchedule.retain·13` |
| [TraceWindow](../../Proofs/TraceWindow.lean) | `TraceWindow.capturedIff·0`、`TraceWindow.tallyEq·0`、`TraceWindow.batch·4`、`TraceWindow.savings·0` |
| [TurnBudget](../../Proofs/TurnBudget.lean) | †`TurnBudget.flat·0`、`TurnBudget.faultCover·2`、†`TurnBudget.marks·0`、`TurnBudget.changeCover·3`、`TurnBudget.total·3` |
| [TurnDebit](../../Proofs/TurnDebit.lean) | `TurnDebit.interval·0`、`TurnDebit.shell_eq·0`、`TurnDebit.dyadic·0`、`TurnDebit.residual·1` |
| [TurnDyadic](../../Proofs/TurnDyadic.lean) | `TurnDyadic.scale·3` |
| [TurnScale](../../Proofs/TurnScale.lean) | `TurnScale.project·3`、`TurnScale.square·3` |
| [TwinDecay](../../Proofs/TwinDecay.lean) | `TwinDecay.tilt·3`、`TwinDecay.decay·1`、`TwinDecay.bound·1` |
| [TwinDeficit](../../Proofs/TwinDeficit.lean) | `TwinDeficit.deficit·4`、`TwinDeficit.full·4` |
| [TwinWeights](../../Proofs/TwinWeights.lean) | `TwinWeights.weights·5` |
| [UnitLift](../../Proofs/UnitLift.lean) | †`UnitLift.choose·1`、`UnitLift.bounded·1`、`UnitLift.lift·1` |
| [WindowBridge](../../Proofs/WindowBridge.lean) | `CollatzResearch.wordOffset·0`、`CollatzResearch.coveredWords·1`、`CollatzResearch.syncAntichain·4`、`CollatzResearch.uncoveredBudget·4` |
| [WordClasses](../../Proofs/WordClasses.lean) | `WordClasses.same·0`、`WordClasses.equiv·0`、`WordClasses.distinct·0`、`WordClasses.present·0`、`WordClasses.member·0`、`WordClasses.membersDistinct·0`、`WordClasses.one·1`、`WordClasses.totalAdd·0`、`WordClasses.group·0`、`WordClasses.weighted·0`、`WordClasses.size_eq·0`、`WordClasses.partitionSize·0` |
| [WordClock](../../Proofs/WordClock.lean) | `Competition.WordClock.inverse·1`、`Competition.WordClock.rebuild·1`、`Competition.WordClock.scanned·3`、`Competition.WordClock.forward·1`、`Competition.WordClock.evenBlock·0`、`Competition.WordClock.pathClock·1`、`Competition.WordClock.scanSum·0`、`Competition.WordClock.encodeSum·0`、`Competition.WordClock.sourcePath·0`、`Competition.WordClock.leftInverse·0`、`Competition.WordClock.rightInverse·0`、`Competition.WordClock.bijection·0`、`Competition.WordClock.cellSpec·0`、`Competition.WordClock.members·0`、`Competition.WordClock.nodup·0`、`Competition.WordClock.cardinality·0`、`Competition.WordClock.complete·0` |

### Snapshot

| 文件 | 定理与前提数 |
|---|---|
| [AdjacentBand](../../Snapshot/AdjacentBand.lean) | `AdjacentBand.upper·1`、`AdjacentBand.lower·0`、`AdjacentBand.ratio·5`、`AdjacentBand.skew·5` |
| [AdjacentCycle](../../Snapshot/AdjacentCycle.lean) | `AdjacentCycle.subset·1`、`AdjacentCycle.edge·1` |
| [AdjacentIsland](../../Snapshot/AdjacentIsland.lean) | `AdjacentIsland.arms·0`、`AdjacentIsland.one·0`、`AdjacentIsland.duplicate·0` |
| [AdjacentLagBudget](../../Snapshot/AdjacentLagBudget.lean) | `AdjacentLagBudget.more·0`、`AdjacentLagBudget.decompose·1`、`AdjacentLagBudget.tele·0`、`AdjacentLagBudget.debit·2`、`AdjacentLagBudget.residual·1` |
| [AdjacentLagExact](../../Snapshot/AdjacentLagExact.lean) | `AdjacentLagExact.disparity·3`、`AdjacentLagExact.end0·4`、`AdjacentLagExact.delayed0·3`、`AdjacentLagExact.balancedMod·0`、`AdjacentLagExact.full·2`、`AdjacentLagExact.lift·4` |
| [AdjacentLagRoot](../../Snapshot/AdjacentLagRoot.lean) | `AdjacentLagRoot.endpoint·2`、`AdjacentLagRoot.smallEnd·3`、`AdjacentLagRoot.delayed·2`、`AdjacentLagRoot.short·2`、`AdjacentLagRoot.noLift·2`、`AdjacentLagRoot.test·2`、`AdjacentLagRoot.needsLag·0` |
| [AdjacentLagWindow](../../Snapshot/AdjacentLagWindow.lean) | `AdjacentLagWindow.eitherSide·2`、`AdjacentLagWindow.scarce·2`、`AdjacentLagWindow.dip·1`、`AdjacentLagWindow.floor·3`、`AdjacentLagWindow.earlyOdds·5`、`AdjacentLagWindow.window·4`、`AdjacentLagWindow.exclusive·3`× |
| [AdjacentPacking](../../Snapshot/AdjacentPacking.lean) | `AdjacentPacking.exactArms·0`、`AdjacentPacking.sparse·1` |
| [AdjacentRectangle](../../Snapshot/AdjacentRectangle.lean) | `AdjacentRectangle.box·3`、`AdjacentRectangle.rational·3`、`AdjacentRectangle.powers·3`、`AdjacentRectangle.rigid·8`、`AdjacentRectangle.forbidden·10` |
| [AdjacentSmall](../../Snapshot/AdjacentSmall.lean) | `AdjacentSmall.charge·2`、`AdjacentSmall.both·1`、`AdjacentSmall.ordinary·0`、`AdjacentSmall.triple·0`、`AdjacentSmall.repeatCount·1`、`AdjacentSmall.pool·2` |
| [AfterGate](../../Snapshot/AfterGate.lean) | `AfterGate.retreat·2`、`AfterGate.restart·6`、`AfterGate.pay·5`、`AfterGate.batch·9` |
| [AncestorPressure](../../Snapshot/AncestorPressure.lean) | `AncestorPressure.inverseBound·0`、`AncestorPressure.allWords·2`、`AncestorPressure.trailing·2`、`AncestorPressure.sameAncestor·5` |
| [ArmCut](../../Snapshot/ArmCut.lean) | `ArmCut.forward·1`、`ArmCut.unique·2`、`ArmCut.disjoint·2`、`ArmCut.toEntry·2`、`ArmCut.tail·2`、`ArmCut.separated·4`、`ArmCut.entryIff·0`、`ArmCut.rectangles·0`、`ArmCut.earlyArm·3` |
| [ArmPort](../../Snapshot/ArmPort.lean) | `ArmPort.owner·2`、`ArmPort.twoNames·5`、`ArmPort.last·5`、`ArmPort.earlyPort·5`、`ArmPort.portIff·3` |
| [BandPair](../../Snapshot/BandPair.lean) | `BandPair.arms·1`、`BandPair.bridge·3`、`BandPair.project·5`、`BandPair.noReuse·7`×、`BandPair.through·1`、`BandPair.connectedPrefix·1` |
| [BasinDoor](../../Snapshot/BasinDoor.lean) | `BasinDoor.first·3`、`BasinDoor.fork·5`、`BasinDoor.phases·2`、`BasinDoor.reach·6` |
| [BasinPeak](../../Snapshot/BasinPeak.lean) | `BasinPeak.slower·1`、`BasinPeak.delays·2`、`BasinPeak.atDoor·5`、`BasinPeak.twelve·7`、`BasinPeak.far·7` |
| [BasinRise](../../Snapshot/BasinRise.lean) | `BasinRise.floor·3`、`BasinRise.start·6`、`BasinRise.ratio·6`、`BasinRise.price·6`、`BasinRise.six·7`、`BasinRise.eighteen·7`、`BasinRise.fiveThree·6` |
| [BoundaryDescent](../../Snapshot/BoundaryDescent.lean) | `BoundaryDescent.shrink_four·2`、`BoundaryDescent.shrink_eight·2`、`BoundaryDescent.prefix_cover·5`、`BoundaryDescent.descent·9`、`BoundaryDescent.least_edge_residues·4`、`BoundaryDescent.least_edge_odd·6` |
| [BoundedBasin](../../Snapshot/BoundedBasin.lean) | `BoundedBasin.append·0`、`BoundedBasin.commonBound·1`、`BoundedBasin.avoidBefore·1`、`BoundedBasin.smallTerm·1` |
| [BranchFrame](../../Snapshot/BranchFrame.lean) | `BranchFrame.bad·1`、`BranchFrame.split·0`、`BranchFrame.retain·4` |
| [BranchScale](../../Snapshot/BranchScale.lean) | `BranchScale.decay·0`、`BranchScale.polynomial·1`、`BranchScale.sieve·3`、`BranchScale.cost·1`、`BranchScale.base·4`、`BranchScale.keep·6` |
| [CapMass](../../Snapshot/CapMass.lean) | `CapMass.hitBound·0`、`CapMass.quarter·0`、`CapMass.grow·2`、`CapMass.cap_of_path·1`、`CapMass.twice·0`、`CapMass.double_path·2`、`CapMass.peak_step·0`、`CapMass.partner_bounded·2`、`CapMass.entry_at_exact_height·3`、`CapMass.different_peaks·1` |
| [CascadeMin](../../Snapshot/CascadeMin.lean) | `CascadeMin.test52·0`、`CascadeMin.least·3`、`CascadeMin.edge·0`、`CascadeMin.route·1`、`CascadeMin.last·2` |
| [CascadeShort](../../Snapshot/CascadeShort.lean) | `CascadeShort.split·3`、`CascadeShort.compare·3`、`CascadeShort.source·3`、`CascadeShort.minClock·6` |
| [ChainFirst](../../Snapshot/ChainFirst.lean) | `ChainFirst.gates·8`、`ChainFirst.after·3`、`ChainFirst.strip·4`、`ChainFirst.clocks·5` |
| [ChainTrace](../../Snapshot/ChainTrace.lean) | `ChainTrace.project·2`、`ChainTrace.up·3`、`ChainTrace.single·2`、`ChainTrace.labels·0`、`ChainTrace.sparse·8`、`ChainTrace.many·6` |
| [ChargeLanding](../../Snapshot/ChargeLanding.lean) | `ChargeLanding.splitOdds·0`、`ChargeLanding.splitCharge·0`、`ChargeLanding.inherited·0`、`ChargeLanding.billOdd·0`、`ChargeLanding.early·1`、`ChargeLanding.lateFive·5` |
| [ChargeSeparation](../../Snapshot/ChargeSeparation.lean) | `ChargeSeparation.pos·1`、`ChargeSeparation.arm·1`、`ChargeSeparation.crossBound·4`、`ChargeSeparation.separation·4`、`ChargeSeparation.ratio·1`、`ChargeSeparation.oneSided·1`、`ChargeSeparation.directional·0`、`ChargeSeparation.width·7`、`ChargeSeparation.sumCost·1` |
| [Clock24](../../Snapshot/Clock24.lean) | `Clock24.left5·0`、`Clock24.right5·0`、`Clock24.shifted·0`、`Clock24.hit_orders·3`、`Clock24.branch123·0`、`Clock24.branch124·0`、`Clock24.survives·1`、`Clock24.ninth·0`、`Clock24.polarize·2` |
| [ClockCap](../../Snapshot/ClockCap.lean) | `ClockCap.simultaneous·0`、`ClockCap.pooledBound·0`、`ClockCap.across·0` |
| [ClockEscape](../../Snapshot/ClockEscape.lean) | `ClockEscape.smallBefore·2`、`ClockEscape.escape·1`、`ClockEscape.residual·5`、`ClockEscape.rootOutside·4`、`ClockEscape.rootSupport·4`、`ClockEscape.deficitCap·4` |
| [ClockLift](../../Snapshot/ClockLift.lean) | `ClockLift.delay·0`、`ClockLift.after·0`、`ClockLift.liftHit·0`、`ClockLift.seed·1` |
| [ClockSection](../../Snapshot/ClockSection.lean) | `ClockSection.antichain·4`、`ClockSection.through·4`、`ClockSection.recover·2` |
| [CompetingBridge](../../Snapshot/CompetingBridge.lean) | `CompetingBridge.before·4`、`CompetingBridge.cuts·3`、`CompetingBridge.bridge·3` |
| [CorridorTest](../../Snapshot/CorridorTest.lean) | `CorridorTest.future·1`、`CorridorTest.compare·0` |
| [CoverBudget](../../Snapshot/CoverBudget.lean) | `CoverBudget.row·2`、`CoverBudget.few·3`、`CoverBudget.allbad·1`、`CoverBudget.transfer·2` |
| [CrossScale](../../Snapshot/CrossScale.lean) | `CrossScale.unique_back·3`、`CrossScale.pair_back·6`、`CrossScale.nested·1`、`CrossScale.offset_step·2` |
| [CutCollision](../../Snapshot/CutCollision.lean) | `CutCollision.unique·2`、`CutCollision.route·2`、`CutCollision.chain·3`、`CutCollision.project·4`、`CutCollision.stay·2`、`CutCollision.bounds·1`、`CutCollision.classify·0`、`CutCollision.start·1`、`CutCollision.next·2`、`CutCollision.anchor·1`、`CutCollision.actual·1`、`CutCollision.descent·0`、`CutCollision.supported·3`、`CutCollision.gate·2` |
| [CutWitness](../../Snapshot/CutWitness.lean) | `CutWitness.sameAway·1`、`CutWitness.freePair·0`、`CutWitness.square·1`、`CutWitness.ratioTwo·1`、`CutWitness.ordinaryFactor·0`、`CutWitness.scale·2`、`CutWitness.needsEdge·3`、`CutWitness.growth·1`、`CutWitness.bridge·3`、`CutWitness.lengthBound·3` |
| [CycleArms](../../Snapshot/CycleArms.lean) | `CycleArms.trans·2`、`CycleArms.off·3`、`CycleArms.entry·7`、`CycleArms.branch·1`、`CycleArms.rectangle·5`、`CycleArms.oddNext·1`、`CycleArms.reverse·2`、`CycleArms.strong·1`、`CycleArms.notOne·4`×、`CycleArms.tiny·3`、`CycleArms.criterion·3` |
| [DeepFork](../../Snapshot/DeepFork.lean) | `DeepFork.bounds·3`、`DeepFork.shadow·0`、`DeepFork.deep·8` |
| [DeepReturn](../../Snapshot/DeepReturn.lean) | `DeepReturn.transfer·6`、`DeepReturn.return4·2`、`DeepReturn.return5·2`、`DeepReturn.block4·2`、`DeepReturn.block5·2`、`DeepReturn.decrease4·1`、`DeepReturn.decrease5·1`、`DeepReturn.extend4·2`、`DeepReturn.extend5·2`、`DeepReturn.short4·2`、`DeepReturn.short5·2`、`DeepReturn.last17·2` |
| [DeepTriple](../../Snapshot/DeepTriple.lean) | `DeepTriple.coupled·1`、`DeepTriple.liftAll·8`、`DeepTriple.lower·5` |
| [DelayBarrier](../../Snapshot/DelayBarrier.lean) | `DelayBarrier.slice·1`、`DelayBarrier.relax·2`、`DelayBarrier.thin·1`、`DelayBarrier.safe·4`、`DelayBarrier.weak·3`、`DelayBarrier.reduce·6`、`DelayBarrier.batch·9` |
| [DelayChain](../../Snapshot/DelayChain.lean) | `DelayChain.step·0`、`DelayChain.earlier·2`、`DelayChain.delay·7`、`DelayChain.chain·5`、`DelayChain.cost·4` |
| [DelaySchedule](../../Snapshot/DelaySchedule.lean) | `DelaySchedule.allTimes·11`、`DelaySchedule.lateCopies·2` |
| [DistantPair](../../Snapshot/DistantPair.lean) | `DistantPair.bridge·2`、`DistantPair.crossed·2`、`DistantPair.reverse·3`、`DistantPair.matchOld·0`、`DistantPair.oldShare·2`、`DistantPair.offset·0`、`DistantPair.obstruction·2`×、`DistantPair.sharp·0`、`DistantPair.remote·2` |
| [DoorClock](../../Snapshot/DoorClock.lean) | `DoorClock.inject·3`、`DoorClock.sharp·5`、`DoorClock.failure·6`、`DoorClock.height·1` |
| [DoorWindow](../../Snapshot/DoorWindow.lean) | `DoorWindow.bound·7`、`DoorWindow.barrier·9`、`DoorWindow.lowDoor·7`、`DoorWindow.tailTest·5` |
| [EdgeChains](../../Snapshot/EdgeChains.lean) | `EdgeChains.unique_child·2`、`EdgeChains.unique_parent·2`、`EdgeChains.ratio·2`、`EdgeChains.root_iff·0`、`EdgeChains.preserve·3` |
| [EffectiveClear](../../Snapshot/EffectiveClear.lean) | `EffectiveScale.stopBound·2`、`EffectiveScale.pairClear·3`、`EffectiveScale.manyClear·4` |
| [EffectiveFamily](../../Snapshot/EffectiveFamily.lean) | `EffectiveScale.family·5`、`EffectiveScale.exponential·3`、`EffectiveScale.disjoint·5` |
| [EffectiveFee](../../Snapshot/EffectiveFee.lean) | `EffectiveFee.normalize·3`、`EffectiveFee.absorb·1`、`EffectiveFee.small·12` |
| [EffectivePair](../../Snapshot/EffectivePair.lean) | `EffectiveScale.scales·3`、`EffectiveScale.pair·3`、`EffectiveScale.many·4`、`EffectiveScale.roomy·4`、`EffectiveScale.clear·4` |
| [EffectiveScale](../../Snapshot/EffectiveScale.lean) | `EffectiveScale.fit·6`、`EffectiveScale.power·1`、`EffectiveScale.scale·1` |
| [EightArms](../../Snapshot/EightArms.lean) | `EightArms.inverse8·0`、`EightArms.unit·1`、`EightArms.unitRun·1`、`EightArms.threeCycle·0`、`EightArms.lastOdd·2`、`EightArms.firstB·3`、`EightArms.hits8·3`、`EightArms.visits7·0`、`EightArms.account·0`、`EightArms.absorbed·2` |
| [EntropyCut](../../Snapshot/EntropyCut.lean) | `EntropyCut.add·0`、`EntropyCut.uniqueTime·2`、`EntropyCut.via·3`、`EntropyCut.disjointLevel·6`、`EntropyCut.globalLow·4`、`EntropyCut.later·2`、`EntropyCut.sameClock·4` |
| [EntryWindow](../../Snapshot/EntryWindow.lean) | `EntryWindow.splitRun·0`、`EntryWindow.splitCount·0`、`EntryWindow.cut·2`、`EntryWindow.unique·3`、`EntryWindow.synchronous·3`、`EntryWindow.lengthUnique·2`、`EntryWindow.oddUnique·2`、`EntryWindow.charge·6` |
| [ExitBarrier](../../Snapshot/ExitBarrier.lean) | `ExitBarrier.before·4`、`ExitBarrier.backwards·0`、`ExitBarrier.excursion·4`、`ExitBarrier.noShortRow·2` |
| [ExitDeadline](../../Snapshot/ExitDeadline.lean) | `ExitDeadline.falling·1`、`ExitDeadline.split·2`、`ExitDeadline.brokenCount·3`、`ExitDeadline.width·2`、`ExitDeadline.stage·5`、`ExitDeadline.schedule·4`、`ExitDeadline.firstOrLate·1` |
| [ExitSieve](../../Snapshot/ExitSieve.lean) | `ExitSieve.step·1`、`ExitSieve.fork·1`、`ExitSieve.bands·2`、`ExitSieve.sieve·3`、`ExitSieve.ratio·2` |
| [ExitTransport](../../Snapshot/ExitTransport.lean) | `ExitTransport.compose·3`、`ExitTransport.lower·4`、`ExitTransport.uniqueParent·2`、`ExitTransport.exitTime·2`、`ExitTransport.cluster·3`、`ExitTransport.attachBill·4`、`ExitTransport.rootAndBill·8` |
| [ExplicitPorts](../../Snapshot/ExplicitPorts.lean) | `ExplicitPorts.path·1`、`ExplicitPorts.source·4`、`ExplicitPorts.both·3`、`ExplicitPorts.lift·3` |
| [FanActual](../../Snapshot/FanActual.lean) | `FanActual.actual·9`、`FanActual.minimum·9` |
| [FanCharges](../../Snapshot/FanCharges.lean) | `FanCharges.linear·2`、`FanCharges.bounded·3`、`FanCharges.recover·3`、`FanCharges.square·1` |
| [FanDeadline](../../Snapshot/FanDeadline.lean) | `FanDeadline.normalize·2`、`FanDeadline.cheap·7`、`FanDeadline.moving·4` |
| [FastChain](../../Snapshot/FastChain.lean) | `FastChain.safe·4`、`FastChain.both·6`、`FastChain.avoid·4` |
| [FirstClock](../../Snapshot/FirstClock.lean) | `FirstClock.lastTest·0`、`FirstClock.translate·1`、`FirstClock.clock·4`、`FirstClock.ordered·4` |
| [FirstJoin](../../Snapshot/FirstJoin.lean) | `FirstJoin.crossing_predecessor·2`、`FirstJoin.same_tail·3`、`FirstJoin.first_landing_iff_high_run·6`、`FirstJoin.never_lands_iff·3`、`FirstJoin.disjoint_landing_labels·2`、`FirstJoin.landing_in_layer_block·7` |
| [FloorBand](../../Snapshot/FloorBand.lean) | `FloorBand.span·3`、`FloorBand.noReturn·2`、`FloorBand.coef·0`、`FloorBand.radiusCost·1`、`FloorBand.loss·1`、`FloorBand.decay·0`、`FloorBand.rare·1`、`FloorBand.keep·2`、`FloorBand.necessary·2`、`FloorBand.comparison·0` |
| [FloorLadder](../../Snapshot/FloorLadder.lean) | `FloorLadder.gain·5`、`FloorLadder.ladder·3`、`FloorLadder.immediate·1` |
| [FloorRoot](../../Snapshot/FloorRoot.lean) | `FloorRoot.double·1`、`FloorRoot.doubleInterval·1`、`FloorRoot.inside·2`、`FloorRoot.shells·2`、`FloorRoot.prefixShell·2`、`FloorRoot.shellLower·4`、`FloorRoot.minimum·1`、`FloorRoot.outside·3`、`FloorRoot.unitAfter·1`、`FloorRoot.keyHit·3`、`FloorRoot.atBound·0`、`FloorRoot.concentrate·3`、`FloorRoot.retain·6`、`FloorRoot.support·6` |
| [FloorTernary](../../Snapshot/FloorTernary.lean) | `FloorTernary.column·4`、`FloorTernary.split3·0`、`FloorTernary.weak·2`、`FloorTernary.retain·5`、`FloorTernary.support·5`、`FloorTernary.screenBound·0`、`FloorTernary.emptyScreen·1` |
| [FloorUnion](../../Snapshot/FloorUnion.lean) | `FloorUnion.least·1`、`FloorUnion.selectFirst·1`、`FloorUnion.earlier·2`、`FloorUnion.terminal·5`、`FloorUnion.inject·3`、`FloorUnion.cover·2`、`FloorUnion.unique·2`、`FloorUnion.image·0`、`FloorUnion.tail·1`、`FloorUnion.sparse·1` |
| [FloorVisits](../../Snapshot/FloorVisits.lean) | `FloorVisits.visits·0`、`FloorVisits.incomparable·6`、`FloorVisits.label·2`、`FloorVisits.early·2` |
| [FoldShell](../../Snapshot/FoldShell.lean) | `FoldShell.join·0`、`FoldShell.halve·1`、`FoldShell.fold·0`、`FoldShell.dom·0`、`FoldShell.basic·0`、`FoldShell.extra·1`、`FoldShell.blocks·1`、`FoldShell.permanent·0` |
| [ForkCollision](../../Snapshot/ForkCollision.lean) | `ForkCollision.aligned·5`、`ForkCollision.clockAt·3`、`ForkCollision.twoArms·3`、`ForkCollision.unitArms·1`、`ForkCollision.lossEq·0`、`ForkCollision.sameClock·2`、`ForkCollision.beforeFork·4`、`ForkCollision.separation·3` |
| [ForkScreen](../../Snapshot/ForkScreen.lean) | `ForkScreen.uncertified·2`、`ForkScreen.noDeficit·4`、`ForkScreen.screenWitness·4`、`ForkScreen.differentKeys·3`、`ForkScreen.differentPayments·4` |
| [ForwardFloors](../../Snapshot/ForwardFloors.lean) | `ForwardFloors.pull·0`、`ForwardFloors.cost·1`、`ForwardFloors.uniform·1`、`ForwardFloors.drop·3`、`ForwardFloors.falls·2`、`ForwardFloors.retain·4` |
| [FreeFanCut](../../Snapshot/FreeFanCut.lean) | `FreeFanCut.reduce·4`、`FreeFanCut.sandwich·2`、`FreeFanCut.sub·2`、`FreeFanCut.fixed·2` |
| [FutureMinima](../../Snapshot/FutureMinima.lean) | `FutureMinima.scale·0`、`FutureMinima.fanBound·2`、`FutureMinima.noDrop·1`、`FutureMinima.budget·0`、`FutureMinima.sparse·3`、`FutureMinima.guarded·2` |
| [FutureWeights](../../Snapshot/FutureWeights.lean) | `FutureWeights.inverse·1`、`FutureWeights.shell·4`、`FutureWeights.tail·2`、`FutureWeights.guardedTotal·4` |
| [GatePacking](../../Snapshot/GatePacking.lean) | `GatePacking.width·1`、`GatePacking.union·2`、`GatePacking.one·1`、`GatePacking.packing·3` |
| [GateTest](../../Snapshot/GateTest.lean) | `GateTest.pos·1`、`GateTest.unit·1`、`GateTest.live_iff·0`、`GateTest.easy·2`、`GateTest.forUnit·3`、`GateTest.equivalent·0`、`GateTest.commonMin·0` |
| [GuardEdgeTime](../../Snapshot/GuardEdgeTime.lean) | `GuardEdgeTime.edge·4`、`GuardEdgeTime.sharp·0` |
| [GuardFront](../../Snapshot/GuardFront.lean) | `GuardFront.same·1`、`GuardFront.failure·1`、`GuardFront.test·0`、`GuardFront.earlier·6`、`GuardFront.close·4`、`GuardFront.cut·1`、`GuardFront.front·2`、`GuardFront.unique·2`、`GuardFront.freeCut·2`、`GuardFront.single·4` |
| [GuardGainTail](../../Snapshot/GuardGainTail.lean) | `GuardGainTail.unitLink·4`、`GuardGainTail.link·2`、`GuardGainTail.spec·0`、`GuardGainTail.certify·2`、`GuardGainTail.r22·0`、`GuardGainTail.r146·0`、`GuardGainTail.r153·0`、`GuardGainTail.cascade·1` |
| [GuardHalfCharge](../../Snapshot/GuardHalfCharge.lean) | `GuardHalfCharge.half·1`、`GuardHalfCharge.third·1`、`GuardHalfCharge.sharp·2`、`GuardHalfCharge.cost·2`、`GuardHalfCharge.orbit·2`、`GuardHalfCharge.lower·2`、`GuardHalfCharge.window·3`、`GuardHalfCharge.before·3` |
| [GuardImpostor](../../Snapshot/GuardImpostor.lean) | `GuardImpostor.cap·0`、`GuardImpostor.climb·1`、`GuardImpostor.pair·0`、`GuardImpostor.gap·1`、`GuardImpostor.window·3`、`GuardImpostor.blocker·6`×、`GuardImpostor.check·5`×、`GuardImpostor.binary·1`、`GuardImpostor.ternary·2`、`GuardImpostor.construct·1`、`GuardImpostor.delayed·1` |
| [GuardPair](../../Snapshot/GuardPair.lean) | `GuardPair.adjacent·5`、`GuardPair.firstRoot·3`、`GuardPair.lock·5` |
| [GuardPeakBand](../../Snapshot/GuardPeakBand.lean) | `GuardPeakBand.same·6`、`GuardPeakBand.band·9`、`GuardPeakBand.above·4` |
| [GuardPeakClock](../../Snapshot/GuardPeakClock.lean) | `GuardPeakClock.evenCost·1`、`GuardPeakClock.loss·1`、`GuardPeakClock.gap·1`、`GuardPeakClock.deficit·4`、`GuardPeakClock.missing·4`、`GuardPeakClock.toll·5`、`GuardPeakClock.early·6` |
| [GuardPeakFamily](../../Snapshot/GuardPeakFamily.lean) | `GuardPeakClock.family·5`、`GuardPeakClock.larger·3`、`GuardPeakClock.lower·5` |
| [GuardPeakLag](../../Snapshot/GuardPeakLag.lean) | `GuardPeakLag.scaled·0`、`GuardPeakLag.budget·3`、`GuardPeakLag.fast·6`、`GuardPeakLag.slow·6`、`GuardPeakLag.align·2`、`GuardPeakLag.displaced·7`、`GuardPeakLag.orbit·5` |
| [GuardPeakOuter](../../Snapshot/GuardPeakOuter.lean) | `GuardPeakOuter.oddUnit·1`、`GuardPeakOuter.seen·1`、`GuardPeakOuter.charge·3`、`GuardPeakOuter.cap·2`、`GuardPeakOuter.barrier·6`、`GuardPeakOuter.displaced·7` |
| [GuardPeakRows](../../Snapshot/GuardPeakRows.lean) | `GuardPeakClock.row·4`、`GuardPeakClock.adjacent·0` |
| [GuardRunBoundary](../../Snapshot/GuardRunBoundary.lean) | `GuardRunBoundary.sound·1`、`GuardRunBoundary.complete·0`、`GuardRunBoundary.two·1`、`GuardRunBoundary.bound·3`、`GuardRunBoundary.pull·3`、`GuardRunBoundary.splitAt·1`、`GuardRunBoundary.adjacent·2`、`GuardRunBoundary.descent·5`、`GuardRunBoundary.inheritBad·2`、`GuardRunBoundary.earlier·4`、`GuardRunBoundary.leastBarrier·4`、`GuardRunBoundary.leastGuard·2`、`GuardRunBoundary.escape·6` |
| [GuardRunLoss](../../Snapshot/GuardRunLoss.lean) | `GuardRunLoss.charge·1`、`GuardRunLoss.half·4` |
| [GuardRunPack](../../Snapshot/GuardRunPack.lean) | `GuardRunPack.oddUnique·1`、`GuardRunPack.inject·1`、`GuardRunPack.size·1`、`GuardRunPack.unique·2`、`GuardRunPack.encode·1`、`GuardRunPack.pad·2`、`GuardRunPack.one·0`、`GuardRunPack.many·0`、`GuardRunPack.split·0`、`GuardRunPack.reserve·2`、`GuardRunPack.cap·0`、`GuardRunPack.rate·2`、`GuardRunPack.residual·5` |
| [GuardRunWindow](../../Snapshot/GuardRunWindow.lean) | `GuardRunWindow.grow·2`、`GuardRunWindow.window·4`、`GuardRunWindow.power·0`、`GuardRunWindow.tight·4` |
| [GuardSegment](../../Snapshot/GuardSegment.lean) | `GuardSegment.sound·4`、`GuardSegment.complete·2`、`GuardSegment.screened·3`、`GuardSegment.small·1` |
| [GuardSummit](../../Snapshot/GuardSummit.lean) | `GuardSummit.finite·2`、`GuardSummit.summit·2`、`GuardSummit.alternative·0` |
| [GuardSwitch](../../Snapshot/GuardSwitch.lean) | `GuardSwitch.pass·0`、`GuardSwitch.odd·2`、`GuardSwitch.line·2`、`GuardSwitch.branch·2`、`GuardSwitch.empty·1`、`GuardSwitch.first·3` |
| [GuardTreeTest](../../Snapshot/GuardTreeTest.lean) | `GuardTreeTest.sound·5`×、`GuardTreeTest.verify·1`、`GuardTreeTest.sample·0`、`GuardTreeTest.first39·0` |
| [GuardTwelve](../../Snapshot/GuardTwelve.lean) | `GuardTwelve.row·0`、`GuardTwelve.reject·2`、`GuardTwelve.certify·4`、`GuardTwelve.four·0` |
| [GuardTwoRuns](../../Snapshot/GuardTwoRuns.lean) | `GuardTwoRuns.link·1`、`GuardTwoRuns.block·1`、`GuardTwoRuns.route·1`、`GuardTwoRuns.reject·3`、`GuardTwoRuns.cost·3`、`GuardTwoRuns.cert·8`、`GuardTwoRuns.row23·0`、`GuardTwoRuns.row7·0`、`GuardTwoRuns.row19·0`、`GuardTwoRuns.row31·0` |
| [GuardedCount](../../Snapshot/GuardedCount.lean) | `GuardedCount.unique·2`、`GuardedCount.onward·2`、`GuardedCount.band·3`、`GuardedCount.injective·4`、`GuardedCount.flat·0`、`GuardedCount.count·4` |
| [GuardedWeight](../../Snapshot/GuardedWeight.lean) | `GuardedWeight.point·2`、`GuardedWeight.heavy·5`、`GuardedWeight.piece·2`、`GuardedWeight.tail·2` |
| [HeightGain](../../Snapshot/HeightGain.lean) | `HeightGain.back·2`、`HeightGain.front·2`、`HeightGain.safePrefix·2`、`HeightGain.left·0`、`HeightGain.right·0`、`HeightGain.blocked·2`、`HeightGain.power·1`、`HeightGain.gain·1`、`HeightGain.family·0`、`HeightGain.monoHeight·2`、`HeightGain.window·2`、`HeightGain.count·2` |
| [HeightPool](../../Snapshot/HeightPool.lean) | `HeightPool.doubling·0`、`HeightPool.exactPool·1`、`HeightPool.cap·1`、`HeightPool.total·3` |
| [HoleThreshold](../../Snapshot/HoleThreshold.lean) | `HoleThreshold.away·2`、`HoleThreshold.threshold·4`、`HoleThreshold.cut·6`、`HoleThreshold.highHole·3`、`HoleThreshold.nearby·3`、`HoleThreshold.sandwich·7`、`HoleThreshold.bypass·9`、`HoleThreshold.fixed·6`、`HoleThreshold.coexist·3` |
| [HubVariance](../../Snapshot/HubVariance.lean) | `HubVariance.invariant·1`、`HubVariance.fold·2`、`HubVariance.control·4`、`HubVariance.mono·1`、`HubVariance.row·2`、`HubVariance.binary·1`、`HubVariance.variance·3`、`HubVariance.alternative·8` |
| [InverseExit](../../Snapshot/InverseExit.lean) | `InverseExit.lowUnique·2`、`InverseExit.highUnique·2`、`InverseExit.billUnique·2`、`InverseExit.lift·3`、`InverseExit.strictlyMore·3`、`InverseExit.disjoint·8`、`InverseExit.bracket·2` |
| [InversePrefix](../../Snapshot/InversePrefix.lean) | `InversePrefix.high·2`、`InversePrefix.cut·1`、`InversePrefix.cell·2`、`InversePrefix.unique·2` |
| [IslandArms](../../Snapshot/IslandArms.lean) | `IslandArms.exclude·1`、`IslandArms.line·1`、`IslandArms.table·0`、`IslandArms.apart·4` |
| [IslandCert](../../Snapshot/IslandCert.lean) | †`IslandCert.row4·1`、†`IslandCert.row5·1`、†`IslandCert.row12·1`、†`IslandCert.row20·1`、†`IslandCert.row28·1`、†`IslandCert.row36·1`、†`IslandCert.row37·1`、†`IslandCert.row44·1`、†`IslandCert.row52·1`、†`IslandCert.row60·1`、†`IslandCert.row68·1`、†`IslandCert.row69·1`、†`IslandCert.row76·1`、†`IslandCert.row84·1`、†`IslandCert.row92·1`、†`IslandCert.row100·1`、†`IslandCert.row101·1`、†`IslandCert.row108·1`、†`IslandCert.row116·1`、†`IslandCert.row124·1`、†`IslandCert.row132·1`、†`IslandCert.row133·1`、†`IslandCert.row140·1`、†`IslandCert.row148·1`、†`IslandCert.row156·1`、†`IslandCert.row164·1`、†`IslandCert.row165·1`、†`IslandCert.row172·1`、†`IslandCert.row180·1`、†`IslandCert.row188·1`、†`IslandCert.row196·1`、†`IslandCert.row197·1`、†`IslandCert.row204·1`、†`IslandCert.row212·1`、†`IslandCert.row220·1`、†`IslandCert.row228·1`、†`IslandCert.row229·1`、†`IslandCert.row236·1`、†`IslandCert.row244·1`、†`IslandCert.row252·1`、†`IslandCert.row260·1`、†`IslandCert.row261·1`、†`IslandCert.row268·1`、†`IslandCert.row276·1`、†`IslandCert.row284·1`、`IslandCert.rows·3` |
| [IslandCopyBarrier](../../Snapshot/IslandCopyBarrier.lean) | `IslandCopyBarrier.pure·1`、`IslandCopyBarrier.zero·1`、`IslandCopyBarrier.center·2`、`IslandCopyBarrier.pair·7`×、`IslandCopyBarrier.single·3`、`IslandCopyBarrier.oddPower·0`、`IslandCopyBarrier.compare·1`、`IslandCopyBarrier.clocks·2`、`IslandCopyBarrier.two·5` |
| [IslandCopyCount](../../Snapshot/IslandCopyCount.lean) | `IslandCopyCount.clocksAt·5`、`IslandCopyCount.pack·3`、`IslandCopyCount.inject·2`、`IslandCopyCount.count·0` |
| [IslandCount](../../Snapshot/IslandCount.lean) | `IslandCount.move·1`、`IslandCount.transport·0`、`IslandCount.bound·0` |
| [IslandEight](../../Snapshot/IslandEight.lean) | `IslandEight.first·0` |
| [IslandHeight](../../Snapshot/IslandHeight.lean) | `IslandHeight.remain·1`、`IslandHeight.floor·2`、`IslandHeight.separate·6`、`IslandHeight.cost·5` |
| [IslandNine](../../Snapshot/IslandNine.lean) | `IslandNine.row·0`、`IslandNine.equiv·0`、`IslandNine.bits·2`、`IslandNine.wide·1`、`IslandNine.residue·0`、`IslandNine.exampleShell·0` |
| [IslandRules](../../Snapshot/IslandRules.lean) | `IslandRules.same·0`、`IslandRules.even·0`、`IslandRules.odd·0`、`IslandRules.seed·1`、`IslandRules.law·2`、`IslandRules.mid·3`、`IslandRules.left·4`、`IslandRules.right·4` |
| [IslandSlope](../../Snapshot/IslandSlope.lean) | `IslandSlope.lift·1`、`IslandSlope.interval·3`、`IslandSlope.budget·1`、`IslandSlope.bound·3` |
| [IslandTenBase](../../Snapshot/IslandTenBase.lean) | `IslandTenBase.apartOf·2`、`IslandTenBase.allGood·0`、`IslandTenBase.sound·2`、`IslandTenBase.rule·2`、`IslandTenBase.seed·1` |
| [IslandTenCount](../../Snapshot/IslandTenCount.lean) | `IslandTenCount.transport·0` |
| [IslandTenLift](../../Snapshot/IslandTenLift.lean) | `IslandTenLift.unique·2`、†`IslandTenLift.rule·2`、`IslandTenLift.project·1`、`IslandTenLift.line·1`、`IslandTenLift.table·0`、`IslandTenLift.apart·1`、`IslandTenLift.transfer·1`、`IslandTenLift.count·0` |
| [IslandTenRows](../../Snapshot/IslandTenRows.lean) | †`IslandTenBase.row512_29·1`、†`IslandTenBase.row512_49·1`、†`IslandTenBase.row512_65·1`、†`IslandTenBase.row512_99·1`、†`IslandTenBase.row512_125·1`、†`IslandTenBase.row512_145·1`、†`IslandTenBase.row512_157·1`、†`IslandTenBase.row512_177·1`、†`IslandTenBase.row512_189·1`、†`IslandTenBase.row512_209·1`、†`IslandTenBase.row512_237·1`、†`IslandTenBase.row512_285·1`、†`IslandTenBase.row512_291·1`、†`IslandTenBase.row512_305·1`、†`IslandTenBase.row512_355·1`、†`IslandTenBase.row512_368·1`、†`IslandTenBase.row512_401·1`、†`IslandTenBase.row512_413·1`、†`IslandTenBase.row512_429·1`、†`IslandTenBase.row512_433·1`、†`IslandTenBase.row512_445·1`、†`IslandTenBase.row512_493·1`、†`IslandTenBase.row1536_45·1`、†`IslandTenBase.row1536_557·1`、†`IslandTenBase.row1536_1069·1`、†`IslandTenBase.row1536_109·1`、†`IslandTenBase.row1536_621·1`、†`IslandTenBase.row1536_1133·1`、†`IslandTenBase.row1536_173·1`、†`IslandTenBase.row1536_685·1`、†`IslandTenBase.row1536_1197·1`、†`IslandTenBase.row1536_301·1`、†`IslandTenBase.row1536_813·1`、†`IslandTenBase.row1536_1325·1`、†`IslandTenBase.row1536_365·1`、†`IslandTenBase.row1536_877·1`、†`IslandTenBase.row1536_1389·1`、`IslandTenBase.route·2` |
| [JointClocks](../../Snapshot/JointClocks.lean) | `JointClocks.build·9`、`JointClocks.compare·13` |
| [JointDelay](../../Snapshot/JointDelay.lean) | `JointDelay.total·4`、`JointDelay.joint·9` |
| [JointEnergy](../../Snapshot/JointEnergy.lean) | `JointEnergy.rigidity·6`、`JointEnergy.gate·2`、`JointEnergy.young·0`、`JointEnergy.subsetMass·2`、`JointEnergy.twoPeriods·1`、`JointEnergy.joint·3` |
| [JointEntry](../../Snapshot/JointEntry.lean) | `JointEntry.split·0`、`JointEntry.grow·1`、`JointEntry.increment·0`、`JointEntry.base·2`、`JointEntry.oneFirst·2` |
| [JointRetain](../../Snapshot/JointRetain.lean) | `JointRetain.pay·5`、`JointRetain.avoid·5` |
| [JointReturn](../../Snapshot/JointReturn.lean) | `JointReturn.affine·1`、`JointReturn.spec·2`、`JointReturn.pair_clock·1` |
| [JointWindow](../../Snapshot/JointWindow.lean) | `PhaseFork.convert·3`、`PhaseFork.induce·3`、`PhaseFork.jointFork·13`× |
| [JointWords](../../Snapshot/JointWords.lean) | `JointWords.eliminate·2`、`JointWords.recover_right·3`、`JointWords.recover_left·3`、`JointWords.gap·2`、`JointWords.gap_mod·2` |
| [LandingLift](../../Snapshot/LandingLift.lean) | `LandingLift.join·3`、`LandingLift.liftOdd·1`、`LandingLift.liftAdd·0`、`LandingLift.liftS·0`、`LandingLift.liftFirst·3`、`LandingLift.two·4`、`LandingLift.geometry·3`、`LandingLift.via16·2`、`LandingLift.cross·6` |
| [LandingMargins](../../Snapshot/LandingMargins.lean) | `LandingMargins.flagSpec·0`、`LandingMargins.slide·2`、`LandingMargins.uniform·2`、`LandingMargins.generic·7`、`LandingMargins.selectEvery·5` |
| [LandingSpread](../../Snapshot/LandingSpread.lean) | `LandingSpread.crossLanding·3`、`LandingSpread.landingSeparation·3`、`LandingSpread.landingWidth·6`、`LandingSpread.alignAux·7`、`LandingSpread.align·9`、`LandingSpread.small·2`、`LandingSpread.highSpread·11`、`LandingSpread.affineWidth·4` |
| [LandingTile](../../Snapshot/LandingTile.lean) | `LandingTile.tile·0`、`LandingTile.splice·0`、`LandingTile.ratio·3` |
| [LastOdd](../../Snapshot/LastOdd.lean) | `LastOdd.valid·0`、`LastOdd.step·1`、`LastOdd.tail·2`、`LastOdd.hit·1`、`LastOdd.path·1`、`LastOdd.uniqueTime·3`、`LastOdd.lift·2`、`LastOdd.split·2`、`LastOdd.unique·2`、`LastOdd.disjoint·5`、`LastOdd.off·2`、`LastOdd.last·4` |
| [LateGap](../../Snapshot/LateGap.lean) | `LateGap.permanentLate·2`、`LateGap.partition·1`、`LateGap.gap·1` |
| [LateTrace](../../Snapshot/LateTrace.lean) | `LateTrace.finite·0`、`LateTrace.shadows·4`、`LateTrace.budget·7` |
| [LowTransfer](../../Snapshot/LowTransfer.lean) | `LowTransfer.compare·1`、`LowTransfer.one·6`、`LowTransfer.low·6`、`LowTransfer.budget·3`、`LowTransfer.lowMass·10` |
| [MinCount](../../Snapshot/MinCount.lean) | `MinCount.floor·4`、`MinCount.noDrop·3`、`MinCount.early·0`、`MinCount.tilt·3`、`MinCount.two·3` |
| [MinLanding](../../Snapshot/MinLanding.lean) | `MinLanding.descend·2`、`MinLanding.landing·6`、`MinLanding.upperTail·6` |
| [MinimumSpread](../../Snapshot/MinimumSpread.lean) | `MinimumSpread.lift·4`、`MinimumSpread.occupied·3` |
| [MobileCount](../../Snapshot/MobileCount.lean) | `MobileCount.short·4`、`MobileCount.interval·3`、`MobileCount.laneBound·1`、`MobileCount.chooseLane·3`、`MobileCount.many·3`、`MobileCount.few·0` |
| [MobileFuture](../../Snapshot/MobileFuture.lean) | `MobileFuture.allOffsets·2`、`MobileFuture.tail·1`、`MobileFuture.sibling·4`、`MobileFuture.gate·4`、`MobileFuture.translate·0`、`MobileFuture.progression·4`、`MobileFuture.cheaper·4`、`MobileFuture.obstruct·6`、`MobileFuture.strip·8`、`MobileFuture.exclude73·3` |
| [MobileGap](../../Snapshot/MobileGap.lean) | `MobileGap.height·3`、`MobileGap.window·5`、`MobileGap.width·2`、`MobileGap.moving·4` |
| [MobileHybrid](../../Snapshot/MobileHybrid.lean) | `MobileHybrid.witness·1`、`MobileHybrid.hybrid·10` |
| [MobileLedger](../../Snapshot/MobileLedger.lean) | `MobileLedger.lift·2`、`MobileLedger.tight·4`、`MobileLedger.one·1`、`MobileLedger.ledger·2`、`MobileLedger.residual·4`、`MobileLedger.flowResidual·7`、`MobileLedger.octaves·5`、`MobileLedger.tileUnique·2`、`MobileLedger.canonical·1`、`MobileLedger.two·4`、`MobileLedger.miss·5`、`MobileLedger.sweep·4`、`MobileLedger.rootSweep·8` |
| [MobileLists](../../Snapshot/MobileLists.lean) | `MobileLists.sameBand·2`、`MobileLists.exceptional·0`、`MobileLists.listBound·0` |
| [MobileOctaves](../../Snapshot/MobileOctaves.lean) | `MobileOctaves.pay·1`、`MobileOctaves.geom·0`、`MobileOctaves.row·0`、`MobileOctaves.aggregate·0` |
| [MobileSuffix](../../Snapshot/MobileSuffix.lean) | `MobileSuffix.band·1`、`MobileSuffix.power·3`、`MobileSuffix.distance·4`、`MobileSuffix.exitDistance·7`、`MobileSuffix.joinRoot·1`、`MobileSuffix.rootDistance·3`、`MobileSuffix.suffix·5`、`MobileSuffix.multiplicity·0` |
| [MobileTail](../../Snapshot/MobileTail.lean) | `MobileTail.flat·0`、`MobileTail.perTarget·2`、`MobileTail.transfer·4`、`MobileTail.rise·0`、`MobileTail.attach·5`、`MobileTail.primitiveClock·6` |
| [MovingCeiling](../../Snapshot/MovingCeiling.lean) | `MovingCeiling.bounded·0`、`MovingCeiling.suffix·1`、`MovingCeiling.ceiling·3`、`MovingCeiling.uniform·1`、`MovingCeiling.shell·1` |
| [MovingFrame](../../Snapshot/MovingFrame.lean) | `MovingFrame.width·1`、`MovingFrame.image·1`、`MovingFrame.lists·2`、`MovingFrame.block·3`、`MovingFrame.lowAncestor·0`、`MovingFrame.allValues·1` |
| [MultiCover](../../Snapshot/MultiCover.lean) | `MultiCover.multi·4`、`MultiCover.deeper·1` |
| [MutualFamily](../../Snapshot/MutualFamily.lean) | `MutualFamily.next·2`、`MutualFamily.select·2` |
| [NegativeRoute](../../Snapshot/NegativeRoute.lean) | `NegativeRoute.joined·1`、`NegativeRoute.collision·4`、`NegativeRoute.rotate·5`、`NegativeRoute.separated·9`、`NegativeRoute.splitRecord·3` |
| [NineDescent](../../Snapshot/NineDescent.lean) | `NineDescent.one·3`、`NineDescent.many·3`、`NineDescent.arm·3`、`NineDescent.straight·3`、`NineDescent.crossed·3`、`NineDescent.nine·3`、`NineDescent.normal·2`、`NineDescent.fold64·2`、`NineDescent.fold49·2`、`NineDescent.fold73·2`、`NineDescent.fold89·2`、`NineDescent.join33·2`、`NineDescent.iterateFold·2`、`NineDescent.budget·0`、`NineDescent.overlap·2` |
| [OddCharge](../../Snapshot/OddCharge.lean) | `OddCharge.update·0`、`OddCharge.ordered·0`、`OddCharge.exactLoss·0`、`OddCharge.forced·3`、`OddCharge.upper·1`、`OddCharge.quadruple·0`、`OddCharge.signedCancel·0`、`OddCharge.sharedRatio·0`、`OddCharge.cost5·3` |
| [OddInflow](../../Snapshot/OddInflow.lean) | `FirstJoin.extra_of_residue·2`、`FirstJoin.extra_within_four·2`、`FirstJoin.step_double·0`、`FirstJoin.even_landing_included·3`、`FirstJoin.extra_landing_disjoint·3`、`FirstJoin.arbitrary_odd_transfer·6` |
| [OptimalShell](../../Snapshot/OptimalShell.lean) | `OptimalShell.positive·1`、`OptimalShell.restore·3`、`OptimalShell.optimal·2`、`OptimalShell.count·1`、`OptimalShell.residual·2`、`OptimalShell.escape·3` |
| [OrbitBirth](../../Snapshot/OrbitBirth.lean) | `OrbitBirth.split·0`、`OrbitBirth.upBound·0`、`OrbitBirth.downBound·0` |
| [OrbitCharge](../../Snapshot/OrbitCharge.lean) | `OrbitCharge.uniform·5`、`OrbitCharge.arbitraryLate·6` |
| [OrbitLeak](../../Snapshot/OrbitLeak.lean) | `OrbitLeak.step·0`、`OrbitLeak.born_le·0`、`OrbitLeak.carry·0`、`OrbitLeak.force·6` |
| [OrbitMix](../../Snapshot/OrbitMix.lean) | `OrbitMix.all·3`、`OrbitMix.visits·4`、`OrbitMix.mix·2`、`OrbitMix.clearCost·1`、`OrbitMix.bound·6` |
| [OrbitPower](../../Snapshot/OrbitPower.lean) | `OrbitPower.compress·5`、`OrbitPower.power·6` |
| [OrbitPrefix](../../Snapshot/OrbitPrefix.lean) | `OrbitPrefix.exactIslands·0`、`OrbitPrefix.up·0`、`OrbitPrefix.death·0`、`OrbitPrefix.live_le·0`、`OrbitPrefix.bounds·0` |
| [OrbitProject](../../Snapshot/OrbitProject.lean) | `OrbitProject.project·0`、`OrbitProject.cost·1` |
| [OrbitTurn](../../Snapshot/OrbitTurn.lean) | `OrbitTurn.crossing·2`、`OrbitTurn.one·3`、`OrbitTurn.faults·1`、`OrbitTurn.orient·0`、`OrbitTurn.cost·1` |
| [OrdinaryFirst](../../Snapshot/OrdinaryFirst.lean) | `OrdinaryFirst.convert·3`、`OrdinaryFirst.same·0` |
| [OverlapShift](../../Snapshot/OverlapShift.lean) | `OverlapShift.twice_tri·0`、`OverlapShift.six_area·0`、`OverlapShift.phase_bound·2`、`OverlapShift.shift·0` |
| [PackingEnergy](../../Snapshot/PackingEnergy.lean) | `PackingEnergy.gap·2`、`PackingEnergy.triangular·1`、`PackingEnergy.pair·0`、`PackingEnergy.budget·0`、`PackingEnergy.all·0`、`PackingEnergy.restricted·1` |
| [PairCycle](../../Snapshot/PairCycle.lean) | `PairCycle.clearIff·0`、`PairCycle.both·4`、`PairCycle.shiftValues·4`、`PairCycle.cycle·3`、`PairCycle.arms·4` |
| [PairDelay](../../Snapshot/PairDelay.lean) | `PairDelay.clear·2`、`PairDelay.shiftHit·1`、`PairDelay.iffFirst·2`、`PairDelay.shiftEvent·2`、`PairDelay.reduce·4`、`PairDelay.bothCost·2` |
| [PairLaw](../../Snapshot/PairLaw.lean) | `PairLaw.replace·2`、`PairLaw.discrepancy·2`、`PairLaw.paid·3` |
| [PairTrace](../../Snapshot/PairTrace.lean) | `PairTrace.bound·1`、`PairTrace.finite·0`、`PairTrace.shadow·3`、`PairTrace.alternative·5` |
| [PeakMerge](../../Snapshot/PeakMerge.lean) | `FirstJoin.transfer_to_common_cap·6`、`FirstJoin.direct_pair·7` |
| [PeakRatio](../../Snapshot/PeakRatio.lean) | `PeakRatio.stop·1`、`PeakRatio.bound·0`、`PeakRatio.halve·2`、`PeakRatio.converse·1`、`PeakRatio.double·2`、`PeakRatio.square·0`、`PeakRatio.decay·0`、`PeakRatio.transfer·6` |
| [PeakWindow](../../Snapshot/PeakWindow.lean) | `PeakWindow.transfer·8`、`PeakWindow.twelve·8`、`PeakWindow.far·8`、`PeakWindow.hidden·4`、`PeakWindow.reconstruct·1`、`PeakWindow.forceHeight·3`、`PeakWindow.farSite·7`、`PeakWindow.twelveSite·7`、`PeakWindow.lag·3`、`PeakWindow.farLag·7`、`PeakWindow.twelveLag·7` |
| [PhaseFork](../../Snapshot/PhaseFork.lean) | `PhaseFork.grow·2`、`PhaseFork.slow·2`、`PhaseFork.powers·4`、`PhaseFork.adjusted·8`、`PhaseFork.scale·1`、`PhaseFork.disjoint·5`×、`PhaseFork.combine·4`、`PhaseFork.fork·12`×、`PhaseFork.joint·0`、`PhaseFork.meet·1` |
| [PhaseTransfer](../../Snapshot/PhaseTransfer.lean) | `PhaseTransfer.firstY·0`、`PhaseTransfer.firstX·0`、`PhaseTransfer.unitY·0`、`PhaseTransfer.unitX·0`、`PhaseTransfer.aligned·0`、`PhaseTransfer.suffix·2` |
| [PooledCertificate](../../Snapshot/PooledCertificate.lean) | `PooledCertificate.chunk·1`、`PooledCertificate.freshCount·3`、`PooledCertificate.compare·3`、`PooledCertificate.certificate·2` |
| [PortControl](../../Snapshot/PortControl.lean) | `PortControl.small·1`、`PortControl.control·0` |
| [PortCover](../../Snapshot/PortCover.lean) | `PortCover.all·1`、`PortCover.count·1` |
| [PortCross](../../Snapshot/PortCross.lean) | `PortCross.forward·2`、`PortCross.extend·2`、`PortCross.firstPair·4`、`PortCross.sources·6` |
| [PortGap](../../Snapshot/PortGap.lean) | `PortGap.owner·5`、`PortGap.two·1`、`PortGap.freeParent·2`、`PortGap.avoid·5`、`PortGap.gap·6`、`PortGap.progression·5`、`PortGap.separate·7`、`PortGap.skipped·7`×、`PortGap.finiteGap·4`、`PortGap.existsHole·3`、`PortGap.bounded·3`、`PortGap.iffGap·5` |
| [PortMinimum](../../Snapshot/PortMinimum.lean) | `PortMinimum.unit·1`、`PortMinimum.existsMin·1`、`PortMinimum.base·1`、`PortMinimum.mono·3`、`PortMinimum.jump·3`、`PortMinimum.portBound·2`、`PortMinimum.escapes·1`、`PortMinimum.exactJump·3`、`PortMinimum.plateau·5` |
| [PortPlateau](../../Snapshot/PortPlateau.lean) | `PortPlateau.size·2`、`PortPlateau.priceScale·2`、`PortPlateau.portPrice·2`、`PortPlateau.onChain·3`、`PortPlateau.endpoint·3`、`PortPlateau.endpointUnique·5`、`PortPlateau.via·8` |
| [PortSuffix](../../Snapshot/PortSuffix.lean) | `PortSuffix.thin·1`、`PortSuffix.transfer·5`、`PortSuffix.project·2`、`PortSuffix.lists·5` |
| [PortTable](../../Snapshot/PortTable.lean) | `PortTable.residues·0`、`PortTable.table·1`、`PortTable.ordinary·2`、`PortTable.witness·1`、`PortTable.attach·4`、`PortTable.primitive·4` |
| [PortalCount](../../Snapshot/PortalCount.lean) | `PortalCount.preserve·1`、`PortalCount.prev·0`、`PortalCount.cost·0`、`PortalCount.entry·2`、`PortalCount.strict·0` |
| [PortalMass](../../Snapshot/PortalMass.lean) | `PortalMass.swap·0`、`PortalMass.support·1`、`PortalMass.bound·0`、`PortalMass.outlet·1` |
| [PortalUnion](../../Snapshot/PortalUnion.lean) | `PortalUnion.lock·3`、`PortalUnion.whole·2`、`PortalUnion.single·1`、`PortalUnion.unionBound·1` |
| [PortalWeights](../../Snapshot/PortalWeights.lean) | `PortalWeights.cert·0` |
| [PrimitiveAll](../../Snapshot/PrimitiveAll.lean) | `PrimitiveAll.allDepth·1`、`PrimitiveAll.avoid·1`、`PrimitiveAll.everyTable·2` |
| [PrimitivePeriodic](../../Snapshot/PrimitivePeriodic.lean) | `PrimitivePeriodic.pass·1`、`PrimitivePeriodic.iffRows·0`、`PrimitivePeriodic.transfer·2`、`PrimitivePeriodic.periodic·1`、`PrimitivePeriodic.filtered·1` |
| [PrimitiveRoots](../../Snapshot/PrimitiveRoots.lean) | `PrimitiveRoots.sumCover·2`、`PrimitiveRoots.findPrimitive·1`、`PrimitiveRoots.underlying·0`、`PrimitiveRoots.multiplicity·0`、`PrimitiveRoots.strip·0`、`PrimitiveRoots.halve·0`、`PrimitiveRoots.toUnits·1`、`PrimitiveRoots.prefLoss·1`、`PrimitiveRoots.many·2`、`PrimitiveRoots.force·3`、`PrimitiveRoots.sub·1`、`PrimitiveRoots.noGrowth·3`、`PrimitiveRoots.common·0`、`PrimitiveRoots.units·0`、`PrimitiveRoots.plentiful·2`、`PrimitiveRoots.unconditional·1`、`PrimitiveRoots.units3·0`、`PrimitiveRoots.explicitBound·1` |
| [PrimitiveTail](../../Snapshot/PrimitiveTail.lean) | `PrimitiveTail.late·1`、`PrimitiveTail.shortGrowth·3`、`PrimitiveTail.smallError·0` |
| [ProgressionCuts](../../Snapshot/ProgressionCuts.lean) | `ProgressionCuts.append·0`、`ProgressionCuts.afterPrefix·2`、`ProgressionCuts.unique·2`、`ProgressionCuts.paidEdge·4`、`ProgressionCuts.tailMeets·1`、`ProgressionCuts.movingRoot·0` |
| [RatioMass](../../Snapshot/RatioMass.lean) | `RatioMass.span·1`、`RatioMass.rows·2`、`RatioMass.mass·9` |
| [RealWindow](../../Snapshot/RealWindow.lean) | `RealWindow.offset·0` |
| [RecordBarrier](../../Snapshot/RecordBarrier.lean) | `RecordBarrier.pull·2`、`RecordBarrier.separate·3`、`RecordBarrier.barrier·6`、`RecordBarrier.escape·1`、`RecordBarrier.highRecord·2`、`RecordBarrier.towers·2` |
| [RecordLists](../../Snapshot/RecordLists.lean) | `RecordLists.through·5`、`RecordLists.sameKey·5`、`RecordLists.twoStage·2` |
| [ResidualBudget](../../Snapshot/ResidualBudget.lean) | `ResidualBudget.lowerBlock·2`、`ResidualBudget.contraction·2`、`ResidualBudget.floorBound·2`、`ResidualBudget.masked·2`、`ResidualBudget.eleven·1` |
| [ResidualTriple](../../Snapshot/ResidualTriple.lean) | `ResidualTriple.relative·4`、`ResidualTriple.decay·2` |
| [ResidueBranch](../../Snapshot/ResidueBranch.lean) | `ResidueBranch.proportion·0`、`ResidueBranch.sumCells·0`、`ResidueBranch.average·1`、`ResidueBranch.filteredShell·1`、`ResidueBranch.fromAP·1`、`ResidueBranch.fromDeficit·2`、`ResidueBranch.base·3` |
| [ResidueBudget](../../Snapshot/ResidueBudget.lean) | `ResidueBudget.parentZero·0`、`ResidueBudget.parentOne·0`、`ResidueBudget.rootCost·0` |
| [ReturnRise](../../Snapshot/ReturnRise.lean) | `ReturnRise.toll·4`、`ReturnRise.terminal·4`、`ReturnRise.initial·2`、`ReturnRise.forbid·2`、`ReturnRise.residue·3`、`ReturnRise.mod27·0`、`ReturnRise.residue3·3`、`ReturnRise.duration·8`、`ReturnRise.lockedTail·6`、`ReturnRise.excluded·6`× |
| [Rise265](../../Snapshot/Rise265.lean) | `Rise265.family·3`、`Rise265.twelve·1`、`Rise265.smaller·2`、`Rise265.twice·1` |
| [RiseClock](../../Snapshot/RiseClock.lean) | `RiseClock.extend·2`、`RiseClock.climb·1`、`RiseClock.witness·4`、`RiseClock.reject·4`、`RiseClock.short·0`、`RiseClock.more·0`、`RiseClock.far·0`、`RiseClock.separate·2` |
| [RiseExact](../../Snapshot/RiseExact.lean) | `RiseExact.ceiling·0`、`RiseExact.prior·3`、`RiseExact.firstEven·8`、`RiseExact.nextOdd·9`、`RiseExact.sharp·4` |
| [RiseFamilies](../../Snapshot/RiseFamilies.lean) | `RiseFamilies.lift·5`、`RiseFamilies.first·0`、`RiseFamilies.second·0`、`RiseFamilies.twice·0`、`RiseFamilies.far·0`、`RiseFamilies.fourth·0` |
| [RiseGain](../../Snapshot/RiseGain.lean) | `RiseGain.extra·3`、`RiseGain.direct·3`、`RiseGain.gain·4`、`RiseGain.toll·6`、`RiseGain.far·4` |
| [RiseLift](../../Snapshot/RiseLift.lean) | `RiseLift.plus·2`、`RiseLift.treeRay·1`、`RiseLift.next·1`、`RiseLift.sound·1` |
| [RiseReturn](../../Snapshot/RiseReturn.lean) | `RiseReturn.later·2`、`RiseReturn.start·1`、`RiseReturn.back·4`、`RiseReturn.evens·2`、`RiseReturn.flip·2`、`RiseReturn.rows·0`、`RiseReturn.longRun·3`、`RiseReturn.clock·2` |
| [RootCorridor](../../Snapshot/RootCorridor.lean) | `RootCorridor.oddsFloor·3`、`RootCorridor.twoPower·0`、`RootCorridor.corridor·3`、`RootCorridor.entrance·4`、`RootCorridor.necessary·11` |
| [RootLedger](../../Snapshot/RootLedger.lean) | `RootLedger.cap·2`、`RootLedger.positive·4`、`RootLedger.unpack·5`、`RootLedger.lower·11` |
| [ScaleVariance](../../Snapshot/ScaleVariance.lean) | `ScaleVariance.compareThree·2`、`ScaleVariance.unit·0`、`ScaleVariance.bounds·0`、`ScaleVariance.zone·4`、`ScaleVariance.separated·7` |
| [SeedMass](../../Snapshot/SeedMass.lean) | `SeedMass.cap·1`、`SeedMass.prior·0`、`SeedMass.pair·0`、`SeedMass.parts·0`、`SeedMass.start·0`、`SeedMass.budget·1`、`SeedMass.seeds·1` |
| [SharedFloors](../../Snapshot/SharedFloors.lean) | `SharedFloors.images·1`、`SharedFloors.joint·5`、`SharedFloors.allAncestors·6`、`SharedFloors.clock·8` |
| [SharedGate](../../Snapshot/SharedGate.lean) | `SharedGate.before·3`、`SharedGate.project·5`、`SharedGate.common·4`、`SharedGate.fiber·2`、`SharedGate.batch·2` |
| [SharedTrace](../../Snapshot/SharedTrace.lean) | `SharedTrace.projection·0`、`SharedTrace.traceCore·0`、`SharedTrace.traceBudget·1`、`SharedTrace.total·4` |
| [SharedWindow](../../Snapshot/SharedWindow.lean) | `SharedWindow.early·4`、`SharedWindow.window·4`、`SharedWindow.meet·4`、`SharedWindow.fiber·3`、`SharedWindow.batch·4` |
| [SiblingFlow](../../Snapshot/SiblingFlow.lean) | `SiblingFlow.predecessor·0`、`SiblingFlow.sibling·1`、`SiblingFlow.split_set·1`、`SiblingFlow.shift·0`、`SiblingFlow.exclusive·3` |
| [SiblingHub](../../Snapshot/SiblingHub.lean) | `SiblingHub.sibling·1`、`SiblingHub.step·2`、`SiblingHub.valid·1`、`SiblingHub.weight·1`、`SiblingHub.spacing·2`、`SiblingHub.exclude·10`×、`SiblingHub.block·0`、`SiblingHub.pack·3`、`SiblingHub.fiveEighths·7` |
| [SideSplit](../../Snapshot/SideSplit.lean) | `SideSplit.grid·1`、`SideSplit.findLevel·1`、`SideSplit.bypassSide·5`、`SideSplit.fork·2`、`SideSplit.ordinary·0` |
| [SignEdges](../../Snapshot/SignEdges.lean) | `SignEdges.left·3`、`SignEdges.right·3`、`SignEdges.route0·5`、`SignEdges.route1·3`、`SignEdges.route2·4`、`SignEdges.other·3`、`SignEdges.rigidity·4` |
| [SignedBoundary](../../Snapshot/SignedBoundary.lean) | `SignedBoundary.route0·2`、`SignedBoundary.route1·2`、`SignedBoundary.route2·2`、`SignedBoundary.left·2`、`SignedBoundary.right·2`、`SignedBoundary.descend32·2`、`SignedBoundary.split4·2`、`SignedBoundary.balance·2` |
| [SignedMass](../../Snapshot/SignedMass.lean) | `SignedMass.lock·4`、`SignedMass.spread·7`、`SignedMass.transport·4`、`SignedMass.mass·8` |
| [SingleShift](../../Snapshot/SingleShift.lean) | `SingleShift.powerTwo·0`、`SingleShift.exactThree·1`、`SingleShift.bothGaps·2`、`SingleShift.signed·0`、`SingleShift.anyEvent·1` |
| [SixReturn](../../Snapshot/SixReturn.lean) | `SixReturn.renewal·0`、`SixReturn.exitCuts·1`、`SixReturn.history·1`、`SixReturn.prefixCut·3`、`SixReturn.rescue·2`、`SixReturn.oddInverse·0`、`SixReturn.slot·1`、`SixReturn.conditional·1`、`SixReturn.arbitrary·0` |
| [SlowCylinder](../../Snapshot/SlowCylinder.lean) | `SlowCylinder.six·0`、`SlowCylinder.large·3`、`SlowCylinder.digits·2`、`SlowCylinder.upper·0`、`SlowCylinder.delay·4` |
| [SpineFan](../../Snapshot/SpineFan.lean) | `SpineFan.forward·1`、`SpineFan.short·1`、`SpineFan.count·2`、`SpineFan.project·2`、`SpineFan.smallAncestor·2`、`SpineFan.high·1` |
| [SpineLowMass](../../Snapshot/SpineLowMass.lean) | `SpineLowMass.cap·0`、`SpineLowMass.ceiling·0`、`SpineLowMass.thin·0`、`SpineLowMass.sparseSites·1`、`SpineLowMass.joint·1` |
| [SpineLowTail](../../Snapshot/SpineLowTail.lean) | `SpineLowTail.shell·0`、`SpineLowTail.one·1`、`SpineLowTail.blockBound·1`、`SpineLowTail.jointTail·1` |
| [SpineLowWords](../../Snapshot/SpineLowWords.lean) | `SpineLowWords.recStep·0`、`SpineLowWords.bound·0` |
| [SpineMass](../../Snapshot/SpineMass.lean) | `SpineMass.low·4`、`SpineMass.flat·0`、`SpineMass.mass·3`、`SpineMass.block·4` |
| [SpineMedian](../../Snapshot/SpineMedian.lean) | `SpineMedian.crossing·2`、`SpineMedian.tail·2`、`SpineMedian.median·1`、`SpineMedian.cut·3`、`SpineMedian.coupled·5` |
| [SpinePort](../../Snapshot/SpinePort.lean) | `SpinePort.first·4`、`SpinePort.incompatible·4`、`SpinePort.route·4` |
| [SpineRecord](../../Snapshot/SpineRecord.lean) | `SpineRecord.necessary·3`、`SpineRecord.exactRecord·2` |
| [SpineShift](../../Snapshot/SpineShift.lean) | `SpineShift.edge·5`、`SpineShift.lock·3`、`SpineShift.port·4`、`SpineShift.chain·4` |
| [StableBasin](../../Snapshot/StableBasin.lean) | `StableBasin.first·4`、`StableBasin.underlying·0`、`StableBasin.toUnits·2`、`StableBasin.many·2`、`StableBasin.force·4` |
| [StableEntry](../../Snapshot/StableEntry.lean) | `StableEntry.protect·2`、`StableEntry.stable·3`、`StableEntry.beginAt·2`、`StableEntry.late·3`、`StableEntry.fork·7`、`StableEntry.low·5`、`StableEntry.entry·4`、`StableEntry.returns·4` |
| [StableFamily](../../Snapshot/StableFamily.lean) | `StableFamily.delayed·5`、`StableFamily.dichotomy·7` |
| [StablePorts](../../Snapshot/StablePorts.lean) | `StablePorts.back·5`、`StablePorts.forced·4`、`StablePorts.rich·4`、`StablePorts.adjacent·3` |
| [StrictFold](../../Snapshot/StrictFold.lean) | `StrictFold.power·1`、`StrictFold.grow·0`、`StrictFold.yes·0`、`StrictFold.strict·0` |
| [Summit16](../../Snapshot/Summit16.lean) | `Summit16.residue·0`、`Summit16.rows·0`、`Summit16.meet·0`、`Summit16.sync·0` |
| [Summit20](../../Snapshot/Summit20.lean) | `Summit20.residue·0`、`Summit20.rows·0`、`Summit20.sync·0` |
| [SummitBudget](../../Snapshot/SummitBudget.lean) | `SummitBudget.period·0`、`SummitBudget.repeats·1`、`SummitBudget.shorten·4`、`SummitBudget.next_ge·0`、`SummitBudget.boundedAdjust·1`、`SummitBudget.reducePaid·3`、`SummitBudget.batch·1` |
| [SummitConflict](../../Snapshot/SummitConflict.lean) | `SummitConflict.clash·4`、`SummitConflict.ceiling·0`、`SummitConflict.pair·0`、`SummitConflict.unbounded·0` |
| [SummitCore](../../Snapshot/SummitCore.lean) | `SummitCore.apartQ·3`、`SummitCore.meet·2`、`SummitCore.bound·2`、`SummitCore.checks·2`、`SummitCore.localGuard·3` |
| [SummitCorrelation](../../Snapshot/SummitCorrelation.lean) | `SummitCorrelation.rotation·0`、`SummitCorrelation.eqn·0`、`SummitCorrelation.squeeze·0`、`SummitCorrelation.paid·3` |
| [SummitDistinct](../../Snapshot/SummitDistinct.lean) | `SummitDistinct.drops·2`、`SummitDistinct.later·5`、`SummitDistinct.distinct·7`、`SummitDistinct.failClock·2`、`SummitDistinct.tie·5`、`SummitDistinct.triple·0`、`SummitDistinct.sequence·0` |
| [SummitDoubleFail](../../Snapshot/SummitDoubleFail.lean) | `SummitDoubleFail.later·6`、`SummitDoubleFail.common·6`、`SummitDoubleFail.general·3`、`SummitDoubleFail.two·0` |
| [SummitDoubleLog](../../Snapshot/SummitDoubleLog.lean) | `SummitDoubleLog.lift·0`、`SummitDoubleLog.construct·0`、`SummitDoubleLog.rate·5`、`SummitDoubleLog.first·0` |
| [SummitExactRate](../../Snapshot/SummitExactRate.lean) | `SummitExactRate.weighted·2`、`SummitExactRate.speed·2`、`SummitExactRate.matchRate·5`、`SummitExactRate.construct·0`、`SummitExactRate.first·0` |
| [SummitFlex](../../Snapshot/SummitFlex.lean) | `SummitFlex.step·0`、`SummitFlex.refineOne·2`、`SummitFlex.more·2`、`SummitFlex.cancelTwo·1`、`SummitFlex.cancel·1`、`SummitFlex.keep·3`、`SummitFlex.adjust·1`、`SummitFlex.batch·1` |
| [SummitFourSelect](../../Snapshot/SummitFourSelect.lean) | `SummitFourSelect.skipInj·1`、`SummitFourSelect.group·0`、`SummitFourSelect.sequence·0` |
| [SummitGap](../../Snapshot/SummitGap.lean) | `SummitGap.strict·2`、`SummitGap.gap·2`、`SummitGap.exp·2`、`SummitGap.upward·3` |
| [SummitLift](../../Snapshot/SummitLift.lean) | `SummitLift.powUnit·0`、`SummitLift.mulUnit·2`、`SummitLift.step·0`、`SummitLift.odd·1`、`SummitLift.minus·0`、`SummitLift.lift·1`、`SummitLift.transfer·2`、`SummitLift.both·0` |
| [SummitMany](../../Snapshot/SummitMany.lean) | `SummitMany.bounded·2`、`SummitMany.many·3` |
| [SummitMargin](../../Snapshot/SummitMargin.lean) | `SummitMargin.small·2`、`SummitMargin.margin·0` |
| [SummitMultiplicity](../../Snapshot/SummitMultiplicity.lean) | `SummitMultiplicity.cut·0`、`SummitMultiplicity.mass·1`、`SummitMultiplicity.charge·1`、`SummitMultiplicity.lower·2`、`SummitMultiplicity.consecutive·2`、`SummitMultiplicity.next·1`、`SummitMultiplicity.sync·2`、`SummitMultiplicity.double·3` |
| [SummitOutlet](../../Snapshot/SummitOutlet.lean) | `SummitOutlet.many·3`、`SummitOutlet.four·0` |
| [SummitOutletUnique](../../Snapshot/SummitOutletUnique.lean) | `SummitOutlet.terminal·5`、`SummitOutlet.unique·7`、`SummitOutlet.separate·7` |
| [SummitPairTree](../../Snapshot/SummitPairTree.lean) | `SummitPairTree.closed·0`、`SummitPairTree.same·0`、`SummitPairTree.fork3·0`、`SummitPairTree.root3·0`、`SummitPairTree.liftBoth·1`、`SummitPairTree.two·2`、`SummitPairTree.blocks·0`、`SummitPairTree.growth·0`、`SummitPairTree.mono·0` |
| [SummitRate](../../Snapshot/SummitRate.lean) | `SummitRate.logStep·2`、`SummitRate.outer·1`、`SummitRate.inner·2`、`SummitRate.convert·2`、`SummitRate.explicit·0`、`SummitRate.first·0`、`SummitRate.grows·1` |
| [SummitResidue](../../Snapshot/SummitResidue.lean) | `SummitResidue.valuation·2`、`SummitResidue.apart·2`、`SummitResidue.project·1`、`SummitResidue.cost·1`、`SummitResidue.total·4` |
| [SummitRunCount](../../Snapshot/SummitRunCount.lean) | `SummitRunCount.uniq·1`、`SummitRunCount.two·2`、`SummitRunCount.counted·2`、`SummitRunCount.bound·4`、`SummitRunCount.fail·1`、`SummitRunCount.guard·3` |
| [SummitRuns](../../Snapshot/SummitRuns.lean) | `SummitRuns.reduce·3`、`SummitRuns.plus·5`、`SummitRuns.pack·1`、`SummitRuns.total·4`、`SummitRuns.live·3` |
| [SummitSeed](../../Snapshot/SummitSeed.lean) | `SummitSeed.sound·1`、`SummitSeed.insert·3`、`SummitSeed.first·0`、`SummitSeed.fourteen·0`、`SummitSeed.seed·0`、`SummitSeed.many·3` |
| [SummitSharedWord](../../Snapshot/SummitSharedWord.lean) | `SummitSharedWord.words·0`、`SummitSharedWord.source·3`、`SummitSharedWord.guard·5`、`SummitSharedWord.weighted·4` |
| [SummitSix](../../Snapshot/SummitSix.lean) | `SummitSix.eval3·2`、`SummitSix.residue·0`、`SummitSix.rows·1`、`SummitSix.sync·1` |
| [SummitSixDrop](../../Snapshot/SummitSixDrop.lean) | `SummitSixDrop.sequence·0` |
| [SummitSixLoss](../../Snapshot/SummitSixLoss.lean) | `SummitSixLoss.four·0` |
| [SummitSlice](../../Snapshot/SummitSlice.lean) | `SummitSlice.separate·2`、`SummitSlice.adjacent·1`、`SummitSlice.edge·3`、`SummitSlice.digit·1`、`SummitSlice.inj·4`、`SummitSlice.complement·0`、`SummitSlice.perm·1`、`SummitSlice.exactCount·2` |
| [SummitSpeed](../../Snapshot/SummitSpeed.lean) | `SummitSpeed.five·0`、`SummitSpeed.logarithm·2`、`SummitSpeed.scale·2`、`SummitSpeed.ascent·2`、`SummitSpeed.atPeak·4`、`SummitSpeed.first·0`、`SummitSpeed.grows·1` |
| [SummitThreeMargin](../../Snapshot/SummitThreeMargin.lean) | `SummitThreeMargin.simultaneous·0`、`SummitThreeMargin.delayed·0`、`SummitThreeMargin.first·0` |
| [SummitTree](../../Snapshot/SummitTree.lean) | `SummitTree.valStep·0`、`SummitTree.branch·0`、`SummitTree.interleave·0`、`SummitTree.fork·0`、`SummitTree.base·0`、`SummitTree.reduce·0`、`SummitTree.root·0`、`SummitTree.parent·1`、`SummitTree.decay·0` |
| [SummitTriple](../../Snapshot/SummitTriple.lean) | `SummitTripleLocal.residue·0`、`SummitTripleLocal.rows·0`、`SummitTripleLocal.meet·0`、`SummitTripleLocal.cancel·4`、`SummitTripleLocal.ordered·11`×、`SummitTripleLocal.distinct·1`、`SummitTripleLocal.impossible·3`×、`SummitTripleLocal.equal·5`、`SummitTripleLocal.fail·0`、`SummitTripleLocal.unbounded·0` |
| [TernaryBand](../../Snapshot/TernaryBand.lean) | `TernaryBand.band·1`、`TernaryBand.unique·2`、`TernaryBand.depth·3`、`TernaryBand.atCut·3`、`TernaryBand.strip·1`、`TernaryBand.window·3` |
| [TernaryEnergy](../../Snapshot/TernaryEnergy.lean) | `TernaryEnergy.shift·1`、`TernaryEnergy.twice·2`、`TernaryEnergy.stride·2`、`TernaryEnergy.cs·0`、`TernaryEnergy.one·1`、`TernaryEnergy.two·1`、`TernaryEnergy.perSq·1`、`TernaryEnergy.fibres·10`、`TernaryEnergy.thirds·0`、`TernaryEnergy.subper·1`、`TernaryEnergy.splitE·2`、`TernaryEnergy.contraction·4` |
| [TimelyJoint](../../Snapshot/TimelyJoint.lean) | `TimelyJoint.retain·13`、`TimelyJoint.extend·3` |
| [TripleAverage](../../Snapshot/TripleAverage.lean) | `TripleAverage.add·0`、`TripleAverage.scale·0`、`TripleAverage.swap·0`、`TripleAverage.peak·1`、`TripleAverage.total·0`、`TripleAverage.select·2`、`TripleAverage.mass·5` |
| [TripleCover](../../Snapshot/TripleCover.lean) | `TriplePath.leaf24_1·3`、`TriplePath.leaf24_13·3`、`TriplePath.leaf12_1·3`、`TriplePath.leaf36_7·3`、`TriplePath.leaf72_19·3`、`TriplePath.leaf72_55·3`、`TriplePath.leaf36_19·3`、`TriplePath.leaf288_31·3`、`TriplePath.leaf576_175·3`、`TriplePath.leaf576_463·3`、`TriplePath.leaf288_175·3`、`TriplePath.leaf144_31·3`、`TriplePath.leaf144_103·3`、`TriplePath.leaf72_31·3`、`TriplePath.leaf288_67·3`、`TriplePath.leaf288_211·3`、`TriplePath.leaf144_67·3`、`TriplePath.leaf144_139·3`、`TriplePath.leaf72_67·3`、`TriplePath.leaf36_31·3`、`TriplePath.leaf12_7·3`、`TriplePath.leaf6_1·3`、`TriplePath.leaf6_3·3`、`TriplePath.leaf96_5·3`、`TriplePath.leaf96_53·3`、`TriplePath.leaf48_5·3`、`TriplePath.leaf576_29·3`、`TriplePath.leaf576_317·3`、`TriplePath.leaf288_29·3`、`TriplePath.leaf288_125·3`、`TriplePath.leaf288_221·3`、`TriplePath.leaf96_29·3`、`TriplePath.leaf192_77·3`、`TriplePath.leaf192_173·3`、`TriplePath.leaf96_77·3`、`TriplePath.leaf48_29·3`、`TriplePath.leaf24_5·3`、`TriplePath.leaf24_17·3`、`TriplePath.leaf12_5·3`、`TriplePath.leaf96_11·3`、`TriplePath.leaf288_59·3`、`TriplePath.leaf1152_155·3`、`TriplePath.leaf1152_731·3`、`TriplePath.leaf576_155·3`、`TriplePath.leaf1152_443·3`、`TriplePath.leaf1152_1019·3`、`TriplePath.leaf576_443·3`、`TriplePath.leaf288_155·3`、`TriplePath.leaf288_251·3`、`TriplePath.leaf96_59·3`、`TriplePath.leaf48_11·3`、`TriplePath.leaf192_35·3`、`TriplePath.leaf192_131·3`、`TriplePath.leaf96_35·3`、`TriplePath.leaf192_83·3`、`TriplePath.leaf384_179·3`、`TriplePath.leaf384_371·3`、`TriplePath.leaf192_179·3`、`TriplePath.leaf96_83·3`、`TriplePath.leaf48_35·3`、`TriplePath.leaf24_11·3`、`TriplePath.leaf72_23·3`、`TriplePath.leaf144_47·3`、`TriplePath.leaf288_119·3`、`TriplePath.leaf288_263·3`、`TriplePath.leaf144_119·3`、`TriplePath.leaf72_47·3`、`TriplePath.leaf72_71·3`、`TriplePath.leaf24_23·3`、`TriplePath.leaf12_11·3`、`TriplePath.leaf6_5·3`、`TriplePath.allOdd·3` |
| [TriplePath](../../Snapshot/TriplePath.lean) | `TriplePath.sound·4`、`TriplePath.certify·4`、`TriplePath.split2·2`、`TriplePath.split3·3` |
| [TriplePhase](../../Snapshot/TriplePhase.lean) | `TriplePhase.size·0`、`TriplePhase.phase·6` |
| [TripleRigidity](../../Snapshot/TripleRigidity.lean) | `TriplePath.pair·3`、`TriplePath.allEdges·3`、`TriplePath.rigidity8·4`、`TriplePath.hitStep·0`、`TriplePath.hitOrbit·0`、`TriplePath.collatz_iff·0` |
| [TripleWitness](../../Snapshot/TripleWitness.lean) | `TripleWitness.sound·2`、`TripleWitness.checked·0`、`TripleWitness.examples·0` |
| [TwinCapacity](../../Snapshot/TwinCapacity.lean) | `TwinCapacity.comparable·2`、`TwinCapacity.chain·6`、`TwinCapacity.same·5`、`TwinCapacity.unique·7`、`TwinCapacity.budget·3` |
| [TwinMinimum](../../Snapshot/TwinMinimum.lean) | `TwinMinimum.free·1`、`TwinMinimum.sides·3`、`TwinMinimum.atSide·3`、`TwinMinimum.cross·5`、`TwinMinimum.jumpClass·5`、`TwinMinimum.joint·11`、`TwinMinimum.flee·3` |
| [TwinSaving](../../Snapshot/TwinSaving.lean) | `TwinSaving.shift·0`、`TwinSaving.bound·3`、`TwinSaving.pair·6` |
| [TwoShifts](../../Snapshot/TwoShifts.lean) | `TwoShifts.spine·0`、`TwoShifts.design·3`、`TwoShifts.two·8`×、`TwoShifts.half·4` |
| [WidePacking](../../Snapshot/WidePacking.lean) | `WidePacking.longBudget·0`、`WidePacking.many·0`、`WidePacking.part·1`、`WidePacking.pull·0` |
| [WindowCatch](../../Snapshot/WindowCatch.lean) | `WindowCatch.extend·2`、`WindowCatch.exactTime·0`、`WindowCatch.atLabel·1`、`WindowCatch.sandwich·2`、`WindowCatch.upperClock·5`、`WindowCatch.catchAtCut·2`、`WindowCatch.lowerList·4` |
| [WordCover](../../Snapshot/WordCover.lean) | `WordCover.extend·2`、`WordCover.chain·4`、`WordCover.reach·0`、`WordCover.closed·1`、`WordCover.frontAll·2`、`WordCover.split·1`、`WordCover.mono·2`、`WordCover.lowSlope·3`、`WordCover.partition·1`、`WordCover.bound·2` |
| [WordTriples](../../Snapshot/WordTriples.lean) | `WordTriples.size·1`、`WordTriples.fixedWord·1`、`WordTriples.prepend·2`、`WordTriples.uniform·4`、`WordTriples.paid·2` |

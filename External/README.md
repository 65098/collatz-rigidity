# Mazur 正下密度接入

[Density.lean](Density.lean) 直接导入 CollatzPredecessorDensity 和 Proofs.DensityBridge。两者在同一个 Lean 4.30.0-rc2 环境中从源码编译。核心和论文使用同一编译器，构建目录相互隔离。

新判据见 [LadderGoal](LadderGoal.lean)、[MovingGoal](MovingGoal.lean) 和 [MeshCriterion](MeshCriterion.lean)。它们都保留了尚待证明的上界条件。各路线的量词与适用范围见[研究进度](../docs/overview/STATUS.md)。

## 依赖维护与历史复现

日常验证使用根目录的 `bash verify_path.sh`。下列操作会重编外部依赖，仅用于从源复现。

Linux、Python 3.11+、curl、tar 和 elan。安装 leanprover/lean4:v4.30.0-rc2，在 CollatzResearch 根目录运行

```bash
bash scripts/verify_full.sh
```

首次运行需要网络及数 GB 的空间。默认把上游源码、Mathlib 缓存和编译输出隔离在 .lake/density，JOBS 可调并行数，默认 6。仅复核外部接入可运行 bash External/verify.sh。可信本地工作目录已准备完毕时，可用 bash scripts/verify_full.sh --resume 复用已编译模块。首次验证、变更依赖或验证陌生构建目录时应使用全新的 DENSITY_WORK 目录并省略 --resume。核心工程的 bash scripts/verify.sh 与 scripts/clean_verify.sh 均不执行外部下载和重编。

## 来源与版本

使用 Lech Mazur 在 [ProofAtlas 发布的反例推论](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/)。[前驱扩展 v1.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/positive-lower-density-collatz-predecessors-v1.1-source.zip) 配合[基础包 v2.1](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/positive-density-log-time-collatz-v2.1-source.zip)。下载的源码适用其随附的 Apache-2.0 许可及 NOTICE。本目录还收录了 [FixedPascal.lean](FixedPascal.lean) 等对上游配对递推及其估计的改编。原始许可、署名与改动说明见 [ThirdParty/Mazur](../ThirdParty/Mazur/README.md)。具体输入哈希见 [archives.sha256](archives.sha256)。

- prepare.py 核对两个 ZIP，使用公开的 assemble.py 还原 389 个 Lean 文件，核对 assembly.json 和固定版本依赖的源归档。
- 工具链提交 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc。Mathlib 提交 5450b53e5ddc75d46418fabb605edbf36bd0beb6，另八个包按上游 lake-manifest.json 固定。cache.sh 使用 Mathlib 的缓存工具取得依赖编译产物，不从源码重建整个 Mathlib。
- upstream_build.py 按清单的依赖顺序调用 Lean，编译全部 388 个公开接口依赖及接口文件和单独的 Verification.ReleaseAudit。该审计的日志位于构建目录的 upstream/.lake/replay/Verification.ReleaseAudit.log。
- local_build.py 只读复制本地闭包。在共享的 Proofs.Competition 源码中将 excludeLast 的一处 simpa 限定到 if_neg 和 Nat.add_zero，避免新版化简器提前拆分加法等于零的命题。没有改动本地或上游的定义、定理签名。
- 接入阶段先编译 Density.lean 和 [Check.lean](Check.lean)。后者检查目标签名、定理的传递公理，并确认最终归约实际依赖 Mazur 定理、计数转换和 convergenceFromShells。
- [audit_all.py](audit_all.py) 在所有外部模块编译完成后运行，核对目录与排程，联合导入全部生成对象的模块，遍历其声明（含私有及自动生成的声明）。它拒绝 unsafe 声明及依赖 propext、Quot.sound、Classical.choice 以外公理的声明。Check、FloorCheck 和 CorridorAudit 三个独立检查文件直接运行，不生成导入对象。

## 数学接口

ordinaryStep、ordinaryOrbit、reachesOne 连接普通步迭代与本地快捷步。countPrefix 对所有 N 证明两种计数都取 0<x<N，包含 N 为 0、1 的空区间。density 对上游给出的正实数 r 取自然数 c>1/r，得到整数形式的前缀下界。shellDensity 再用翻倍不变性推出所有充分大的二倍区间都有统一正比例下界。

convergenceFromSparse 的唯一研究假设是对任意自然数 A、L，存在 N>L 和 d，使 A·MultiCover.tail N d N N<N。sparse_iff_convergence 还证明其逆向，因此这个条件与猜想等价。没有证明该稀疏估计，也没有导入有关 Banthia 首落或固定截断的声明。

如果直接解压官方工具链，可令统一工具链的 bin 目录位于 PATH 首位，并把 DENSITY_LEAN_BIN 设为同一工具链的 bin 绝对路径。完整脚本会核实外部编译器版本及提交。默认 CI 的 Lean 作业只验证核心，外部重建单独运行。

## 本地验收记录

2026-12-28 完成。公开包的 389 个模块全部由固定的 Lean 4.30.0-rc2 直接编译，包含上游 Verification.ReleaseAudit。Mathlib 缓存工具取得 3,547 份缓存。上游发布审计遍历三个根定理，记录 4,717 个项目声明。本地重编的 222 个模块与主工程统计重叠。完整验证最后一步使用 --resume 重用已在此机器编译的产物。未使用下载的 Mazur 证明二进制。

实际检查的根包括上游反例定理、本地 countPrefix、density、shellDensity、convergenceFromSparse 和 sparse_iff_convergence。六个根都仅依赖 propext、Classical.choice、Quot.sound。依赖路径检查通过。核心的 docs/overview/MODULES.md 只列 4.19.0 项目，扩展单独验证，本轮的 279 条 Checked 记录涉及 205 个不同声明，含来自上游和核心的声明。

[Support.lean](Support.lean) 另检查 necessarySupport、convergenceFromSupport 与 necessaryBands 的公理。三者也仅使用上述标准公理。前两个使用无深度因子的 uniform，所需加权支持稀疏性仍是开放条件。详见 [STATUS](../docs/overview/STATUS.md)。

中心窗口扩展增加 necessaryCenter、necessaryReachBands、convergenceFromWindow。Support.lean 检查这三个根的公理，并沿 convergenceFromWindow 的依赖图核对外部正下密度定理、variance、exceptionalTail、compareWindow。中心窗口测试仍为显式前提。

[FloorDensity](FloorDensity.lean) 与 [FloorRootDensity](FloorRootDensity.lean) 由工作区同名源码逐字复制，校验和见 originals.sha256。验证脚本在本地完整依赖闭包上直接编译这两份文件。[FloorCheck](FloorCheck.lean) 检查筛选等价命题和证明依赖，并证明低成本覆盖充分条件和目标 1 的对照结果。核心模块与外部模块分开统计。

[RootCorridorDensity](RootCorridorDensity.lean)、[CorridorDensity](CorridorDensity.lean)、[CorridorAudit](CorridorAudit.lean) 和前述两份外部快照共同列入 originals.sha256。外部验证同时运行原作者的依赖检查和 [FloorCheck](FloorCheck.lean) 的加强判据审计。CorridorAudit.equivalence 中的 FiniteTest 仍带有无界的全称量词。

[PrimitiveDensity](PrimitiveDensity.lean) 处理无更小三进制单位前驱的反例。原始外部快照共十六份。FloorCheck 对 PrimitiveTail.late 等关键定理另行执行存在性、定理类型及公理检查，避免仅通过名称收集公理时漏检未导入声明。

[ForwardDensity](ForwardDensity.lean) 依赖 PrimitiveDensity，给出同一批反例的多时刻前驱约束。[NaturalDensity](NaturalDensity.lean) 依赖 Proofs.PeriodicApprox，证明 MinimalUnit 的自然密度存在。FloorCheck 检查这两份文件的主定理，同时检查固定二进制余类抽样的有限误差界。后者的误差随模数增长，不能直接写成对所有模数一致的极限。

[SharedDensity.necessary](SharedDensity.lean) 把前缀中同一批反例的多时刻性质接到共享首落的壳层计数。它还保留反例存在这一前提。验证脚本另行核验 SharedShell、SharedGate、GatePacking 和 SharedFloors 的相关声明。

[SharedDensity.afterLanding](SharedDensity.lean) 将同一选壳方法用于首落后的有限窗口。验证时另查 DeadlineTrace.combined、PostLandingTrace.total、ExitDeadline.schedule 的声明类型和公理。

[SharedDensity.scheduleOutside](SharedDensity.lean) 与 ScheduleShell.retain 也已通过扩展审计。此处保留的源包括未首落者，不能直接当作已首落样本的下界。

[SharedDensity.scheduleLanded](SharedDensity.lean) 与 TimedSchedule.retain 已通过扩展审计，沿用 scheduleOutside 的预算并保证按时首落。

[SharedDensity.pairLanded](SharedDensity.lean) 与 TimedPair.retain 已通过扩展审计。该桥接经 ForwardDensity.necessary 依赖上游反例正下密度定理，经 TimedPair.retain 使用双向计数和首次合流截断。

[CycleDensity.equivalence](CycleDensity.lean) 经 FloorRootDensity.shell 使用上游前驱正下密度定理。FloorCheck 审计两个方向与关键依赖。这里的正比例针对两个区间 [N,2N)、[M,2M) 上的有序对，N 与 M 可以独立增长。

[AdjacentDensity.equivalence](AdjacentDensity.lean) 用具有指定同余条件的有向相邻入口给出非平凡周期的等价判据。[SharedDensity](SharedDensity.lean) 的 jointEffective、cycleEffective 使用 EffectiveScale 消去预算前提。clearShell 另用 EffectiveClear 的单名单和双向结论。详见 [进度说明](../docs/overview/STATUS.md)。

[FamilyDensity.necessary](FamilyDensity.lean) 使用反例集正下密度，[FamilyControl.basin](FamilyControl.lean) 使用固定奇单位前驱集正下密度。两者共享指数规模的选族引理。[SharedDensity.lateRectangle](SharedDensity.lean) 将第二条路径与相邻入口和双向首次相遇连接，给出非平凡周期的等价判据。

[StableDensity](StableDensity.lean) 使用指定根的前驱密度与前向筛选。[SharedDensity](SharedDensity.lean) 的 lateMass 处理双壳层的固定相邻入口，stableMass 处理同一最小单位反例的前驱。后者从 StableDensity.baseDensity 选壳，保留正比例的迟稳定来源。

[BranchDensity](BranchDensity.lean) 将任意指定的单位前驱接到迟稳定正比例计数，并区分正返回和无正返回分支。highAncestorMass 使用 PortMinimum.escapes 选高度，再使用两棵固定前驱树的密度。[BranchFrameBridge](BranchFrameBridge.lean) 另给出以前驱壳层质量和名单损失估计为假设的接口。

[BranchDensity.densityWindow](BranchDensity.lean) 结合上游前驱密度与首次接入值互斥计数，说明为何不能统一单点下界。[PortFrameBridge.plateau](PortFrameBridge.lean) 传递平台祖先的分支估计，仍要求指定首落质量与损失预算。

[TwinDensity](TwinDensity.lean) 审计周期双链的固定正比例缺口，以及 fixedCut 和 movingCut 的量词区别。只有固定门槛版本与猜想等价。cycleBypass 另说明达到高最低祖先标签与实际经过该祖先是不同事件。

[GuardCriterion](GuardCriterion.lean) 给出固定门槛下的精确判据。对于不被 3 整除的根，GuardedHigh 满足 Small 当且仅当存在更小单位源与根在允许不同步数时合流。[SideSplitDensity](SideSplitDensity.lean) 包含普通根 1 的对照结论。[GuardPairDensity.shared](GuardPairDensity.lean) 对满足 Guard 的非平凡周期根给出跨门槛统一的双入口时钟限制，尚未排除这类周期。

`GuardCriterion.candidates` 把固定门槛的 Small 判据限制到 [GuardSparse](../Proofs/GuardSparse.lean) 的候选根。该等价式使用有限检查判据。候选根数量上界由 shell 单独给出，不能替代逐根排除。

`GuardCriterion.scan` 对不被 3 整除的根 a 和任意固定 B，将 Small (GuardedHigh a B) 等价为存在深度 n 使 GuardTreeTest.scan a n n 返回假。此等价没有给出终止上界。

## 旋转与相邻边界

[TurnDensity.dyadic](TurnDensity.lean) 同时调用 [两侧正比例](BoundaryDensity.lean)、[旋转覆盖](LogApprox.lean)、[有限路径](TurnMesh.lean) 以及核心的 OrbitPower.compress 和 TurnDyadic.scale。[TurnDeadline](TurnDeadline.lean) 给出两种有限时钟的等价判据。两份文件末尾的运行命令检查声明的公理和关键直接依赖。详见[进度说明](../docs/overview/STATUS.md)。

若固定 Mathlib 缓存缺少 NumberTheory.DiophantineApproximation.Basic，External/verify.sh 会使用固定版本源码离线补编，成功后才将成品放入缓存目录。此步骤依赖上游准备阶段已取得源码和其余依赖。

## 跨尺度边界计数

[LeakSeries](LeakSeries.lean) 将几何误差和归一化壳层计数一起求尾和。若级数可和，充分靠后的任意粗层到任意细层的归一化预算都一致小。[TurnSeries](TurnSeries.lean) 先选粗层与旋转分母，再任意加深细层，以此推出矛盾。入口为 TurnSeries.not_summable 与 TurnSeries.criterion。

[GuardRunShell](GuardRunShell.lean) 对平方根下界保留可变终点名单。[GuardRunSeries](GuardRunSeries.lean) 给出逐层损失界和级数传递，[GuardRunDeep](GuardRunDeep.lean) 使用 TurnSeries.not_summable 消除额外的不可和前提。

[OrbitBirthSeries](OrbitBirthSeries.lean) 与 [OrbitBirthPeaks](OrbitBirthPeaks.lean) 给出分方向的不可和性与任意大倍数的子列下界。[GuardRunIsland](GuardRunIsland.lean) 在三连点上同时剔除短分段路径。三者通过 scripts/verify.sh 在 TurnSeries 与 GuardRunDeep 之后编译。

## 三点联合条件

从 [IslandJoint](IslandJoint.lean) 可以回溯三条证明链。外臂分离使用 [IslandClean](IslandClean.lean)、[IslandWindow](IslandWindow.lean) 和 [IslandTripleSeries](IslandTripleSeries.lean)。三点路径限制使用 [IslandFilter](IslandFilter.lean)、[GuardRunStack](GuardRunStack.lean) 和 [GuardRunPrefix](GuardRunPrefix.lean)。两边大差由 [IslandEscape](IslandEscape.lean) 定义小差费用，仍有可和性前提。[IslandFinite.sufficient](IslandFinite.lean) 提供另一个不含无限轨道谓词的充分条件。具体量词与缺口见[进度说明](../docs/overview/STATUS.md)。

[ActiveSeries.shiftedFixed](ActiveSeries.lean) 经 [IslandFixed](IslandFixed.lean) 和 [IslandDiagonal](IslandDiagonal.lean) 接入 [IslandGrowing.uniform](IslandGrowing.lean)，提供无需另设可和性假设的增长阈值。[GuardArmWalk](GuardArmWalk.lean) 给出三臂联合指数权重的一步不等式。若 Mathlib 缓存缺少 Analysis.SpecialFunctions.Trigonometric.Series，验证脚本使用与丢番图逼近模块相同的离线补编流程。

[IslandPower.deep](IslandPower.lean) 直接调用 [ActivePower.shiftedPower](ActivePower.lean)、[IslandJoint.wide](IslandJoint.lean) 和 [GuardArmRange.transfer](GuardArmRange.lean)。在 9b < a 下无须另设可和性前提。IslandPower.peaks 则对有限计数给出同层、任意时钟深度的必要下界。两者统计对象不同，有限计数只要求两侧分别在给定深度内不相遇且奇步差大。

[GuardArmNine.control](GuardArmNine.lean) 是无反例假设的对照。它与 [IslandPower.deep](IslandPower.lean) 共享诸多算术筛选。区别在于对照点没有中心与两侧收敛性不同的保证。文件名中的 Nine 表示第九步时已经合流，没有指定首次合流时刻。

## 十步联合判据与时钟判据

[TenJoint](TenJoint.lean) 依赖 [IslandTenDeep](IslandTenDeep.lean) 与 [ActiveJoin](ActiveJoin.lean)，使用通过 37 条局部证书得到的十步外臂分离和四分之一次幂以下的阈值。[EightControl](EightControl.lean) 保留了八步合流族的正向奇步差和条件性时钟下界，供对照使用。[DriftCriterion](DriftCriterion.lean) 和 [GuardArmLayers](GuardArmLayers.lean) 分别使用分层时钟和共同观察时钟。详细量词见[进度说明](../docs/overview/STATUS.md)。

[ClockSeparation](ClockSeparation.lean) 联合了 [ClockProfile](ClockProfile.lean) 和 [ClockBox](ClockBox.lean)。真实异色点和八步合流对照点的出现频率结果用同一个函数 C(h)，参见[最新进度](../docs/overview/STATUS.md)。

核心 scripts/verify.sh 也检查本目录的 originals.sha256。scripts/audit_index.py 要求每个外部 Lean 文件在验证脚本中恰好出现一次，并检查单行直接导入的本地外部模块已经在前面生成对应的 olean。静态检查不能代替实际执行外部验证脚本。

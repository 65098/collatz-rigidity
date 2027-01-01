# 定义一致性审计

2026-12-28。范围为统一工程中轨道、时钟、首次事件、安全证书与覆盖的关键定义，以及这些定义在 Proofs 中的主要接口。按源码核对，另做有限求值。不修改定义，不引入新的等价公理。

**结论**　所查接口中未发现把两种步长错接到同一证明的实例。首要风险是多个参数同为 Nat，次序颠倒仍可编译。下列不同的首次条件、覆盖条件及时间口径应保留各自名称，不能仅因名称近似而互换。

后续复审已核对 [ClockSafety 的全称桥梁和新增定义](#复审已接通的时钟和安全谓词)。初审的 832 组求值仅作回归样本。

## 映射与时钟

| 位置 | 参数与含义 | 接口限制 |
|---|---|---|
| [TripleRigidity](../../Snapshot/TripleRigidity.lean) 的 TriplePath.C、orbit x t | 普通步，奇数到 3x+1。OrdinaryFirst.O、FirstJoin.step、CutWitness.C 采用相同分支 | TriplePath.joins 允许双方使用不同时刻。CutWitness.Path 还容许指定边，不等同于普通轨道 |
| [CrossScale](../../Snapshot/CrossScale.lean) 的 T、run x d 和 [Clock24](../../Snapshot/Clock24.lean) 的 odds x d | 快捷步，奇数到 (3x+1)/2。计入时刻 0 至 d−1 的奇输入，不计终点 | Clock24.shifted 和 ChargeLanding.splitOdds 分别给出轨道与计数的拼接式 |
| [ScaleVariance](../../Snapshot/ScaleVariance.lean) 的 run d x、odds d x 和 [OverlapShift](../../Snapshot/OverlapShift.lean) 的 run d x、cnt d x | 同样的快捷步，**深度在前**，递归先推进起点 | 与 CrossScale 的参数次序相反。将 ScaleVariance.run 1 3 原样改名为 CrossScale.run 1 3 会让 5 变成 2 |
| ProgressionCuts.run T x d、BoundedBasin.run T x d、EntropyCut.path U x d | 接受任意映射。BandPair.T 采用快捷步 | EntropyCut.Sync 使用传入映射的同一时刻。不能直接读成固定的快捷步时钟或奇步时钟 |
| [WordClock](../../Proofs/WordClock.lean) 的 Words、Sources | 正时间由奇起点出发，允许偶切点。时间 0 只允许空词且起点等于终点，可为偶数 | 正指数词末段可只完成部分除二。不能据此把每个指数都解释为最大二进赋值。LandingLift.U 和 LowTransfer.U 也不是这样的加速映射 |

[Bridge](../../Proofs/Bridge.lean) 的 ordinary_iff_shortcut 接通两种到达 1 的谓词，gates_iff_pairs 接通整体判据。普通步与快捷步的时刻或峰值不由该等价式保留。普通轨道从 3 一步到 10，快捷轨道从 3 一步到 5。普通、快捷两个整体猜想都限制到正起点，不能删去这个条件。

## 首次事件与同步

- LandingLift.First M x i b 要求首次到达不大于 M 的值 b，允许 i=0。SiblingFlow.Hits 只是存在到访，FirstJoin.LandsAfterStart 指定正时间。OrdinaryFirst.same 连接普通步与快捷步在门槛 8 的首次落点，没有断言两边耗时相同。
- CutCollision.Fresh B x y 是高于 B 的门槛都不再共享首落点。GateTest.Live B 指存在这样的起点对。FirstClock.Fresh x b s t 要求此前所有同一时刻均未相遇，并在 t 满足指定奇步差。FirstJoin.FirstContact 甚至排除源轨道更早与主线任意位置相交。三种“首次”量词不同。
- EqWord d x y 同时要求相同终点与相同奇输入数。ClockLift.Hit x s b 允许存在某时刻，且主线多 s 个奇输入。ClockLift.seed 使用提升后的起点和存在量词。FirstClock.translate 保留首次时刻要求平移量严格小于该时刻。
- 快捷步中 1 和 4 一步都到 2，奇输入数分别为 1 和 0。一般区间不能省去计数。ShellBridge 的 WordClasses.shellEq 在两个起点都位于同一标准壳层 [2^d,2^(d+1)) 且正好走 d 步时，才给出省去计数的依据。

## 高度、覆盖与剩余量

- HeightGain.Safe H x 要求存在到达 1 的有限段，含两端且全段不超过 H。WordCover.Low H d x 只约束指定前缀。WordCover.split 在 H≥2 时将 Covered 拆成 Access 和终点 Safe。延续到 1 之后仍需 H≥2，因为下一步到 2。
- FoldShell.miss H x 是缺少限高证书的指示数，FoldShell.live x 是永不到达 1 的指示数，两者都不可直接当作可执行分类器。live 包含进入非平凡周期的情形。GateTest.Live 是不同的门槛谓词。
- WordCover.Covered 要求指定候选池中有安全起点满足 EqWord。OptimalShell.Won N d x 的候选池是闭区间 [N,2N]，允许两个时钟不同，限制的是 x 一侧的合流时刻。MultiCover.rem N d N N 的候选池为 [N,2N)，tail 按起点计缺乏安全证书的终点。OptimalShell.count 和 WordClasses.exactGap 给出二者的对应与差额，要求 N>0。
- 可直接核对 N=2、d=3、x=3。轨道 3→5→8→4 在高度 4 下越界，终点 4 安全，因此 Won 成立。候选 2、4 的三步终点分别为 1、2，3 自身越界。即便增加右端 4，也没有同一时刻的安全匹配。
- WordClasses.stabilizes 固定 N 后才存在稳定深度 D。没有得到统一 D，也没有给出随 N 增长的速率。WordClasses.energy 汇总等价类质量平方，TernaryEnergy.E 汇总输入表的平方，两者使用的索引和归一化不同。

## 初审记录（保留有限求值历史）

在工程目录用 Lean 4.19.0 的 lake env lean --stdin 导入统一入口，下列求值返回 true。覆盖 64 个起点、13 个时长的有限样本，不能代替全称桥梁定理。

```lean
import CollatzResearch
#eval ((List.range 64).all fun x => (List.range 13).all fun d =>
  CrossScale.run x d == ScaleVariance.run d x && CrossScale.run x d == OverlapShift.run d x &&
  Clock24.odds x d == ScaleVariance.odds d x && Clock24.odds x d == OverlapShift.cnt d x &&
  TriplePath.orbit x d == OrdinaryFirst.path x d && CrossScale.run x d == ProgressionCuts.run BandPair.T x d)
```

## 复审已接通的时钟和安全谓词

通过 `import Proofs.ClockSafety` 和 Lean 的 `#check` 核对了 [ClockSafety](../../Proofs/ClockSafety.lean) 中四条定理的实际签名。以下前两条已覆盖所有自然数起点 x 和深度 d，包括零。

| 定理（命名空间 CollatzResearch） | 适用范围 |
|---|---|
| phaseClock | [PhaseTransfer](../../Snapshot/PhaseTransfer.lean) 的 run x d 和 count x d 分别等于 CrossScale.run x d 和 Clock24.odds x d。floorSeen x d 另取时刻 0 到 d 的最小值，包含终点，未列入这条等式 |
| reversedClock | ScaleVariance.run d x 与 OverlapShift.run d x 都等于 CrossScale.run x d。ScaleVariance.odds d x 与 OverlapShift.cnt d x 都等于 Clock24.odds x d。调用时仍须交换参数位置 |
| coveredConverges | 任意候选谓词 S 下，WordCover.Covered S H d x 蕴含 GateTest.Converges x。没有要求 x 自己满足 S，也没有要求 H≥2 |
| coveredSafe | 已有覆盖且 H≥2 时，HeightGain.Safe H x 与 WordCover.Low H d x 等价。转移限高证书仍要检查 x 自己的前缀 |

例如取 S 只包含 2，H=3，d=4。起点 3 的轨道为 3→5→8→4→2，起点 2 的轨道为 2→1→2→1→2。两条路径终点相同，奇输入都为 2 次，起点 2 有安全证书。起点 3 已覆盖且会到达 1，但在第一步越界，不能得到高度 3 的安全证书。

初审求值中另外两组比较涉及 OrdinaryFirst.path 与 TriplePath.orbit，以及对 BandPair.T 特化的 ProgressionCuts.run 与 CrossScale.run。ClockSafety 的四条定理不涉及这两组，不能将上述初审样本全部标成由 ClockSafety 证明。

## 复审新增同名和近名定义

- [CoverBudget.Early a y](../../Snapshot/CoverBudget.lean) 对每个 1≤i≤a 要求 3·3^odds(y,i) ≤ 2·2^i，a=0 时无条件成立。CoverBudget.Late a d y 检查 a<i≤d 的反向严格不等式，两者可同时成立。这里的 a 是时间上限。
- [PortalUnion.Early x a p b](../../Snapshot/PortalUnion.lean) 要求 3 不整除 b，存在 s、t、i，满足 i≤p、i<t、run b i=a 和 FirstClock.Fresh x b s t。这里 a 是访问的值，p 只约束访问时刻 i，首次等时合流 t 允许晚于 p。SomeEarly 对 a<R 取存在量词。lock 和 unionBound 另需主线无重复。whole 传递的是 Via，不能省去 Early 对新起点的模 3 限制。
- [JointEntry.EndKey x y d t](../../Snapshot/JointEntry.lean) 对比 y 的 d+t 步和 x 的 t 步。split 将其改写成切点 run y d 处、奇步差为 odds y d 的 AtTime。increment 处理首次增量。WordClasses.key d y 则只是单个起点在固定深度的二元组，两者的时间轴不同。
- [PortalCount.cnt Y t a](../../Snapshot/PortalCount.lean) 对 0≤x<Y 中模 3 非零且 t 步到 a 的起点计数。OverlapShift.cnt d x 是单条轨道上的奇步次数。PortalCount.visit 固定 s 和 t，计符合条件的起点，每个起点最多一次。[PortalMass.outlet](../../Snapshot/PortalMass.lean) 还需固定奇步数 s、终点上界和长度为 2^d 的起点区间，不能把它当作全部层的和。
- [PortalWeights.w](../../Snapshot/PortalWeights.lean) 是由模 243 的表提取的权重，ResidueBudget.w 依参数为 0、1 或其余取不同常数。HeightPool.weight z lo k 是按高度筛选后的累计量，WordClasses.weight b B w 则在区间 [b,b+B) 上求和。HubVariance.energy x y 是两数差的平方，与类质量平方和及周期表平方和均有区别。
- [CrossBound](../../Proofs/CrossBound.lean) 中 coverDrop 对未覆盖权重作自然数减法。dropExact 在 d≤t 时给出不截断的计数含义。crossLower 还要求区间内所有安全起点的权重严格为正，crossUpper 没有此要求。[PositiveEnergy](../../Proofs/PositiveEnergy.lean) 的 PositiveTables 要求的是公共比例 C>0，与逐点权重为正是不同前提。

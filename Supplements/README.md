# 证明路径与数学验收

[主线入口](MainRoute.lean) 证明 `MainRoute.fromBound : CollatzGoal.FinalBound → MainRoute.Target`。普通轨道的起点为任意正整数，允许零步到达 1。先由 [FinalGoal](../External/FinalGoal.lean) 的条件定理得到快捷步收敛，再逐点使用 [Bridge](../Proofs/Bridge.lean) 转换。入口另用展开后的类型锁定量词次序和指数。

统一界要求先固定一个自然数 C，随后对任意 H 找到 T ≥ H 和 L，使计量值至多为 C·2^(T+1)。给每个 T 单独选 C 不够。由全收敛反推界再调用本入口只能回到假设。工程接受等价判据及各有条件推论，保留统一界为开放问题。

## 逐项处置

| 记录组 | 数量 | 对照重点 |
| --- | ---: | --- |
| [核心与论文](review/core-paper.tsv) | 46 | 普通步与快捷步、起点、深度、实数截断、三阶与一般阶 |
| [A 与 B](review/AB.tsv) | 217 | 前缀、余类、计量、抽取与极限 |
| [C 及交叉复核](review/C.tsv) | 152 | 双臂、首落、权重、有限段及熵界 |

表内保留原记录和本次处置。行号、工作笔记名和日志名沿用本地审稿档案，部分原稿未随仓库分发。源码路径从仓库根目录起算，补证模块名从本目录起算。同一问题可能涉及多项记录，数量不代表独立错误数。

- [CoreIntent](CoreIntent.lean) 纳入全偶输入并给出零深度反例。[CoreAccept](CoreAccept.lean) 给出同一失败样本的首次边界见证，并证明论文子节点的严格不等式。[PaperSizeReal](PaperSizeReal.lean) 处理实数截断。一般阶与可数应用仍按 [论文](../PaperI/main.tex) 所述保留为纸笔范围。
- A390 的 [central](LeftResidue.lean) 保留 [原文](../docs/clocks/CLOCK_RESIDUES.md) 的中央质量下界与模数预算，证明余类覆盖和删去小名单后的质量。A1219 的 [sharp](LeftLog.lean) 将奇数集合与两倍像不交合并，在原森林常数下恢复 1/ln 2 因子。
- C264 的 [RightWeight](RightWeight.lean) 只对所用一层要求位宽。C1036 的 [few](RightSpine.lean) 对正起点及全轨单射给出精确二元熵指数和平方根节约。[FiniteSpine.step](FiniteSpine.lean) 对 C2388 只用段内单射，多计至多 h 个尾项。两项的单射范围不能互换。
- C4239 的 [impossible](RightVacuity.lean) 证明 ⌊(n+1)⁶/10⌋ = 40000j+1 无解。原条件命题不能用来提供实例。[many](UniformLanding.lean) 改用实际左臂首落，在每个 n ≥ 2^128 的壳内给出非空族及筛除证明。没有声称右臂同时首落。
- [RightShift](RightShift.lean) 处理固定平移上限。变化上限、联合容量的最终上界和统一残余界仍须各自的独立论证。不得将收敛推得的必要条件作为无条件输入。

## 复验

日常入口为根目录下的 `bash verify_path.sh`，详见[对象恢复与校验](../docs/verification.md)。以下命令面向已单独准备环境的维护者。

在根目录使用锁定的 Lean 4.30.0-rc2，准备好 External 依赖对象和与 PaperI/sources.sha256 相符的论文构建，然后执行

```sh
python3 scripts/verify_supplements.py
```

可用 DENSITY_WORK 指向已有外部工作目录的绝对路径，ACCEPT_PAPER 指向已有论文对象目录，ACCEPT_JOBS 设置并行数。脚本依导入关系构建所需核心模块，在空目录编译本地补证，并合并导入检查全部补证定理的传递公理。只允许 propext、Classical.choice、Quot.sound。外部对象按已有构建引用。External 与 Snapshot 中 FloorLadder 和 ResidueBudget 同名且内容不同，此路径使用 External 版本。原始依赖的完整来源核验另由 scripts/check_unified.py 执行。

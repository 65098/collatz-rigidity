# 研究说明与 Lean 声明对照

[研究目录](../README.md) · [成果表](../../RESULTS.md) · [复核问题](../review.md) · [复现指南](../../VERIFY.md)

本次抽查覆盖两篇论文的主要声明、收敛判据和读者复核入口。核对对象是原稿第 7 节、说明页、定义、定理类型及验证脚本。这里不对全部历史笔记、外部预编译对象的源码一致性、原创性或同行评审状态作保证。

## 第一篇

- [原稿](../../PaperI/main.tex)中的实数截断可向下取整。对照 [PaperTernary.band 与 bandBound](../../PaperI/lean/PaperTernary.lean)，每个来源各自存在一个深度见证，来源须为奇数且不被三整除，两个高度条件均为严格不等式。第二个条件含最低深度因子 $2^b$。
- [PaperNonunit.counterexample](../../PaperI/lean/PaperNonunit.lean) 取 $n\ge10^7$，允许深度零至三，第一条高度条件甚至采用更强的系数 8。反例针对放宽来源限制后的乘积唯一性，与轨道是否收敛无关。
- [PaperEnergy.exact_formula](../../PaperI/lean/PaperEnergy.lean) 的输入是满足 Sidon 条件的有限集合。[PaperScale.energy](../../PaperI/lean/PaperScale.lean) 另有尺度条件，给出三重乘积能量上界。一般阶、渐近推论和可数加权应用的范围以[论文说明](../../PaperI/README.md)为准。

## 第二篇

[第 4 节声明对照](../low-bits.md) 区分正文的固定模数极限定律与形式化采用的单侧上界，并追踪加二、除三两类缺口的不同证明路径。

| 核查对象 | 证据与边界 |
| --- | --- |
| 来源和权重 | [tree](../../PaperII/lean/Q1Clock.lean) 对起点去重，[shell](../../PaperII/lean/Q1LowTransfer.lean) 选取目标，[highWindow](../../PaperII/lean/HighTarget.lean) 固定截断。[Window.err](../../PaperII/lean/Q1Weighted.lean) 使用原树大小加权。 |
| 任意阶 | [actual_orders](../../PaperII/lean/ActualOrders.lean) 只要求 [Tall](../../PaperII/lean/HighTarget.lean)。充分晚时，每个目标在同一个[大素因子保留集](../../PaperII/lean/Q1PrimeRank.lean)上满足[多重集乘积判别](../../PaperII/lean/AllProducts.lean)。[截断](../../PaperII/lean/SieveRank.lean)随深度变化。删去比例只保证加权平均趋零。 |
| 子集乘积 | [ActualSet.products](../../PaperII/lean/ActualSet.lean) 对幂集取乘积的像，包含空积。[actual_bits](../../PaperII/lean/WeightedBits.lean) 另需 breakCost 和 holeCost 趋零。[combine](../../PaperII/lean/AssemblyJoint.lean) 与 [wide_inverse_tree](../../PaperII/lean/WideInverseTree.lean) 在 Tall 和 [Wide](../../PaperII/lean/TopLimit.lean) 下补足这些条件。 |
| 联合结论 | [Conclusions](../../PaperII/lean/AssemblyJoint.lean) 包含秩和子集乘积的加权极限。[wide_inverse_tree](../../PaperII/lean/WideInverseTree.lean) 另含核数比例极限及[总误差](../../PaperII/lean/SameSet.lean)的尾界。square_height 特化的是 Conclusions 部分。[平均纤维推论](../../PaperII/lean/PaperIICorollaries.lean) 讨论每个不同乘积平均对应的子集数取对数后再按来源数归一化。 |

## 收敛与验证边界

[MainRoute.fromBound](../../Supplements/MainRoute.lean) 以 [CollatzGoal.FinalBound](../../External/FinalGoal.lean) 为输入。常数在全部时间下界之前选定。反向蕴涵以收敛为前提，无法独立提供此常数。两篇论文均未给出这个输入。

[验证入口](../../verify_path.sh) 设置 `PAPER_USE_BRIDGE=1`。[第一篇编译脚本](../../PaperI/verify.py) 在此模式下复用五个 TreeSidon 对象，审计仍包含这些前置声明。核对[依赖图](../graphs/README.md)和公理依赖后，仍须阅读数学类型，特别是前提的可满足性及统计量的分母。

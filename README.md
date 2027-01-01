# Collatz Conjecture · 考拉兹猜想研究与 Lean 4 形式化

[![Proof paths](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)
[![Lean 4.30.0-rc2](https://img.shields.io/badge/Lean-4.30.0--rc2-315b7a)](lean-toolchain)

本项目用 Lean 4 研究考拉兹猜想（3n+1 问题），涵盖轨道收敛判据、反例集合的密度估计、逆树结构和乘法组合数学。[第一篇论文](PaperI/main.pdf) 研究同终点逆树中的乘积唯一性，[第二篇论文](PaperII/main.pdf) 研究乘法秩与不同子集乘积数量的渐近增长。

**考拉兹猜想仍未解决。** 这里的收敛主线证明了条件推论，统一上界仍是开放输入。

*Lean 4 research on the Collatz conjecture (3n+1), including convergence criteria, density estimates, preimage trees and multiplicative combinatorics. The project does not prove the conjecture.* [English guide](docs/README.en.md)

[English research overview](docs/research.md) · [Proof graphs](docs/graphs/README.md) · [Review guide](docs/review.md)

[研究文档](docs/README.md) · [第一篇论文](PaperI/README.md) · [第二篇论文](PaperII/README.md) · [数学复核](Supplements/README.md) · [复现指南](docs/verification.md) · [参与贡献](CONTRIBUTING.md)

## 第二篇论文 · 2027 年 1 月 1 日

**Zhao Lianghuai** · [The asymptotic multiplicative structure of Collatz preimage trees](PaperII/main.pdf) · [LaTeX](PaperII/main.tex) · [Lean 证明](PaperII/README.md)

允许起点含有因子 3 后，反像树中还保留多少乘法独立性？论文按起点与终点组成的有序对均匀抽样。在文中规定的高度条件下，若深度带宽也趋于无穷，乘法秩与起点数之比以平均绝对误差收敛到 **2/3**。论文还给出了不同子集乘积数的对数增长率。

## 第一篇论文与收敛判据

| 问题 | 结论及边界 | Lean 入口 |
| --- | --- | --- |
| 两个起点的乘积能确定因子吗？ | 定理 1.1 的高度和深度限制下，与 6 互素的起点对只差排列。允许不同深度。 | [PaperTernary](PaperI/lean/PaperTernary.lean) |
| 能删掉与 3 互素的要求吗？ | 对每个整数 n ≥ 10⁷，终点 54n+47 给出非平凡乘积碰撞。 | [PaperNonunit.counterexample](PaperI/lean/PaperNonunit.lean) |
| 三个因子的碰撞有多少？ | 在推论 5.3 指定的尺度上，任意子集满足 $E_3(U) \le 6\cdot14^3 \lvert U\rvert^3$。 | [PaperScale.energy](PaperI/lean/PaperScale.lean) |
| 怎样从窗口估计得到普通步收敛？ | 先固定一个预算 C，要求任意晚都存在满足该预算的窗口。这个量词次序不能交换。 | [FinalBound](External/FinalGoal.lean) → [MainRoute.fromBound](Supplements/MainRoute.lean) |

第一篇论文第 7 节列出 Lean 对应项。一般高阶论证、渐近推论和可数集应用保留为纸笔证明。

## 在本地验证

单独验证论文可使用 `lake build PaperI` 或 `lake build PaperII`。两者均检查[定理依赖图](docs/graphs/README.md)。

在 Linux x86-64 上安装 elan、Python 3.11+、Git、curl、flock 和 zstd。在仓库根目录运行

```bash
bash verify_path.sh
```

首次运行会下载固定版本的依赖对象。脚本构建证明所用的核心模块、论文模块及补证，核对源码清单和公理依赖。Actions 运行同一入口。外部 Lean 对象按哈希复用，验证的信任边界见[复现指南](docs/verification.md)。

## 仓库地图

| 目录 | 内容 |
| --- | --- |
| [docs](docs/README.md) | 按主题查找研究笔记、审计记录和版本历史 |
| [PaperI](PaperI/README.md) · [PaperII](PaperII/README.md) | 论文原文、定理对照与 Lean 证明 |
| [Proofs](Proofs) · [Snapshot](Snapshot) | 核心证明和固定的研究快照 |
| [Supplements](Supplements/README.md) | 证明路径入口、补证、反例及复核表 |
| [External](External/README.md) · [ThirdParty](ThirdParty/Mazur/README.md) | 外部接口、依赖来源和授权记录 |
| [experiments](experiments/README.md) · [scripts](scripts/README.md) | 有限计算实验与工程维护工具 |
| [evidence](evidence) | 迁移及本地验收记录 |

## 如何审查一个结论

以壳高度为例，旧命题要求 $\lfloor(n+1)^6/10\rfloor=40000j+1$。[模运算证明](Supplements/RightVacuity.lean) 表明这样的整数不存在。[首落点构造](Supplements/UniformLanding.lean) 改为在实际壳层给出非空左臂族，结论只涉及左臂。这个例子说明了为什么还要单独审查定理的前提。

- [逐项复核与补证](Supplements/README.md) 记录原命题、处置和条件边界。
- [研究路线](docs/overview/RESEARCH_GUIDE.md) 与 [定理索引](docs/overview/STATUS.md) 适合查找其他判据及开放估计。
- [模块目录](docs/overview/MODULES.md) 和 [版本迁移记录](docs/history/MIGRATION.md) 保留历史背景。旧记录的计数按当时版本理解。
- [版本记录](docs/releases.md) 列出可复现的发布基线。
- [贡献指南](CONTRIBUTING.md) 说明如何报告数学问题和提交证明。

## Licensing

- **自有代码 / Original code** — [MIT](LICENSE) covers our original Lean files, scripts and verification tools, including the code in PaperI.
- **论文 / Paper I** — [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the manuscript in [PDF](PaperI/main.pdf) and [LaTeX](PaperI/main.tex). 请署名 65098、注明来源和许可，并说明改动。Give credit to 65098, link to the [source](https://github.com/65098/collatz-conjecture/tree/main/PaperI) and license, and indicate changes. [Legal text](PaperI/CC-BY-4.0.md).
- **第二篇论文 / Paper II** — [稿件与署名](PaperII/README.md)。第一篇论文的 CC BY 4.0 授权仅适用于第一篇。
- **第三方材料 / Third-party material** — 原许可及署名继续适用。Third-party terms and notices remain in force, including Apache-2.0 for the [four adapted Mazur modules](ThirdParty/Mazur/README.md). The MIT and CC grants above exclude third-party material.

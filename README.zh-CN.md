# 考拉兹猜想研究与 Lean 4 形式化

[English](README.md) · [成果索引](RESULTS.md) · [开放问题](OPEN_PROBLEMS.md) · [研究路线](ROADMAP.md) · [下载与复核](docs/verification.md)

[![Proof paths](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)
[![Lean 4.30.0-rc2](https://img.shields.io/badge/Lean-4.30.0--rc2-315b7a)](lean-toolchain)

**考拉兹猜想仍未解决。** 项目围绕 3n+1 映射研究两个问题。到达同一奇数终点的起点之间，能出现哪些乘法关系？怎样的估计足以推出所有正整数最终到达 1？

## 我们证明了什么

| 研究问题 | 结论及适用范围 | 阅读入口 |
| --- | --- | --- |
| 两个起点的乘积能确定因子吗？ | 在第一篇论文的高度与深度限制下，与 6 互素的起点对只差排列。允许 3 的倍数后，可以显式构造无穷多个乘积碰撞。 | [第一篇 PDF](PaperI/main.pdf) · [Lean 定理](PaperI/README.md) |
| 出现碰撞后，还保留多少乘法独立性？ | 在第二篇论文的宽深度带条件下，乘法秩与起点数之比按平均绝对误差收敛到 **2/3**。不同子集乘积数取以 2 为底的对数后，除以起点数，极限严格介于 2/3 和 1 之间。 | [第二篇 PDF](PaperII/main.pdf) · [Lean 定理](PaperII/README.md) |
| 怎样推出全体正整数收敛？ | 先固定一个预算，再要求任意晚都能找到满足预算的观察窗口。Lean 已证明这与快捷步收敛等价，并能推出普通步收敛。**预算上界仍待证明。** | [FinalBound](External/FinalGoal.lean) · [MainRoute.fromBound](Supplements/MainRoute.lean) |

**平均值怎样计算？** 第二篇论文对每个终点下的同一奇数起点只计一次，所有起终点对等权。上述极限要求满足定理 1.1 的高度设置，且 $d\to\infty$、$d/\log Y\to0$、$d-b\to\infty$。任意阶乘积判据只适用于保留的子集，无需深度带宽趋于无穷。

[成果索引](RESULTS.md) 区分形式化证明、纸笔论证和条件推论。想了解为何编译通过后还要审查前提，可看[模运算排除的旧条件](Supplements/RightVacuity.lean)及[复核记录](Supplements/README.md)。

## 在本地复核一篇论文

使用 Linux x86-64，安装 elan、Python 3.11+、Git、curl、flock 和 zstd。详见[环境准备和 ZIP 下载](docs/verification.md)。首次运行会下载指定版本的编译器和证明依赖。

任选一种方式。**下载发行包**请解压 [v0.2.2](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2)，进入含 `lean-toolchain` 的目录，跳过克隆步骤。**使用 Git** 请克隆同一标签。

```bash
git clone --depth 1 --branch v0.2.2 https://github.com/65098/collatz-conjecture.git
cd collatz-conjecture
git rev-parse HEAD
```

两种方式均在项目根目录运行

```bash
python3 scripts/check_docs.py
python3 scripts/module_atlas.py --check
lean --version
bash scripts/doctor.sh
lake build PaperII
```

第一篇用 `lake build PaperI`。两篇论文、核心模块与补证一起复核用 `bash verify_path.sh`。报告结果时请附上版本标签或提交号。较早的 v0.1.0 快照尚未包含第二篇论文。

**徽章覆盖什么？** [Proof paths](.github/workflows/lean.yml) 检查文档、两篇论文的验证目标及[定理依赖图](docs/graphs/README.md)，并运行其余核心与补证检查。流程复用按哈希锁定的外部 Lean 对象。[详细复核指南](docs/verification.md) 列出了重建范围及信任边界。

## 复用与引用

在其他 Lake 工程中使用 `import Collatz.PaperII`，请看[依赖配置指南](docs/imports.md)。核查第二篇第 4 节的低位分布与同步估计，请看[论文与 Lean 对照](docs/low-bits.md)。

[验证范围](docs/checks.md) · [模块索引](docs/atlas.md) · [下载 v0.2.2](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2) · [版本变更](CHANGELOG.md)

请分别引用[软件版本](CITATION.cff)和相应论文。[BibTeX](CITATION.bib) · [署名、AI 说明与许可范围](docs/citing.md)

## 仓库导航

- [研究导读](docs/research.md) · [如何审查定理](docs/review.md) · [文档索引](docs/README.md) · [版本历史](docs/releases.md)
- [核心证明](Proofs) · [研究快照](Snapshot) · [补证和审计](Supplements/README.md) · [外部输入](External/README.md)
- [实验](experiments/README.md) · [维护脚本](scripts/README.md) · [参与贡献](CONTRIBUTING.md)

## Licensing

- **自有代码 / Original code** — [MIT](LICENSE) covers our original Lean files, scripts and verification tools, including the code in PaperI.
- **论文 / Paper I** — [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the manuscript in [PDF](PaperI/main.pdf) and [LaTeX](PaperI/main.tex). 请署名 65098、注明来源和许可，并说明改动。Give credit to 65098, link to the [source](https://github.com/65098/collatz-conjecture/tree/main/PaperI) and license, and indicate changes. [Legal text](PaperI/CC-BY-4.0.md).
- **第二篇论文 / Paper II** — [CC BY 4.0](PaperII/LICENSE.md) covers the [PDF](PaperII/main.pdf) and [LaTeX](PaperII/main.tex). 请署名 Zhao Lianghuai、注明来源和许可，并说明改动。Credit Zhao Lianghuai, link to the source and license, and indicate changes.
- **第三方材料 / Third-party material** — 原许可及署名继续适用。Third-party terms and notices remain in force, including Apache-2.0 for the [four adapted Mazur modules](ThirdParty/Mazur/README.md). The MIT and CC grants above exclude third-party material.

# 考拉兹猜想研究与 Lean 4 形式化

[English](README.md) · [成果索引](RESULTS.md) · [开放问题](OPEN_PROBLEMS.md) · [研究路线](ROADMAP.md) · [下载与复核](docs/verification.md)

[![Proof paths](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)
[![Lean 4.30.0-rc2](https://img.shields.io/badge/Lean-4.30.0--rc2-315b7a)](lean-toolchain)

**考拉兹猜想仍未解决。** 我们从一个反证问题出发。如果有一个正整数永远到不了 1，它会在多大的范围内留下痕迹？我们用 Lean 4 研究这些痕迹在有限轨道、连通分量和同终点逆向树中的表现。

[完整研究总结](docs/contradiction-route.md) · [密度公式的推导](docs/density/NET_DENSITY.md) · [低位均匀分布补证](docs/low-bits.md)

## 从一个反例到一个有限计数问题

**起点。** 令 $E$ 为永远不到达 1 的正整数集合。若 $x$ 是反例，所有最终走到 $x$ 的正整数也都是反例。由 [Lech Mazur 的前驱正下密度定理](ThirdParty/Mazur/README.md) 和[项目中的映射转换](External/Density.lean)，只要有一个反例，$E$ 就在每个充分大的前缀中占固定正比例。这同时涵盖非平凡周期和发散轨道。

**已经证明。** [ScaleBad](External/ScaleBad.lean) 给出自然密度公式 $d(E)=2F/\log(4/3)$。这里 $F$ 是反例集合的加权净输入，即把每个点的前驱总权重减去自身权重，再对反例求和。按[规定时限](External/MinDensity.lean)未通过收敛测试的比例也趋于这个值。[有限上界](External/NetGoal.lean)逐步逼近 $F$，但我们尚未证明 $F=0$。

**一个可独立研究的目标。** 取顶点 $0,\ldots,2M-1$。偶数连到一半，奇数连到 $(3x+1)/2$，只保留两端都在图内的边。忽略方向，去掉含 0 或 1 的分量。在每个剩余分量内数模 6 余 2 的点，取最大值 $J(M)$，没有剩余分量时取零。[ScaleGoal.criterion](External/ScaleGoal.lean) 证明

$$
\text{所有正整数最终到达 1}\quad\Longleftrightarrow\quad
\liminf_{M\to\infty} J(M)/M=0.
$$

**还缺什么？** 我们需要独立证明右侧的估计。图中暂时没有连到 1 的点可能在更大的图中连回 1。另一路线研究相邻整数的轨道分歧，尝试对持续异常窗口建立统一上界。两条路线任一完成就足够。

## 为什么研究同终点逆向树？

同一个终点的所有前驱具有相同的收敛状态。我们研究这些前驱能有多少乘法关系，以及选取一批终点后，起点的低位还能否出现偏差。

| 研究问题 | 结论及适用范围 | 阅读入口 |
| --- | --- | --- |
| 两个起点的乘积能确定因子吗？ | 在第一篇论文的高度与深度限制下，与 6 互素的起点对只差排列。允许 3 的倍数后，可以显式构造无穷多个乘积碰撞。 | [第一篇 PDF](PaperI/main.pdf) · [Lean 定理](PaperI/README.md) |
| 出现碰撞后，还保留多少乘法独立性？ | 在第二篇论文的宽深度带条件下，乘法秩与起点数之比按平均绝对误差收敛到 **2/3**。不同子集乘积数取以 2 为底的对数后，除以起点数，极限严格介于 2/3 和 1 之间。 | [第二篇 PDF](PaperII/main.pdf) · [Lean 定理](PaperII/README.md) |
| 选取终点会改变起点的低位分布吗？ | 固定位数后，只要所选整树占全部起终点对的比例有固定正下界，低位就同时对所有这样的选择趋于奇剩余类上的均匀分布。 | [uniform_selected](PaperII/lean/LowBitUniform.lean) · [误差界](docs/low-bits.md) |
| 怎样推出全体正整数收敛？ | 先固定一个预算，再要求任意晚都能找到满足预算的观察窗口。Lean 已证明这与快捷步收敛等价，并能推出普通步收敛。**预算上界仍待证明。** | [FinalBound](External/FinalGoal.lean) · [MainRoute.fromBound](Supplements/MainRoute.lean) |

**平均值怎样计算？** 第二篇论文对每个终点下的同一奇数起点只计一次，所有起终点对等权。乘法秩和子集乘积数的极限要求满足定理 1.1 的高度设置，且 $d\to\infty$、$d/\log Y\to0$、$d-b\to\infty$。任意阶乘积判据只适用于保留的子集，无需深度带宽趋于无穷。

低位定理保留高度假设，无需带宽增长。**与反证法的距离**在于，反例在整数中占正比例，尚不能保证它们在这些起终点对中也占正比例。即便占比足够大，还要解释反例为什么无法满足低位均匀性。

[成果索引](RESULTS.md) 区分形式化证明、纸笔论证和条件推论。想了解为何编译通过后还要审查前提，可看[模运算排除的旧条件](Supplements/RightVacuity.lean)及[复核记录](Supplements/README.md)。

## 在本地复核一篇论文

使用 Linux x86-64，安装 elan、Python 3.11+、Git、curl、flock 和 zstd。详见[环境准备和 ZIP 下载](docs/verification.md)。首次运行会下载指定版本的编译器和证明依赖。

**复核本次补证请使用 `main`**，或下载 [main 源码 ZIP](https://github.com/65098/collatz-conjecture/archive/refs/heads/main.zip)。[v0.2.2](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2) 可用于复现旧结果，未包含本次低位均匀分布补证。

```bash
git clone --depth 1 --branch main https://github.com/65098/collatz-conjecture.git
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

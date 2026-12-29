# Collatz Research · 考拉兹猜想形式化研究

**尚未证明考拉兹猜想。** 本工程包含有限算术证明、密度定理与等价判据。This project does not prove the Collatz conjecture.

## Paper I · 第一篇论文

[![Paper I Lean proofs](https://github.com/65098/collatz-rigidity/actions/workflows/paper-i.yml/badge.svg?branch=main)](https://github.com/65098/collatz-rigidity/actions/workflows/paper-i.yml)

**Multiplicative rigidity in Collatz preimage trees with a common target**

[PDF](PaperI/main.pdf) · [LaTeX](PaperI/main.tex) · [Lean proofs](PaperI/lean) · [Verification guide](PaperI/README.md)

We prove a multiplicative Sidon property for sources coprime to six under explicit height and depth bounds. An infinite family of collisions shows what can fail when multiples of three are admitted. Section 7 lists the formalized results. The general higher-order argument is a mathematical proof only.

The default Lean workflow checks the core. [Full Lean verification](https://github.com/65098/collatz-rigidity/actions/workflows/full.yml) rebuilds the core, External and Paper I and runs semantic audits. The independent Paper I badge covers the Lean results listed in Section 7. It makes no claim about the remaining mathematical arguments.

论文徽章仅涵盖第 7 节列明的 Lean 结果。两项工作流均可在 Actions 页面手动触发。

## 候选原创结果与研究状态 · Research status

**整个 Lean 工程尚未经过系统、严格的数学整理和独立逐条复核。** 编译通过说明 Lean 接受了相应定义和假设下的证明。定义是否忠实表达研究问题、前提能否同时成立、条件结论能否用于真实轨道，仍需逐项审查。等价判据本身不证明猜想。

**The Lean collection still needs systematic mathematical organization and independent review.** A successful check verifies a statement as encoded. Definitions, compatibility of hypotheses and applicability to actual trajectories still need scrutiny across the project. An equivalence alone does not establish convergence.

以下是我们认为可能具有原创性的具体结果，未确认学术优先权。下列反例只针对乘法唯一性的推广。详见论文第 1、4、5、7 节及相关工作比较。

These are candidates for original contributions. Priority remains unconfirmed. The counterexamples concern product uniqueness only.

1. **共同终点的三进增强 · Ternary gain.** 在论文定理 1.1 的高度和深度条件下，与 6 互素的不同分支、不同深度的起点满足乘法唯一性。For such sources, a product determines its two factors up to order. Ternary divisibility improves the second height condition by a factor of $(3/2)^d$. See [PaperTernary.bandBound](PaperI/lean/PaperTernary.lean).
2. **显式无穷反例族 · Explicit infinite family.** 允许 3 的奇倍数后，即使两个高度条件仍成立，深度不超过 3 就能出现非平凡乘积碰撞。For every integer $n ≥ 10^7$, the target $54n+47$ gives such a collision at the cutoff in Theorem 1.2. See [PaperNonunit.counterexample](PaperI/lean/PaperNonunit.lean).
3. **分深度的三阶能量界 · Cubic energy by depth bands.** 在推论 5.3 的显式尺度条件下，任意子集的三阶乘法能量满足 $E_3(U) ≤ 6·14^3 |U|^3$。The bound counts ordered equal-product triples for every subset in that range, starting at $j=4096$. See [PaperScale.energy](PaperI/lean/PaperScale.lean).

## 从三个命题读起

| 源码 | Lean 已证明 | 缺口 |
|---|---|---|
| [DensityTargets.criterion](External/DensityTargets.lean) | 正整数反例下密度为零等价于全收敛 | 证明 ZeroLower |
| [CollatzGoal.criterion](External/FinalGoal.lean) | 固定预算下任意晚都有合格窗口等价于全收敛 | 证明 FinalBound |
| [FloorRayTest.criterion](External/FloorRayTest.lean) | 逐类小预算判据等价于轨道出现重复 | 排除逃逸，另排除非平凡周期 |

前两行任选一条足够。第三行允许任意周期。

## 验证

从本目录运行。核心需要 Linux、Bash、Python 3.11+ 和 elan。

```bash
elan toolchain install leanprover/lean4:v4.19.0
bash clean_verify.sh
```

完整验证还需要 curl、tar、网络、磁盘空间及独立的 Mathlib 环境。

```bash
elan toolchain install leanprover/lean4:v4.30.0-rc2
bash verify_full.sh
python3 scripts/audit_goal_semantics.py
```

首次完整验证使用空构建目录。两个版本不能混用编译产物。仅运行 lake build 不会验证 External。详见[外部依赖和复现说明](External/README.md)。

## 导航

[数学语义审计和不可能的参数](SEMANTIC_AUDIT.md)

- [阶段总结](PAUSE_2026_12_29.md) · [发布与语义审查](RELEASE_AUDIT.md) · [定理及限制](STATUS.md)
- [模块目录](MODULES.md) · [详细研究指南](RESEARCH_GUIDE.md) · [公开研究对照](PUBLIC_COVERAGE.md)
- Snapshot 保存快照，Proofs 收录补充证明。论文笔记和数值实验不自动成为 Lean 定理。
- [第三方署名和改动说明](ThirdParty/Mazur/README.md)。

## Licensing

- **自有代码 / Original code** — [MIT](LICENSE) covers our original Lean files, scripts and verification tools, including the code in PaperI.
- **论文 / Paper I** — [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the manuscript in [PDF](PaperI/main.pdf) and [LaTeX](PaperI/main.tex). 请署名 65098、注明来源和许可，并说明改动。Give credit to 65098, link to the [source](https://github.com/65098/collatz-rigidity/tree/main/PaperI) and license, and indicate changes. [Legal text](PaperI/CC-BY-4.0.md).
- **第三方材料 / Third-party material** — 原许可及署名继续适用。Third-party terms and notices remain in force, including Apache-2.0 for the [four adapted Mazur modules](ThirdParty/Mazur/README.md). The MIT and CC grants above exclude third-party material.

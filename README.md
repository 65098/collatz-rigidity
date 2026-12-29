# Collatz Research · 考拉兹猜想形式化研究

**尚未证明考拉兹猜想。** 本工程包含有限算术证明、密度定理与等价判据。This project does not prove the Collatz conjecture.

## Paper I · 第一篇论文

**Multiplicative rigidity in Collatz preimage trees with a common target**

[PDF](PaperI/main.pdf) · [LaTeX](PaperI/main.tex) · [Lean proofs](PaperI/lean) · [Verification guide](PaperI/README.md)

We prove a multiplicative Sidon property for sources coprime to six under explicit height and depth bounds. An infinite family of collisions shows what can fail when multiples of three are admitted. Section 7 lists the formalized results. The general higher-order argument is a mathematical proof only.

The default workflow checks the core project. Run the manual workflow with the external option to include the paper proofs.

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
- [第三方署名和改动说明](ThirdParty/Mazur/README.md)。自有部分尚未指定统一开源许可证。

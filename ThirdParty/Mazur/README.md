# Mazur 形式化源码的来源与署名

Copyright 2026 Lech Mazur.

以下模块改编自 [Explicit Positive-Density Collatz Convergence in Logarithmic Time，基础包 v2.1](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/positive-density-log-time-collatz-v2.1-source.zip)。原始 Lean 文件在包内的路径及 SHA-256 见 [sources.sha256](sources.sha256)。以下改动由本工程完成。

| 本地文件 | 原始文件 | 改动 |
| --- | --- | --- |
| [FixedPascal.lean](../../External/FixedPascal.lean) | Section7PairExpectation.lean | 保留部分求和与分组引理，在配对递推中加入固定总指数条件，沿用上游 Pascal 包络和纤维质量定义。 |
| [FixedPascalSum.lean](../../External/FixedPascalSum.lean) | Section7PairExpectation.lean | 复用 FixedPascal 的系数和部分私有递推证明，对互斥的总指数条件求和后再用包络控制。 |
| [FixedPascalHold.lean](../../External/FixedPascalHold.lean) | Section7SChiActualQ.lean | 改编私有辅助引理和主定理的后半段，给出非负包络自身的上界。 |
| [FixedPascalDecay.lean](../../External/FixedPascalDecay.lean) | ExplicitCanonicalPrimitiveCoefficient.lean、ExplicitNumericalPrimitiveDecay.lean | 将系数估计和数值参数证明应用于固定总指数的比较。 |

基础包的 [LICENSE](BASELINE_LICENSE)、[NOTICE](BASELINE_NOTICE)、[RIGHTS.md](BASELINE_RIGHTS.md) 和 [license.json](BASELINE_license.json) 在本目录以 BASELINE_ 前缀保留原文。

[Positive Lower Density of Collatz Predecessors，前驱扩展 v1.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/positive-lower-density-collatz-predecessors-v1.1-source.zip) 另有独立的 [LICENSE](LICENSE)、[NOTICE](NOTICE)、[RIGHTS.md](RIGHTS.md) 和 [license.json](license.json)，本目录也保留了这四个文件的原文。两个包的 SHA-256 见 [archives.sha256](../../External/archives.sha256)。

这些授权涉及相应的形式化源码与工具。论文和图片不在授权范围内。本目录不为本工程其他文件指定许可证。

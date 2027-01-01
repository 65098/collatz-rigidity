# The asymptotic multiplicative structure of Collatz preimage trees

[English overview](../docs/research.md) · [Dependency graphs](../docs/graphs/README.md) · [Review guide](../docs/review.md) · [Setup](../VERIFY.md)

Verify this paper with `lake build PaperII` at the repository root. External objects are reused.

**Zhao Lianghuai** · 1 January 2027 · Revision 1 · 9 pages

[Read the PDF](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean) · [Manuscript checksums](manuscript.sha256)

How many independent factors remain when a Collatz preimage tree includes multiples of three? The paper samples target–source pairs uniformly, weighting each target by its number of sources. For natural-valued $Y(d),b(d)$, assume eventually $Y>1$, $b\le d$ and require $d/\log Y\to0$. Targets are coprime to six in $[Y,2Y)$. Each tree includes all positive odd sources up to $\lfloor 4^dY/3^d\rfloor$ reaching the target in $b$ through $d$ accelerated steps, counted once each.

Keep sources with a prime divisor exceeding $2^{d+2}3^{2d}$. The incidence-weighted mean fraction removed tends to zero. For every sufficiently large depth and every eligible target, two finite multisets from its retained set have equal products exactly when their multisets of cores agree and their total exponents of three agree. A core is the source with all powers of three removed.

When $d-b\to\infty$ as well, the multiplicative rank per source converges in mean absolute error to **2/3**. The base-two logarithm of the number of distinct subset products divided by the source count has [limit](../docs/research.md) $\kappa$ strictly between $2/3$ and $1$. Both limits use the original tree sizes and allow exceptional targets. These results concern inverse trees. The Collatz conjecture remains open.

## Formal statements

[Section 4 in Lean](../docs/low-bits.md) explains how the fixed odd count changes low-bit frequencies and how the two missing-neighbour estimates reach the main theorem.

| Statement | Lean entry |
| --- | --- |
| Arbitrary orders without growing width | [Assembly.actual_orders](lean/ActualOrders.lean) |
| Joint limits and the specialization of [Conclusions](lean/AssemblyJoint.lean) to $Y=2^{d^2}, b=0$ | [Assembly.wide_inverse_tree and Assembly.square_height](lean/WideInverseTree.lean) |
| Subset-product limit | [Assembly.actual_bits](lean/WeightedBits.lean) takes two error bounds. [Assembly.combine](lean/AssemblyJoint.lean) and [Assembly.wide_inverse_tree](lean/WideInverseTree.lean) supply them under the height and width assumptions. |
| Exponent bounds and fibre limits | [PaperII.exponent_bounds, fibre_limit and fibre_probability](lean/PaperIICorollaries.lean) |

The [low-bit corollary](lean/LowBitUniform.lean) adds a two-sided discrepancy bound and convergence uniform over residue tests and selections of whole trees carrying a fixed positive share of incidences for each fixed bit width. See the [sampling law](../docs/low-bits.md).

Section 7 of the manuscript explains the correspondence and differences between the proofs. From the repository root, run `bash verify_path.sh` to check [the source manifest](sources.sha256), compile the 68 Paper II modules and audit their theorem dependencies. The build reuses precompiled external dependencies. See [verification](../VERIFY.md).

The first page discloses the use of AI. The [manuscript license](LICENSE.md) covers the PDF and LaTeX under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit Zhao Lianghuai. Original Lean code and scripts use [MIT](../LICENSE).

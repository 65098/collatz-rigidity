# The asymptotic multiplicative structure of Collatz preimage trees

[English overview](../docs/research.md) · [Dependency graphs](../docs/graphs/README.md) · [Review guide](../docs/review.md)

Verify this paper with `lake build PaperII` at the repository root. External objects are reused.

**Zhao Lianghuai** · 1 January 2027 · Revision 1 · 9 pages

[Read the PDF](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean) · [Manuscript checksums](manuscript.sha256)

How many independent factors remain when a Collatz preimage tree includes multiples of three? The paper samples target–source pairs uniformly, weighting each target by its number of sources. Under the height and domain conditions of Theorem 1.1, removing a vanishing mean fraction of sources leaves a common set on which products of arbitrary finite multisets can be compared by stripping powers of three and tracking their total exponent.

When the depth band also widens, the multiplicative rank per source converges in mean absolute error to **2/3**. The paper also determines the limiting base-two logarithm of the number of distinct subset products per source. These results concern inverse trees. The Collatz conjecture remains open.

## Formal statements

| Statement | Lean entry |
| --- | --- |
| Arbitrary orders without growing width | [Assembly.actual_orders](lean/ActualOrders.lean) |
| Joint limits and the specialization Y = 2^(d²) | [Assembly.wide_inverse_tree and Assembly.square_height](lean/WideInverseTree.lean) |
| Subset products | [Assembly.actual_bits](lean/WeightedBits.lean) |
| Exponent bounds and fibre limits | [PaperII.exponent_bounds, fibre_limit and fibre_probability](lean/PaperIICorollaries.lean) |

Section 7 of the manuscript explains the correspondence and differences between the proofs. From the repository root, run `bash verify_path.sh` to check [the source manifest](sources.sha256), compile the 67 Paper II modules and audit their theorem dependencies. The build reuses precompiled external dependencies. See [verification](../docs/verification.md).

The first page discloses the use of AI. The manuscript is reproduced as supplied. The separate manuscript license for [Paper I](../PaperI/README.md) applies to Paper I only.

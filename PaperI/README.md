# Multiplicative rigidity in Collatz preimage trees with a common target

[English overview](../docs/research.md) · [Dependency graphs](../docs/graphs/README.md) · [Review guide](../docs/review.md)

65098 · 29 December 2026

[Read the PDF](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean) · [Source manifest](sources.sha256)

For positive odd sources coprime to six that reach one target in a given depth band, two [strict height inequalities](../docs/research.md) guarantee that a product determines its unordered pair of factors. Allowing multiples of three permits collisions even with both inequalities in force. These collisions concern factorization within a tree. They give no counterexample to Collatz convergence.

## Formal statements

| Question | Lean entry |
| --- | --- |
| Can the two factors come from different depths? | [PaperTernary.bandBound](lean/PaperTernary.lean) allows independent depth witnesses. |
| How many ordered quadruples give equal products? | [PaperEnergy.exact_formula](lean/PaperEnergy.lean) gives $2n^2-n$ for a Sidon set of size $n$. |
| What happens without the unit condition? | [PaperNonunit.counterexample](lean/PaperNonunit.lean) gives infinitely many targets at depth at most three. |
| How large can the tree be? | [PaperSize.size](lean/PaperSize.lean) gives at least $2^r$ sources at depth $r\le d$ for $y$ coprime to six and $64^ry\le3^rX$. |
| What is proved for triples and weights? | [PaperScale.energy](lean/PaperScale.lean) gives a cubic bound at a specific scale. [TreeSidonEnergy.bound](../External/TreeSidonEnergy.lean) is a finite weighted inequality. |

Section 7 maps the formal results to the manuscript. The general higher-order argument, asymptotic deductions and countable application have mathematical proofs only.

## Verification

Follow the [setup guide](../VERIFY.md), then run `lake build PaperI` in the repository root. The [workflow](../.github/workflows/lean.yml) compiles fourteen local modules. In this configuration [verify.py](verify.py) reuses five precompiled TreeSidon prerequisites and includes them in the audit. To typeset the manuscript separately, run `tectonic main.tex` inside `PaperI`.

## Attribution and reuse

[Multiplicative rigidity in Collatz preimage trees with a common target](https://github.com/65098/collatz-conjecture/tree/main/PaperI) © 2026 65098. The manuscript (main.tex and main.pdf) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Full terms](CC-BY-4.0.md). Credit the author, link to the source and license, and indicate changes. Original Lean code and verification scripts use the [MIT license](../LICENSE). Third-party rights are unchanged.

# Collatz Conjecture — Research and Formal Proofs in Lean 4

This project studies the Collatz conjecture (3n+1) using Lean 4. It covers convergence criteria, density estimates for hypothetical counterexamples, preimage trees and multiplicative combinatorics. **The conjecture remains open.**

- [Paper II](../PaperII/README.md) studies multiplicative rank and distinct subset products under source-weighted sampling. [PDF](../PaperII/main.pdf)
- [Paper I](../PaperI/main.pdf) gives a mixed-depth Sidon bound under height and coprimality constraints, an infinite family of collisions and a cubic energy estimate. Section 7 identifies the formalized claims. [Lean sources](../PaperI/lean)
- [MainRoute.fromBound](../Supplements/MainRoute.lean) proves that every positive integer reaches 1 under the ordinary iteration **if** [FinalBound](../External/FinalGoal.lean) holds. One budget must work for arbitrarily late windows. The reverse implication cannot supply this budget independently.
- [Review tables](../Supplements/review) record scope restrictions, counterexamples and strengthened statements. The [empty height condition](../Supplements/RightVacuity.lean) and [first landing construction](../Supplements/UniformLanding.lean) illustrate the difference between a conditional theorem and an inhabited family of examples.

[Results](../RESULTS.md) · [Open problems](../OPEN_PROBLEMS.md) · [Research overview](research.md) · [Proof diagrams](graphs/README.md) · [Review checklist](review.md)

Use `lake build PaperI` or `lake build PaperII` to check one paper. Run `bash verify_path.sh` from the root on Linux x86-64 with elan, Python 3.11+, Git, curl, flock, zstd and GNU tar. The first run downloads hash-pinned external objects. CI builds the local proof paths, checks Papers I and II, and audits the supplements. It trusts the pinned build of the imported libraries. See [research index](README.md), [verification](../VERIFY.md), [contributing](../CONTRIBUTING.md) and [code license](../LICENSE). Manuscript terms are documented separately for [Paper I](../PaperI/README.md) and [Paper II](../PaperII/README.md).

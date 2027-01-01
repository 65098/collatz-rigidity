# Independent review guide

[Setup](../VERIFY.md) · [Statement audit](audits/RESEARCH_LINKS.md) · [Research overview](research.md) · [Dependency diagrams](graphs/README.md) · [CI runs](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)

This is a reading guide for the two preimage-tree papers. Both concern products of positive odd sources with a common target. Neither resolves the Collatz conjecture.

## Reproduce one result

Use the [setup guide](../VERIFY.md). Record the release tag and archive digest for a clean extraction, or run `git rev-parse HEAD` in a clone. Include the compiler version in either case. Choose the build line for the paper under review.

```sh
lean --version
lake build PaperI
lake build PaperII
```

The two targets can also be requested together. Each performs a fresh verification of its own paper, including the graph comparison. These targets run verification jobs. For reuse in Lean, follow the [import guide](imports.md). The first invocation downloads external objects. To include the conditional convergence route and supplementary lemmas, run `bash verify_path.sh`.

| Check | Expected observation at this revision |
| --- | --- |
| Paper I | 14 local modules and 5 precompiled TreeSidon prerequisites. 275 declarations, 219 theorems. |
| Paper II | 67 local modules. 825 theorem entries including generated declarations. 1,007 distinct names across all declaration kinds in the graph. |
| Trust boundary | The local builds depend on precompiled objects from a fixed [cache commit](https://github.com/65098/collatz-conjecture/tree/841ecbc86f0f366203ebbd28662f03d78d1909f7) and checksum-pinned Mathlib files. The [restore script](../scripts/restore_objects.sh) and [object hashes](../scripts/objects.sha256) document these inputs. |
| Axioms | The audits allow only `propext`, `Classical.choice` and `Quot.sound`. They check dependencies of formal declarations. Matching a formal statement to the manuscript requires a separate reading. |

## Review questions

1. **Mixed depths.** Compare [Paper I, Theorem 1.1](../PaperI/main.pdf) and [bandBound](../PaperI/lean/PaperTernary.lean). Check the lower depth factor in the second strict inequality and how the integer cutoff relates to the real one. Compare the [counterexample](../PaperI/lean/PaperNonunit.lean) when multiples of three are admitted.
2. **Sampling.** Trace the [source sets](../PaperII/lean/Q1Clock.lean), [target shell](../PaperII/lean/Q1LowTransfer.lean), [weights](../PaperII/lean/Q1Weighted.lean) and [joint theorem](../PaperII/lean/WideInverseTree.lean). Check that incidence weighting uses the original counts, including after trimming. The conclusion on a common retained set has different quantifiers from the mean limits.
3. **Width.** Compare [actual_orders](../PaperII/lean/ActualOrders.lean) with [Conclusions](../PaperII/lean/AssemblyJoint.lean). Which limits use growing width? Try the concrete specialization in `Assembly.square_height` before changing the height scale.
4. **Subset products.** Compare the [powerset image](../PaperII/lean/ActualSet.lean) with the [multiset identity](../PaperII/lean/AllProducts.lean). Trace the two error hypotheses of [actual_bits](../PaperII/lean/WeightedBits.lean) through [combine](../PaperII/lean/AssemblyJoint.lean) and [wide_inverse_tree](../PaperII/lean/WideInverseTree.lean).

For a reproducible discrepancy, include the commit, declaration, expected statement, and smallest example or dependency path that exhibits the issue. [Project issues](https://github.com/65098/collatz-conjecture/issues)

## Provenance

[Paper I](../PaperI/main.tex) credits 65098. [Paper II](../PaperII/main.tex) credits Zhao Lianghuai and discloses OpenAI Codex involvement in the manuscript, arguments, proofs, literature search and internal checks. AI also assisted with this guide, the English overview, build integration and graph tooling. No independent peer review or Lean community endorsement is implied.

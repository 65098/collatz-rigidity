# Research roadmap

[Home](README.md) · [Results and proof status](RESULTS.md) · [Open questions](OPEN_PROBLEMS.md)

**中文导航**　先读[研究概览](docs/research.md)了解逆树，再按下表复核论文。若关注猜想本身，直接看第三条路线，或阅读[中文研究总结](docs/contradiction-route.md)。路线之间的主题关联不代表证明依赖。

## Pick a route

| Question | Start here | Next check |
| --- | --- | --- |
| Can a product identify a pair of sources? | [Paper I](PaperI/README.md) | Compare the size assumptions with the explicit collision family. |
| How much information survives in longer products? | [Paper II](PaperII/README.md) | Separate the retained-set theorem from the limits on the full tree. |
| What would imply universal convergence? | [MainRoute](Supplements/MainRoute.lean) | Trace its argument back to the open bound in [FinalGoal](External/FinalGoal.lean). |
| How can I reproduce one result? | [Verification](VERIFY.md) | Match its Lean type to the paper using the [review guide](docs/review.md) and [dependency diagrams](docs/graphs/README.md). |

## 1. Fixed targets and pair collisions

Start with the [two-source example](docs/research.md). In [bandBound](PaperI/lean/PaperTernary.lean), the depth of each factor may differ. Check the role of coprimality by reading [counterexample](PaperI/lean/PaperNonunit.lean) next. It explains the need to track powers of three.

**Next milestone.** Extend formal coverage from the [explicit cubic estimate](PaperI/lean/PaperScale.lean) to the general fixed-order energy theorem in [Paper I](PaperI/main.pdf). Record the dependence of constants on the order and the scale parameters.

## 2. Growing targets and arbitrary products

Read [the height assumptions](PaperII/lean/HighTarget.lean), then [the product relation](PaperII/lean/AllProducts.lean). The private prime of a retained core records how often that core is used. A separate valuation records the total power of three. This gives a common retained set for all product orders.

For the limiting statistics, follow [the joint statement](PaperII/lean/AssemblyJoint.lean) to [the assembled theorem](PaperII/lean/WideInverseTree.lean). Check that the tree size used for the denominator and sampling weight includes deleted sources. Finally, compare [the fibre corollary](PaperII/lean/PaperIICorollaries.lean) with sampling a subset uniformly.

**Next milestone.** Isolate the steps that use growing width or superexponential height. Try changing one assumption at a time, keeping the original weighting. See [questions 1–3](OPEN_PROBLEMS.md).

## 3. Universal convergence

The convergence work uses ordinary and shortcut orbits. The [bridge](Proofs/Bridge.lean) relates reaching one in those conventions. Three alternative routes have formal reductions.

- **Density.** Read [the external input and local conversion](External/Density.lean). A counterexample would force a positive lower density. An independent sparse sequence of endpoint omissions would exclude this.
- **Finite graphs.** [ScaleBad](External/ScaleBad.lean) identifies the limiting failure rate. [ScaleGoal](External/ScaleGoal.lean) reduces convergence to a bound on the largest count of joining vertices in one component.
- **Windows.** Inspect [the single-time test](External/GuardArmLayers.lean), [its intersection over times](External/GuardArmStrip.lean) and [the integer normalization](External/GuardArmMeter.lean). [MainRoute.fromBound](Supplements/MainRoute.lean) consumes a bound uniform in the lower time threshold.

**Next milestone.** Prove any one estimate in [questions 4–6](OPEN_PROBLEMS.md). Both papers concern the multiplicative structure of inverse trees. No implication from their results to these estimates has been established here.

### How the low-bit theorem could enter the argument

A counterexample target selects an entire tree of counterexample sources. [PaperII.LowBits.uniform_selected](PaperII/lean/LowBitUniform.lean) allows the target set to change at every depth. If these trees account for a fixed positive share of all pairs along a subsequence, every fixed low-bit test approaches the uniform odd-residue law there. Two issues remain. Can the share be bounded below in the required height regime? Would any fixed test force a bias on these trees? Positive density counts integers, whereas the theorem weights targets by tree size.

## Reviewing an extension

Write down the proposed theorem with all quantifiers. Identify the input lemmas and check whether a proposed hypothesis can actually hold. The [supplement review](Supplements/README.md) includes a [vacuous condition](Supplements/RightVacuity.lean) and a [different, inhabited first-landing statement](Supplements/UniformLanding.lean). For reporting an issue, include the Lean declaration, the intended mathematics and the precise mismatch in the [math issue template](.github/ISSUE_TEMPLATE/math.md).

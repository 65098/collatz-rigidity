# Research source atlas

[Results](../RESULTS.md) · [Source index (TSV)](modules.tsv) · [Declaration graphs](graphs/README.md) · [Review guide](review.md)

**中文导航**　从下表按问题进入源码，或在 [模块索引](modules.tsv) 中按路径、模块名、文件名前缀和笔记反向链接查找。五组同名文件中有两组会竞争相同的 Lean 模块名。复核时请记录完整路径和构建入口。

## Start from a question

| Topic | Lean entry points | Reading |
| --- | --- | --- |
| Ordinary versus shortcut iteration | [Proofs.Bridge](../Proofs/Bridge.lean) · [GateTest](../Snapshot/GateTest.lean) | [Convergence criteria](../RESULTS.md#convergence-criteria) |
| How a hypothetical counterexample affects density | [Density](../External/Density.lean) · [DensityTargets](../External/DensityTargets.lean) | [Research guide](overview/RESEARCH_GUIDE.md) · [Density comparisons](density/DENSITY_COMPARISON.md) |
| Time, words and synchronization | [Competition](../Proofs/Competition.lean) · [WordClock](../Proofs/WordClock.lean) · [StripClock](../External/StripClock.lean) | [Counting and clock conventions](counting/COMPETITION.md) · [Clock restrictions](clocks/CAP_CLOCKS.md) |
| Preimages, common targets and product collisions | [TreeSidon](../External/TreeSidon.lean) · [PaperTernary](../PaperI/lean/PaperTernary.lean) · [PaperNonunit](../PaperI/lean/PaperNonunit.lean) | [Paper I](../PaperI/README.md) · [Tree notes](trees/TREE_SIDON.md) |
| Multiplicative rank and subset products | [ActualOrders](../PaperII/lean/ActualOrders.lean) · [WideInverseTree](../PaperII/lean/WideInverseTree.lean) | [Paper II](../PaperII/README.md) · [Sampling and scope](audits/RESEARCH_LINKS.md) |
| Minima, components and flux | [FloorAtom](../External/FloorAtom.lean) · [FluxGoal](../External/FluxGoal.lean) | [Minimum records](floors/FLOOR_ATOM_CLASS.md) · [Flux estimates](counting/FLUX_BOUNDS.md) |
| What still has to be proved | [GuardArmMeter](../External/GuardArmMeter.lean) · [FinalGoal](../External/FinalGoal.lean) · [MainRoute](../Supplements/MainRoute.lean) | [Open estimates](../OPEN_PROBLEMS.md) · [Supplement reviews](../Supplements/README.md) |

## Where older work lives

- [Snapshot](../Snapshot) contains fixed sources imported by short names. [Proofs](../Proofs) contains core modules with a `Proofs.` prefix. See the [Lake configuration](../lakefile.lean) and [core declaration list](overview/MODULES.md).
- [External](../External/README.md) contains project research as well as interfaces to upstream work. The directory name alone does not establish authorship. For example, [ForestGateBase](../External/ForestGateBase.lean) derives a necessary structure under nonconvergence. The [Mazur provenance table](../ThirdParty/Mazur/README.md) identifies the adapted files.
- [Paper I](../PaperI/lean) and [Paper II](../PaperII/lean) have separate source manifests. [Supplements](../Supplements/README.md) documents the boundaries of older statements, including impossible hypotheses. Follow the [verification guide](../VERIFY.md) to reproduce a checked path.
- [Historical notes](history/NOTES.md), [migration records](history/MIGRATION.md) and [earlier audits](audits/AUDIT.md) describe particular snapshots. Consult the [current results](../RESULTS.md) before quoting a theorem.

## Five repeated filenames

All five pairs have different source text. Record the path as well as the short name when reporting issues.

| Name | Files | How to distinguish them |
| --- | --- | --- |
| FloorLadder | [External](../External/FloorLadder.lean) · [Snapshot](../Snapshot/FloorLadder.lean) | Both use `FloorLadder` |
| ResidueBudget | [External](../External/ResidueBudget.lean) · [Snapshot](../Snapshot/ResidueBudget.lean) | Both use `ResidueBudget` |
| IslandHeight | [Proofs](../Proofs/IslandHeight.lean) · [Snapshot](../Snapshot/IslandHeight.lean) | `Proofs.IslandHeight` versus `IslandHeight` |
| SummitDistinct | [Proofs](../Proofs/SummitDistinct.lean) · [Snapshot](../Snapshot/SummitDistinct.lean) | `Proofs.SummitDistinct` versus `SummitDistinct` |
| SummitTriple | [Proofs](../Proofs/SummitTriple.lean) · [Snapshot](../Snapshot/SummitTriple.lean) | `Proofs.SummitTriple` versus `SummitTriple` |

For the first two rows, the standard cached [verification script](../scripts/verify_supplements.py) looks in the bridge before the core library. It uses the External versions listed in the [bridge manifest](../scripts/bridge.sha256). The standalone Lake snapshot uses its own source roots. Avoid flattening the directories or combining object paths by hand.

## Search or regenerate the inventory

The [TSV](modules.tsv) covers tracked Lean files directly under the six research directories above. It omits build configuration, root drivers, import wrappers, examples and downloaded packages. A row describes a source, without implying that CI rebuilt it. The `family` column is a filename prefix for navigation. The `linked_from` column collects inline links from topical notes, overviews, history and audits. A dash means no such link was found. These are reading references, not proof dependencies.

Run from the source root with Python 3. A Git checkout uses tracked files, so stage new research sources and notes before regenerating. A clean archive extraction uses local files and skips build directories.

```bash
awk -F '\t' '$3 == "Forest" {print $1}' docs/modules.tsv
awk -F '\t' '$4 == "module" {print $1,$2}' docs/modules.tsv
grep 'docs/counting/COMPETITION.md' docs/modules.tsv
python3 scripts/module_atlas.py --check
```

To refresh the table run `python3 scripts/module_atlas.py`. The [generator](../scripts/module_atlas.py) also checks that each repeated filename has both paths linked above.

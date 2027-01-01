# Reading the Lean proofs

[Research overview](../research.md) · [Paper I data](PaperI.tsv) · [Paper II data](PaperII.tsv) · [Extractor](../../scripts/proof_graph.py)

Read an arrow **A → B** as “the elaborated proof term of B directly mentions theorem A.” The diagrams select milestones. Each arrow is checked against Lean. They omit other arguments, definitions and intermediate branches, so absence of an arrow makes no independence claim.

## Paper I

### Product uniqueness and its boundary

The [height and offset argument](../../PaperI/lean/PaperTernary.lean) proves a result on a depth band before taking the full range. A [separate construction](../../PaperI/lean/PaperNonunit.lean) gives two different factorizations once odd multiples of three are allowed.

```mermaid
flowchart TD
  offsets["PaperTernary.offsets"]
  pair["PaperTernary.pair"]
  cb["PaperTernary.clockBound"]
  clock["PaperTernary.clock"]
  band["PaperTernary.bandBound"]
  bound["PaperTernary.bound"]
  first["PaperNonunit.first"]
  second["PaperNonunit.second"]
  fail["PaperNonunit.failure"]
  example["PaperNonunit.counterexample"]
  offsets --> cb
  pair --> cb
  cb --> band
  clock --> band
  band --> bound
  first --> fail
  second --> fail
  fail --> example
```

### Cubic energy

[Triple uniqueness on one band](../../PaperI/lean/PaperTriple.lean) and [combining bands](../../PaperI/lean/PaperEnergyTriple.lean) meet in the [bridge](../../PaperI/lean/PaperBridge.lean). The numerical estimates enter at [the final scale](../../PaperI/lean/PaperScale.lean).

```mermaid
flowchart TD
  leaves["PaperTriple.leaves"]
  triple["PaperTriple.bound"]
  group["PaperEnergy.grouped"]
  grouped["PaperEnergy.grouped3"]
  cover["PaperEnergy.cover"]
  bands["PaperEnergy.via_bands"]
  bridge["PaperEnergy.bridge"]
  fourteen["PaperEnergy.fourteen"]
  estimates["PaperScale.estimates"]
  energy["PaperScale.energy"]
  leaves --> triple
  group --> grouped
  grouped --> cover
  cover --> bands
  bands --> bridge
  triple --> bridge
  bridge --> fourteen
  fourteen --> energy
  estimates --> energy
```

## Paper II

### The joint theorem

[Arbitrary finite multisets](../../PaperII/lean/ActualOrders.lean) already admit a comparison result without growing band width. The [joint theorem](../../PaperII/lean/WideInverseTree.lean) adds growing width. Follow the incoming edges to distinguish the mass estimate from the [assembly of estimates](../../PaperII/lean/AssemblyJoint.lean). A proof term may pass another theorem an explicit hypothesis or an intermediate estimate. The graph records constant references only.

```mermaid
flowchart TD
  retained["Assembly.retained"]
  orders["Assembly.actual_orders"]
  estimate["Assembly.estimate"]
  bits["Assembly.actual_bits"]
  top["Assembly.topZero"]
  holes["Q1Sync.holes_zero"]
  combine["Assembly.combine"]
  lower["Q1Top.lower"]
  many["Assembly.many_of_wide"]
  high["Q3Transfer.high_break"]
  same["Assembly.sameSet"]
  joint["Assembly.wide_inverse_tree"]
  square["Assembly.square_height"]
  retained --> orders
  estimate --> bits
  orders --> combine
  bits --> combine
  top --> combine
  holes --> combine
  lower --> many
  many --> joint
  high --> joint
  same --> joint
  combine --> joint
  joint --> square
```

### Section 4 · From biased words to missing neighbours

See the [comparison with the manuscript](../low-bits.md). One branch bounds missing odd neighbours. The other handles division by three using a bound on missing neighbours as an input. The joint theorem supplies the required bound. Arrows record direct proof references, so a hypothesis passed through a theorem parameter does not create an arrow to its eventual proof.

```mermaid
flowchart TD
  far["Q3Transfer.farSum"]
  deep["Q3Transfer.deepLine"]
  line["Q3Transfer.fullLine"]
  shell["Q3Transfer.shellBound"]
  cost["Q3Transfer.vanishCost"]
  breaks["Q3Transfer.breaks_zero"]
  high["Q3Transfer.high_break"]
  tree["Q1Sync.on_tree"]
  shift["Q1Sync.on_shell"]
  missing["Q1Sync.missing_zero"]
  holes["Q1Sync.holes_zero"]
  combine["Assembly.combine"]
  joint["Assembly.wide_inverse_tree"]
  far --> deep
  deep --> line
  line --> shell
  shell --> cost
  cost --> breaks
  breaks --> high
  high --> joint
  translations["Q1Sync.shift_bound"]
  row["PaperII.LowBits.row_bound"]
  discrepancy["PaperII.LowBits.discrepancy"]
  fixed["PaperII.LowBits.uniform"]
  tests["PaperII.LowBits.uniform_all_tests"]
  translations --> row
  selected["PaperII.LowBits.selected_bound"]
  families["PaperII.LowBits.uniform_selected"]
  row --> selected
  selected --> discrepancy
  selected --> families
  high --> families
  discrepancy --> fixed
  discrepancy --> tests
  high --> fixed
  high --> tests
  tree --> shift
  shift --> missing
  missing --> holes
  holes --> combine
  combine --> joint
```

### Product fibres

The [mean fibre estimate and probability limit](../../PaperII/lean/PaperIICorollaries.lean) use the joint theorem. The strict bounds on the limiting exponent follow separately from properties of the series.

```mermaid
flowchart TD
  joint["Assembly.wide_inverse_tree"]
  error["PaperII.fibreError"]
  mean["PaperII.fibre_limit"]
  prob["PaperII.fibre_probability"]
  series["Curvature.series"]
  bounds["PaperII.exponent_bounds"]
  joint --> mean
  error --> mean
  mean --> prob
  series --> bounds
```

## Reproduction and scope

Run `lake build PaperI` or `lake build PaperII` from the repository root. Each target checks its table and diagrams. To regenerate a table after an intentional change, prefix the command with `UPDATE_PROOF_GRAPHS=1` and inspect the diff.

Each row records a source path, full Lean name, declaration kind, direct references in the type and direct references in the value. References are space separated. A dash means the set is empty. To trace prerequisites, start at the desired declaration and look up each referenced name in the same table.

The tables cover the [Paper I manifest](../../PaperI/sources.sha256), including five TreeSidon prerequisites, and the [Paper II manifest](../../PaperII/sources.sha256). References outside those sets are excluded. Generated declarations are retained. When multiple modules emit the same equation theorem, the table uses the owner in the merged Lean environment. This explains why counts of unique names can differ from per-module audit totals. The axiom audit separately checks transitive dependencies.

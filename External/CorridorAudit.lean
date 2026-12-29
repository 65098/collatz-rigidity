import ForwardDensity
import PrimitiveDensity
import CorridorDensity
open Lean in
run_cmd do
  let env ← getEnv
  for name in #[`ForwardDensity.necessary, `PrimitiveDensity.persistent, `PrimitiveTail.late, `PrimitiveRoots.explicitBound, `RootLedger.lower, `RootCorridor.necessary, `RootCorridorDensity.obstruction,
      `CorridorTest.compare, `CorridorDensity.characterization] do
    let axs ← collectAxioms name
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "unexpected axioms {axs}"
  let mut todo := #[`CorridorDensity.characterization]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless [`CorridorDensity,`RootCorridorDensity,`RootLedger,`RootCorridor,`FloorRootDensity,
        `MobileLedger,`FloorRoot,`FloorTernary,`FloorBand,`FloorUnion].any (fun p => p.isPrefixOf n) do continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[`CollatzPredecessorDensity.predecessors_positive_lower_density,
      `FlowCover.hot,`MobileLedger.rootSweep,`FloorTernary.weak,`FloorUnion.image,
      `RootCorridor.entrance,`CorridorTest.compare] do
    unless seen.contains n do throwError "Missing dependency {n}"
  logInfo "Corridor dependency and axiom audit passed"

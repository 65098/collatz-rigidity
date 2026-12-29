import Density

-- Require the exact result, including the absence of an extra density hypothesis.
example (sparse : ∀ A L : ℕ, ∃ N d, L<N ∧ A*MultiCover.tail N d N N<N) :
    ∀ x, 0<x → GateTest.Converges x := CollatzDensity.convergenceFromSparse sparse

open Lean in
run_cmd do
  let env ← getEnv
  let mazur := `CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample
  let root := `CollatzDensity.convergenceFromSparse
  for n in #[mazur, `CollatzDensity.countPrefix, `CollatzDensity.density, `CollatzDensity.shellDensity, `CollatzDensity.sparse_iff_convergence, root] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem: {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axiom in {n}: {axs}"
    logInfo m!"Checked {n}: {axs}"
  let mut todo := #[root]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if !(`CollatzDensity).isPrefixOf n then continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[mazur, `CollatzResearch.convergenceFromShells, `CollatzDensity.countPrefix] do
    unless seen.contains n do throwError "Bridge does not use {n}"
  logInfo "Density bridge dependency check passed"

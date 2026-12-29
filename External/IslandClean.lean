import IslandWindow
import IslandCount

namespace IslandClean
open IslandWindow IslandRules GateTest

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ¬Summable (fun h : ℕ => (block Clean h 1 : ℝ)/2^h) :=
  transfer bad Clean (32768*288) IslandCount.bound

open Lean in
run_cmd do
  let env ← getEnv
  let n := `IslandClean.deep
  let some ci := env.find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandWindow.transfer, `IslandCount.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do
      throwError "Missing dependency {dep} for {n}"
  logInfo m!"Checked {n} {axs}"

end IslandClean

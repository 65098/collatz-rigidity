import ForestBranchCount

namespace ForestBranchDemo
open ForestBranchCount ForestBranchFrame

set_option maxHeartbeats 2000000 in
theorem counts :
    distinct 1 6 (start 7 3 27 16) = 1 ∧ total 6 (start 7 3 27 16) = 2 := by
  decide +kernel

theorem demo : (3:ℤ)^3 ∣ 27 ∧ (27:ℤ)≠0 ∧ (16:ℤ)≠0 ∧ (16:ℤ)≠27 ∧ (16:ℤ)≠ -27 ∧
    0 < distinct 1 (7-1) (start 7 3 27 16) ∧
    distinct 1 (7-1) (start 7 3 27 16) < total (7-1) (start 7 3 27 16) := by
  refine ⟨?_,by decide,by decide,by decide,by decide,?_⟩
  · decide
  · rw [show 7-1=6 by decide,counts.1,counts.2]
    decide

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchDemo.counts, #[`ForestBranchCount.distinct,`ForestBranchCount.total,`ForestBranchFrame.start]),
      (`ForestBranchDemo.demo, #[`ForestBranchDemo.counts])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchDemo

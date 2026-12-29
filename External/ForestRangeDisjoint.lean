import ForestTwinResult

namespace ForestRangeDisjoint
open CrossScale Clock24 Finset

theorem disjoint {x y z w s l d : ℕ} (M:ForestTwinShift.Meet x y s l)
    (N:ForestTwinShift.Meet z w s l) (D:run (run x s) d≠run (run z s) d) :
    ∀ t≤s+d,∀ a∈({x,y}:Finset ℕ),∀ b∈({z,w}:Finset ℕ),run a t≠run b t := by
  have arm {i j a : ℕ} (m : ForestTwinShift.Meet i j s l) (h : a∈({i,j}:Finset ℕ)) :
      run i s=run a s := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rfl
    · exact m.2.2.1
  intro t T a A b B eq
  apply D
  rw [arm M A,arm N B,←shifted,←shifted]
  have e := congrArg (fun v => run v (s+d-t)) eq
  simpa only [←shifted,Nat.add_sub_of_le T] using e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangeDisjoint.disjoint, #[`ForestTwinShift.Meet,`Clock24.shifted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangeDisjoint

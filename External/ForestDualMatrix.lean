import ForestDualTriple
import ForestDualTripleCost
import GuardPackClock

namespace ForestDualMatrix
open ForestDualTriple ForestGateFamily ForestGatePacking IslandPortGateDest
open Filter Finset GateTest IslandPortPostFork

theorem paths {n : ℕ} (a : 2^128≤n) (t : Triple n (groups n)) : packed n := by
  obtain ⟨f,g,k,h,d⟩ := t
  have le : copies n ≤ groups n := ForestDualTripleCost.bound a
  refine ⟨f,?_,?_⟩
  · intro i l
    obtain ⟨c,_,_,s,b,_⟩ := h i (l.trans_le le)
    exact ⟨s,c,ForestDualPacking.forget b⟩
  intro i l j r e
  have u := l.trans_le le
  have v := r.trans_le le
  have link (q : ℕ) (w : q<groups n) {y : ℕ}
      (m : y∈(f q).biUnion (trace (extra n+1))) : dest n y∈(f q).image (dest n) := by
    obtain ⟨z,p,b⟩ := mem_biUnion.mp m
    obtain ⟨s,r',rfl⟩ := mem_image.mp b
    have rz := (h q w).2.2.2.2.2.1 z p
    rw [same (by omega : 20≤n) rz (Nat.le_of_lt_succ (mem_range.mp r'))]
    exact mem_image_of_mem _ p
  exact disjoint_left.mpr fun _ b c =>
    disjoint_left.mp (d i u j v e).1 (link i u b) (link j v c)

theorem matrix {n : ℕ} (a : 2^128≤n) (t : Triple n (groups n)) : GuardPackClock.synced n :=
  GuardPackClock.extract (by omega) (GuardPackShape.extract (by omega) (paths a t))

/-- The two existential statements share the scale n. Their row indices are not identified. -/
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Triple n (groups n) ∧ GuardPackClock.synced n := by
  apply ((ForestDualTriple.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  exact fun _ h => ⟨h.1,matrix h.2 h.1⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualMatrix.paths, #[`ForestDualTripleCost.bound, `IslandPortGateDest.same, `ForestDualPacking.forget]),
      (`ForestDualMatrix.matrix, #[`ForestDualMatrix.paths, `GuardPackShape.extract, `GuardPackClock.extract]),
      (`ForestDualMatrix.forced, #[`ForestDualTriple.forced, `ForestDualMatrix.matrix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualMatrix

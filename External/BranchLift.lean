import SourceBranch
import IslandPortShear

namespace BranchLift
open IslandRestart IslandPortAverage OddCharge SourceBranch

theorem first_iff {D j i : ℕ} (r t : ℕ) (l : j ≤ i) :
    First D (r+2^i*t) j ↔ First D r j := by
  have eq (k : ℕ) (h : k ≤ i) : Hit D (r+2^i*t) k ↔ Hit D r k := by
    unfold Hit
    rw [(shadow h r t).1]
  unfold First
  rw [eq j l]
  exact and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun h => not_congr (eq k (le_trans h.le l))

theorem invariant {D j i : ℕ} (r t : ℕ) (l : j ≤ i) :
    err (r+2^i*t) D j = err r D j := by
  obtain ⟨a,b⟩ := shadow l r t
  unfold err top base
  rw [a,b]
  unfold arm
  push_cast
  have u : (2:ℝ)^i=2^j*2^(i-j) := by rw [← pow_add, Nat.add_sub_of_le l]
  rw [u]
  ring

theorem lift {D j i : ℕ} (r t : ℕ) (l : j ≤ i) (p : First D r j) :
    First D (r+2^i*t) j ∧ err (r+2^i*t) D j = err r D j :=
  ⟨(first_iff r t l).mpr p, invariant r t l⟩

theorem down {D j i : ℕ} (r t : ℕ) (l : j ≤ i) (p : First D (r+2^i*t) j) :
    First D r j := (first_iff r t l).mp p

open Lean in
run_cmd do
  for (n,deps) in #[
      (`BranchLift.first_iff, #[`SourceBranch.shadow]),
      (`BranchLift.invariant, #[`SourceBranch.shadow]),
      (`BranchLift.lift, #[`BranchLift.first_iff, `BranchLift.invariant]),
      (`BranchLift.down, #[`BranchLift.first_iff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end BranchLift

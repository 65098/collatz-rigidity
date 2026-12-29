import GuardClockWall
import SparseFilter

namespace TripleWall
open GuardRunStack GuardClockTail PrimitiveRoots

def good (h t : ℕ) : Prop :=
  GuardClockWall.Both (h+1) (2*t) ∧ GuardClockWall.Both (h+1) (2*t+1)

/-- Sampling even indices in the next shell costs a factor of two.
The offset is applied inside the event, so the last outer arm is included. -/
theorem pull (m : ℕ) :
    Summable (rate (fun h t => breach (h+1) (2*t+m) (h+1))) := by
  have s := (summable_nat_add_iff 1).mpr (GuardClockWall.paid m)
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ (s.mul_left 2)
  intro h
  have c : tally (fun t => breach (h+1) (2*t+m) (h+1)) (2*2^h) ≤
      tally (fun x => breach (h+1) (m+x) (h+1)) (2*2^(h+1)) := by
    rw [← Nat.one_mul (tally (fun x => breach (h+1) (m+x) (h+1)) _)]
    apply sumCover _ _ (fun x t => 2*t=x)
    · intro t l p
      exact ⟨2*t,by rw [pow_succ]; omega,by rwa [Nat.add_comm m],rfl⟩
    intro x _ _
    apply FloorUnion.cover _ (fun _ t => 2*t=x)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    intro _ _ _ _ _ _ u v
    omega
  unfold rate
  rw [pow_succ' (2:ℝ),← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity)

theorem retain (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ good h t)) := by
  have a := SparseFilter.remove _ _ d (pull 0)
  have b := SparseFilter.remove _ _ a (pull 1)
  have c := SparseFilter.remove _ _ b (pull 2)
  simpa only [good, GuardClockWall.Both, GuardClockWall.Good, Nat.add_zero,
    and_assoc, and_self_left] using c

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TripleWall.pull, #[`GuardClockWall.paid, `PrimitiveRoots.sumCover]),
      (`TripleWall.retain, #[`TripleWall.pull, `SparseFilter.remove]),
      (`GuardClockWall.wall, #[`GuardClockWall.regular, `GuardClockSlope.spread])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TripleWall

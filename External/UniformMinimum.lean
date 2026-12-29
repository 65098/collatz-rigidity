import GuardClockWindow
import StripMinimum

namespace UniformMinimum
open Filter GuardArmStrip StripMinimum PrimitiveRoots

/-- For fixed observation time a single threshold suffices for all shell
cutoffs through T+1, including the last complete shell. -/
theorem uniform (T : ℕ) : ∀ᶠ L in atTop, ∀ H ≤ T+1,
    mass T L H = ∑ h ∈ Finset.range H, limitRow T h := by
  filter_upwards [GuardClockWindow.exact T (2^(T+1))] with L p
  intro H l
  apply Finset.sum_congr rfl
  intro h m
  have b : 2*2^h ≤ 2^(T+1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (le_trans (Finset.mem_range.mp m) l)
  have e (n : ℕ) (a : n ≤ 2*2^h) :
      tally (fun x => 2^h ≤ x ∧ Strip T L x) n =
      tally (fun x => 2^h ≤ x ∧ OpenEdge T x) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have q : (2^h ≤ n ∧ Strip T L n) ↔ (2^h ≤ n ∧ OpenEdge T n) := by
        by_cases v : 2^h ≤ n
        · exact and_congr_right (fun _ => p n (by omega) ((Nat.two_pow_pos h).trans_le v) (by omega))
        simp [v]
      unfold tally at *
      rw [OddCharge.bill, OddCharge.bill.eq_2 _ n, ih (by omega)]
      simp only [q]
  unfold limitRow
  rw [e _ le_rfl]

open Lean in
run_cmd do
  let n := `UniformMinimum.uniform
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  unless ci.getUsedConstantsAsSet.contains `GuardClockWindow.exact do
    throwError "Missing dependency GuardClockWindow.exact"
  logInfo m!"Checked {n} {axs}"

end UniformMinimum

import GuardClockGates

namespace GateDiagonal
open Filter GateTest GuardClockGates

/-- One growing gate budget works simultaneously for every L and every
gate set of admissible size. The budget depends on the chosen shell cutoff. -/
theorem diagonal (bad : ∃ x, 0 < x ∧ ¬Converges x) (B D : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (H : ℕ → ℕ) (u : Tendsto H atTop atTop) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      ∀ᶠ T in atTop, ∀ L, ∀ S : Finset ℕ, S.card ≤ K T →
        (K T : ℝ) < scan B D S T L (H T) := by
  have threshold (n : ℕ) : ∃ t : ℕ, ∀ T ≥ t, ∀ L, ∀ S : Finset ℕ,
      S.card ≤ n → (n : ℝ) < scan B D S T L (H T) := by
    obtain ⟨h,p⟩ := persistent bad B D g (n : ℝ) n
    apply eventually_atTop.1
    filter_upwards [p, u.eventually (eventually_ge_atTop h)] with T v l
    intro L S s
    exact (v L S s).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono l) (fun _ _ _ => by unfold GuardRunStack.rate; positivity))
  choose N ready using threshold
  let K := fun T : ℕ => Nat.findGreatest (fun n => N n ≤ T) T
  refine ⟨K,tendsto_atTop.2 ?_,?_⟩
  · intro n
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (N n)] with T l p
    exact Nat.le_findGreatest (P:=fun i => N i ≤ T) l p
  · filter_upwards [eventually_ge_atTop (N 0)] with T p
    exact ready (K T) T (Nat.findGreatest_spec (P:=fun i => N i ≤ T) (Nat.zero_le T) p)

open Lean in
run_cmd do
  let n := `GateDiagonal.diagonal
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  unless ci.getUsedConstantsAsSet.contains `GuardClockGates.persistent do
    throwError "Missing dependency GuardClockGates.persistent"
  logInfo m!"Checked {n} {axs}"

end GateDiagonal

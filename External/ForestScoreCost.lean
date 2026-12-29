import GuardFastVisits

namespace ForestScoreCost
open GuardSourceTower GuardRatioHigh StripStopping GuardFastVisits GuardWalkVolume

noncomputable def cost (S : ℕ → Finset ℕ) (A H : ℕ) : ℝ :=
  ∑ i∈Finset.range H, ∑ x∈low S 0 i, scoreAt S A i x H * fee i x / 2^(i+1)

theorem bound (D : ActiveWalk.Budget) {S : ℕ → Finset ℕ} (fit : GuardBloomCost.Fits S)
    (A H : ℕ) :
    (∑ i∈Finset.range H, ∑ x∈low S 0 i,
      charge D (A+2) (scoreAt S A i x H) * fee i x / 2^(i+1)) ≤
      charge D (A+2) 0 * StripWeighted.stock D S 0 + factor D * cost S A H := by
  have nn : 0 ≤ charge D (A+2) 0 := by
    unfold charge
    rw [mul_zero,add_zero]
    have h : 0≤D.B := by linarith [D.pos]
    positivity
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (StripWeighted.antichain D fit H) nn) le_rfl)
  unfold cost StripWeighted.price
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold charge
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  let n := `ForestScoreCost.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`StripWeighted.antichain, `GuardRatioHigh.charge, `ForestScoreCost.cost] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestScoreCost

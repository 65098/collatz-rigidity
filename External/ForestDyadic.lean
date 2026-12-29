import GuardShortThin

namespace ForestDyadic
open GuardShortThin GuardSourceTower GuardBloomCost

theorem paid (E : ℕ → Finset ℕ) (C : ℝ)
    (v : ∀ i, ∀ h∈interval i, mass E h ≤ C*GuardBloomWindow.rent i / 2^i) :
    Summable (mass E) := by
  let f := fun i => ∑ h∈interval i, mass E h
  have p (i) : 0≤f i := Finset.sum_nonneg fun _ _ => by unfold mass; positivity
  have z : Summable f := by
    apply Summable.of_nonneg_of_le p _ (GuardBloomWindow.rents.mul_left C)
    intro i
    have card : (interval i).card = 2^i := by
      unfold interval
      rw [Nat.card_Ico,pow_succ']
      omega
    apply (Finset.sum_le_sum (v i)).trans
    rw [Finset.sum_const, nsmul_eq_mul, card, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
  have r (j : ℕ) : total E (2^j) = mass E 0 + ∑ i∈Finset.range j, f i := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih]
      unfold f interval total
      rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))]
      ring
  apply summable_of_sum_range_le (c:=mass E 0 + ∑' i, f i)
    (fun i => by unfold mass; positivity)
  intro j
  apply le_trans _ ((r j).le.trans (add_le_add le_rfl (z.sum_le_tsum _ (fun i _ => p i))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self (n:=j)).le)
    (fun _ _ _ => by unfold mass; positivity)

open Lean in
run_cmd do
  let n := `ForestDyadic.paid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`GuardBloomWindow.rents, `Nat.card_Ico, `summable_of_sum_range_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestDyadic

import GuardTwinEnergy

namespace ForestFeeEnvelope
open GuardTwinEnergy GuardBloomCost GuardSourceTower GuardRatioHarmonic StripStopping
open Finset Classical

variable (D : ActiveWalk.Budget) {S : ℕ → Finset ℕ} {w : ℕ → ℝ}

theorem bound (fit : Fits S) (p : ∀ j, 0 ≤ w j)
    (a : ∀ j, ∀ x∈S j, 1 / fee j x ≤ w j) (T : Finset ℕ) :
    ∑ j∈T, mass S j ≤ capital D * (1 + ∑ j∈T, w j) := by
  let U := fun j => (S j).filter (fun _ => j∈T)
  let H := T.sup id + 1
  let R := ∑ j∈T, w j
  have v : Fits U := fun i => (filter_subset _ _).trans (fit i)
  have b : 0≤R := sum_nonneg (fun j _ => p j)
  have e : ∀ i x, elapsed U i x ≤ R := by
    intro i x
    unfold elapsed
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show (range i ∩ T) ⊆ T from inter_subset_right) (fun j _ _ => p j))
    rw [← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum
    intro j _
    unfold tick
    split
    next m =>
      obtain ⟨m,t⟩ := mem_filter.mp m
      rw [if_pos t]
      exact a j _ m
    split
    · exact p j
    exact le_rfl
  rw [add_comm,mul_comm]
  apply le_trans _ (GuardTwinEnergy.paid U D v H b)
  unfold total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ range H from fun _ m => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) m)))
    (fun _ _ _ => by unfold mass; positivity))
  apply sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (fun x m =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨m,hi⟩,e i x⟩))

theorem paid (fit : Fits S) (p : ∀ j, 0 ≤ w j)
    (a : ∀ j, ∀ x∈S j, 1 / fee j x ≤ w j) :
    Summable (fun j => max 0 (mass S j - capital D*w j)) := by
  apply summable_of_sum_range_le (c:=capital D) (fun _ => le_max_left _ _)
  intro H
  let P := fun j => 0 < mass S j - capital D*w j
  have h := bound D fit p a ((range H).filter P)
  rw [← sum_filter_of_ne (p:=P) (by
    intro j _ n
    exact lt_of_not_ge (fun u => n (max_eq_left u)))]
  rw [sum_congr rfl (g:=fun j => mass S j - capital D*w j)
    (fun _ m => max_eq_right (mem_filter.mp m).2.le),sum_sub_distrib,← mul_sum]
  linarith only [h]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFeeEnvelope.bound, #[`GuardTwinEnergy.paid, `GuardRatioHarmonic.elapsed]),
      (`ForestFeeEnvelope.paid, #[`ForestFeeEnvelope.bound, `summable_of_sum_range_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestFeeEnvelope

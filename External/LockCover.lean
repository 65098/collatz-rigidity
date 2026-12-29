import LockBudget

namespace LockCover

/-- Fractional covers by classes with a bounded number of free binary digits. -/
theorem bound {α : Type*} (A : Finset α) (S : Finset ℕ) (C : α → Finset ℕ)
    (L : α → ℕ) (w : α → ℝ) {H : ℕ}
    (nn : ∀ a∈A, 0≤w a)
    (hit : ∀ x∈S, 1≤∑ a∈A, if x∈C a then w a else 0)
    (sub : ∀ a∈A, C a ⊆ Finset.range (2^H))
    (ch : ∀ a∈A, LockBudget.Chain (C a) H (L a)) :
    (S.card : ℝ)/2^H ≤ ∑ a∈A, w a/2^(L a) := by
  rw [div_le_iff₀ (by positivity), Finset.sum_mul]
  calc
    (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x∈S, ∑ a∈A, if x∈C a then w a else 0 := Finset.sum_le_sum hit
    _ = ∑ a∈A, ∑ x∈S, if x∈C a then w a else 0 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a ha => ?_
      have sz : ((C a).card : ℝ)*2^(L a) ≤ 2^H := by
        exact_mod_cast LockBudget.bound (sub a ha) (ch a ha)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have incl : S.filter (fun x => x∈C a) ⊆ C a :=
        fun _ hx => (Finset.mem_filter.mp hx).2
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card incl))
        (nn a ha)).trans
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (w a), mul_assoc]
      exact mul_le_mul_of_nonneg_left sz (nn a ha)

open Lean in
run_cmd do
  let n := `LockCover.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`LockBudget.bound, `Finset.sum_comm] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end LockCover

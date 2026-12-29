import Q3LastVisit

/-! Bound the sum of the absolute source errors before averaging in time.
The offset may vary with the source. No injectivity of its trajectory is required. -/
namespace PeriodLastExit
open Finset Q3LastVisit
noncomputable section

theorem error (T : ℕ → ℕ) (S B X : Finset ℕ) (j z : ℕ → ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ B, |∑ x ∈ X,
      if j x ≤ n ∧ T^[n-j x] (z x) ∈ gate T S n then a x else 0|) ≤
      S.card * ∑ x ∈ X, |a x| := by
  refine le_trans (sum_le_sum (fun n _ => abs_sum_le_sum_abs _ _)) ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  simp only [apply_ite abs,abs_zero,← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (offset T S B (j x) (z x))) (abs_nonneg _)

#print axioms error
end
end PeriodLastExit

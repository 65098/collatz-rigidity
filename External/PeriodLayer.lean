import PeriodMoment

/-! A conditional dyadic summation over a full ternary period. -/
namespace PeriodLayer
open Finset PeriodMoment StreamEdge
noncomputable section

variable {n : ℕ} {C : ℝ}

/-- Split at twice the threshold. The overlapping bound simplifies the recursion. -/
theorem step (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ∑ y ∈ (period n).filter (fun y => t ≤ rho n y), rho n y ≤
      (((period n).filter fun y => t ≤ rho n y).card : ℝ) * (2*t) +
      ∑ y ∈ (period n).filter (fun y => 2*t ≤ rho n y), rho n y := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases high : 2*t ≤ rho n y
  · have low : t ≤ rho n y := by linarith
    simp only [if_pos low, if_pos high]
    exact le_add_of_nonneg_left (by positivity)
  · simp only [if_neg high, add_zero]
    split
    · exact le_of_not_ge high
    · exact le_rfl

/-- The weak second-moment estimate is an explicit hypothesis at this depth. -/
theorem bound (h : ∀ t : ℝ, 0 < t →
    (((period n).filter fun y => t ≤ rho n y).card : ℝ) * t^2 ≤ C * 3^n) :
    ∀ t : ℝ, 0 < t →
      (∑ y ∈ (period n).filter (fun y => t ≤ rho n y), rho n y) ≤ 4*C*3^n/t := by
  have finite_layers (k : ℕ) : ∀ t : ℝ, 0 < t → (3:ℝ)^n < 2^k*t →
      (∑ y ∈ (period n).filter (fun y => t ≤ rho n y), rho n y) * t ≤ 4*C*3^n := by
    induction k with
    | zero =>
      intro t ht top
      rw [pow_zero, one_mul] at top
      have empty : (period n).filter (fun y => t ≤ rho n y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact top.not_ge ((mem_filter.mp hy).2.trans (StreamEdge.ceiling n y))
      have b := h t ht
      rw [empty, card_empty, Nat.cast_zero, zero_mul] at b
      rw [empty, sum_empty, zero_mul]
      linarith only [b]
    | succ k ih =>
      intro t ht top
      rw [pow_succ, mul_assoc] at top
      have next := ih (2*t) (by positivity) top
      apply (mul_le_mul_of_nonneg_right (step n t ht) ht.le).trans
      linarith only [h t ht, next]
  intro t ht
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((3:ℝ)^n/t) (by norm_num : (1:ℝ) < 2)
  exact (le_div_iff₀ ht).mpr (finite_layers k t ht ((div_lt_iff₀ ht).mp hk))

#print axioms step
#print axioms bound
end
end PeriodLayer

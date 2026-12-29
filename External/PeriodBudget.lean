import PeriodTail

/-!
A truncated second moment controls the mass of all sparse sets at once.
The converse only requires an eventual linear upper bound on the full mass.
-/
namespace PeriodBudget
open Finset Filter PeriodMoment
noncomputable section

def cost (n : ℕ) : ℝ := ∑ y ∈ period n, v n y * min (v n y) 1

theorem nonneg (n : ℕ) : 0 ≤ cost n :=
  sum_nonneg fun y _ => mul_nonneg (v_nonneg n y) (le_min (v_nonneg n y) zero_le_one)

theorem energy_bound (n : ℕ) : cost n ≤ energy n := by
  apply sum_le_sum
  intro y _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (v_nonneg n y)

/-- The cost of all heavy points retains at least a fraction min(t,1) of their mass. -/
theorem lower (n : ℕ) (t : ℝ) : min t 1 * PeriodTail.tail n t ≤ cost n := by
  unfold PeriodTail.tail cost
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ heavy n t, v n y * min (v n y) 1 := by
      apply sum_le_sum
      intro y hy
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (min_le_min (mem_filter.mp hy).2 le_rfl) (v_nonneg n y)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ =>
      mul_nonneg (v_nonneg n y) (le_min (v_nonneg n y) zero_le_one))

theorem upper (n : ℕ) {t : ℝ} (p : 0 ≤ t) :
    cost n ≤ t * (∑ y ∈ period n, v n y) + PeriodTail.tail n t := by
  unfold cost PeriodTail.tail heavy
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  split
  · exact (mul_le_of_le_one_right (v_nonneg n y) (min_le_right _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg p (v_nonneg n y)))
  · next h =>
      rw [add_zero, mul_comm t]
      exact mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (le_of_not_ge h)) (v_nonneg n y)

theorem sufficient {d : ℕ → ℕ}
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, cost (d i) < e * d i) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodTail.small (d i) e := by
  apply PeriodTail.equivalence.mpr
  intro t p e q
  have a : 0 < min t 1 := lt_min p zero_lt_one
  filter_upwards [h (min t 1 * e) (mul_pos a q)] with i hi
  apply lt_of_mul_lt_mul_left _ a.le
  rw [←mul_assoc]
  exact (lower (d i) t).trans_lt hi

theorem equivalence {d : ℕ → ℕ}
    (mass : ∀ᶠ i in atTop, (∑ y ∈ period (d i), v (d i) y) ≤ 3 * (d i : ℝ)) :
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodTail.small (d i) e) ↔
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, cost (d i) < e * d i) := by
  refine ⟨?_,sufficient⟩
  intro h e p
  have u : 0 < e / 6 := by positivity
  filter_upwards [mass, PeriodTail.equivalence.mp h (e/6) u (e/2) (half_pos p)] with i m b
  apply (upper (d i) u.le).trans_lt
  have a := mul_le_mul_of_nonneg_left m u.le
  linarith only [a,b]

#print axioms energy_bound
#print axioms lower
#print axioms upper
#print axioms sufficient
#print axioms equivalence
end
end PeriodBudget

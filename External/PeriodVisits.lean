import PeriodMoment

/-! Finite source estimate. The source majorant and visit bound are explicit inputs. -/
namespace PeriodVisits
open Finset StreamEdge
noncomputable section

def hits (T : ℕ → ℕ) (A : Finset ℕ) (n x : ℕ) :=
  (range n).filter fun j => T^[j] x ∈ A

theorem band {n Y R : ℕ} {A X : Finset ℕ} {T : ℕ → ℕ}
    {h : ℕ → ℝ} {b : ℝ} (pos : ∀ x ∈ X, 0 ≤ h x)
    (count : ∀ x ∈ X, (hits T A n x).card ≤ R)
    (major : (∑ y ∈ A, rho n y) ≤ b +
      ∑ x ∈ X, ∑ j ∈ hits T A n x, (T^[j] x : ℝ) * h x)
    (size : ∀ y ∈ A, y ≤ Y) :
    (∑ y ∈ A, rho n y) ≤ b + Y * (R:ℝ) * ∑ x ∈ X, h x := by
  apply major.trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ _j ∈ hits T A n x, (Y:ℝ) * h x := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size _ (mem_filter.mp hj).2) (pos x hx)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (Y:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast count x hx) (by positivity)) (pos x hx)

theorem once {n x : ℕ} {A : Finset ℕ} {T : ℕ → ℕ}
    (sep : ∀ y ∈ A, ∀ k : ℕ, 0 < k → T^[k] y ∉ A) :
    (hits T A n x).card ≤ 1 := by
  have u : ∀ i ∈ hits T A n x, ∀ j ∈ hits T A n x, i ≤ j := by
    intro i a j b
    by_contra! h
    apply sep _ (mem_filter.mp b).2 (i-j) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact (mem_filter.mp a).2
  exact card_le_one.mpr fun _ a _ b => le_antisymm (u _ a _ b) (u _ b _ a)

#print axioms band
#print axioms once
end
end PeriodVisits

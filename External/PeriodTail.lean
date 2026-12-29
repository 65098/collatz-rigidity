import PeriodMoment

/-! First-moment criterion, uniform in the subset selected at each depth. -/
namespace PeriodTail
open Finset Filter PeriodMoment
noncomputable section

def tail (n : ℕ) (t : ℝ) := ∑ y ∈ heavy n t, v n y

def small (n : ℕ) (e : ℝ) : Prop :=
  ∀ A ⊆ period n, A.card ≤ n → (∑ y ∈ A, v n y) < e * n

theorem split_bound {n : ℕ} {t : ℝ} (p : 0 ≤ t)
    {A : Finset ℕ} (h : A ⊆ period n) (k : A.card ≤ n) :
    (∑ y ∈ A, v n y) ≤ t * n + tail n t := by
  have a : (∑ y ∈ A \ heavy n t, v n y) ≤ t * n := by
    apply (sum_le_sum (g := fun _ => t) ?_).trans
    · rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans k)) p
    intro y hy
    obtain ⟨u,w⟩ := mem_sdiff.mp hy
    exact le_of_not_ge (fun e => w (mem_filter.mpr ⟨h u,e⟩))
  have b : (∑ y ∈ A ∩ heavy n t, v n y) ≤ tail n t :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => v_nonneg n y)
  have z := sum_sdiff (f := v n) (show A ∩ heavy n t ⊆ A from inter_subset_left)
  rw [show A \ (A ∩ heavy n t) = A \ heavy n t by ext; simp] at z
  rw [← z]
  exact add_le_add a b

theorem tail_of_small {n : ℕ} {t e : ℝ} (p : e ≤ t) (h : small n e) :
    tail n t < e * n := by
  have sub : heavy n t ⊆ period n := filter_subset _ _
  by_cases k : (heavy n t).card ≤ n
  · exact h _ sub k
  obtain ⟨A,a,b⟩ := exists_subset_card_eq (le_of_not_ge k)
  have z := h A (a.trans sub) b.le
  have u : (∑ _y ∈ A, e) ≤ ∑ y ∈ A, v n y :=
    sum_le_sum (fun y w => p.trans (mem_filter.mp (a w)).2)
  rw [sum_const, nsmul_eq_mul, b, mul_comm] at u
  exact False.elim (z.not_ge u)

theorem equivalence {d : ℕ → ℕ} :
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, small (d i) e) ↔
    (∀ t : ℝ, 0 < t → ∀ e : ℝ, 0 < e →
      ∀ᶠ i in atTop, tail (d i) t < e * d i) := by
  constructor
  · intro h t p e q
    filter_upwards [h (min t e) (lt_min p q)] with i hi
    exact (tail_of_small (min_le_left t e) hi).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right t e) (Nat.cast_nonneg _))
  intro h e p
  filter_upwards [h (e/2) (half_pos p) (e/2) (half_pos p)] with i hi
  intro A a b
  apply (split_bound (half_pos p).le a b).trans_lt
  linarith only [hi]

#print axioms split_bound
#print axioms tail_of_small
#print axioms equivalence
end
end PeriodTail

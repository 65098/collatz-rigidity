import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace GapAverage
open Finset

theorem summable (f : ℕ → ℝ) (nn : ∀ n, 0 ≤ f n) (s : Summable f) :
    Summable (fun h : ℕ =>
      (∑ t ∈ range (h+1), if h≤2*t then f t else 0) / ((h:ℝ)+1)) := by
  let g := fun h t : ℕ => if h≤2*t then f t / ((t:ℝ)+1) else 0
  have col (t N : ℕ) : (∑ h ∈ range N, g h t) ≤ 2 * f t := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c : ((range N).filter (fun h => h≤2*t)).card ≤ 2*(t+1) := by
      apply le_trans _ (card_range (2*(t+1))).le
      apply card_le_card
      intro h p
      have := (mem_filter.mp p).2
      exact mem_range.mpr (by omega)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have b : (((range N).filter (fun h => h≤2*t)).card : ℝ) ≤ 2*((t:ℝ)+1) := by
      exact_mod_cast c
    exact (mul_le_mul_of_nonneg_right b (nn t)).trans (by ring_nf; exact le_rfl)
  apply summable_of_sum_range_le (c:=2*∑' t, f t)
  · intro h
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro t _
    split <;> simp [nn]
  intro N
  calc
    _ ≤ ∑ h ∈ range N, ∑ t ∈ range N, g h t := by
      apply sum_le_sum
      intro h l
      rw [div_eq_mul_inv, sum_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show h+1 ≤ N from mem_range.mp l)) (f:=g h) (by
          intro t _ _
          unfold g
          split
          · exact div_nonneg (nn t) (by positivity)
          exact le_rfl))
      apply sum_le_sum
      intro t u
      rw [← div_eq_mul_inv]
      unfold g
      split
      · exact div_le_div_of_nonneg_left (nn t) (by positivity)
          (by exact_mod_cast (show t+1≤h+1 by have := mem_range.mp u;omega))
      simp
    _ ≤ 2*∑' t, f t := by
      rw [sum_comm]
      apply le_trans (sum_le_sum (fun t _ => col t N))
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (s.sum_le_tsum _ (fun t _ => nn t)) (by norm_num)

#print axioms summable
end GapAverage

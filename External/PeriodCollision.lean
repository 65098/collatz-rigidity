import PeriodFlow

/-! The odd contribution in a single-period row is either zero or the
contribution of one odd parent. This permits nonlinear tests of that contribution. -/
namespace PeriodCollision
open Finset CrossScale PeriodMoment
noncomputable section

theorem odd_inj (n : ℕ) : Set.InjOn T (period n : Set ℕ) := by
  intro x hx z hz h
  have a := (mem_period.mp hx).2.2
  have b := (mem_period.mp hz).2.2
  simp only [T,a,b,one_ne_zero,if_false] at h
  omega

theorem odd_at {n x : ℕ} (h : x ∈ period n) :
    v (n+1) (T x) - v (n+1) (2*T x) = v n x - v n x / (3*x+1) := by
  rw [PeriodFlow.row (PeriodFlow.target h), add_sub_cancel_left, sum_eq_single_of_mem x h]
  · simp
  · intro z hz ne
    exact if_neg (fun e => ne (odd_inj n hz h e))

theorem odd_nonneg {n y : ℕ} (h : y ∈ Icc 1 (3^(n+1))) :
    0 ≤ v (n+1) y - v (n+1) (2*y) := by
  rw [PeriodFlow.row h, add_sub_cancel_left]
  apply sum_nonneg
  intro x _
  split
  · exact sub_nonneg.mpr (div_le_self (v_nonneg n x) (by simp))
  · exact le_rfl

theorem odd_sum (n : ℕ) (F : ℝ → ℝ) (h : F 0 = 0) :
    (∑ y ∈ Icc 1 (3^(n+1)), F (v (n+1) y - v (n+1) (2*y))) =
      ∑ x ∈ period n, F (v n x - v n x / (3*x+1)) := by
  have sub : (period n).image T ⊆ Icc 1 (3^(n+1)) := by
    intro y a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    exact PeriodFlow.target hx
  have vanishes (y : ℕ) (hy : y ∈ Icc 1 (3^(n+1))) (m : y ∉ (period n).image T) :
      F (v (n+1) y - v (n+1) (2*y)) = 0 := by
    rw [PeriodFlow.row hy, add_sub_cancel_left, sum_eq_zero]
    · exact h
    · intro x hx
      exact if_neg (fun e => m (mem_image.mpr ⟨x,hx,e⟩))
  rw [←sum_subset sub vanishes, sum_image (odd_inj n)]
  exact sum_congr rfl fun x hx => congrArg F (odd_at hx)

#print axioms odd_nonneg
#print axioms odd_sum
end
end PeriodCollision

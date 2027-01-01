import Curvature
open Finset Filter Topology
namespace Curvature

noncomputable def term (i : ℕ) := weight i * (1/3:ℝ)^i
theorem sumTerm : Summable term := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/3:ℝ)) (by norm_num)
  refine h.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
  · exact mul_nonneg (Real.log_nonneg (by simp)) (by positivity)
  · simp only [term,weight,pow_one]
    have b := Real.log_le_sub_one_of_pos (x := (i:ℝ)+1) (by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa using b) (by positivity)

noncomputable def limitingCost (i : ℕ) := (1/3:ℝ)^(i+1) * loss weight i

theorem series :
    HasSum limitingCost (Real.log 2 - (4/3:ℝ) * ∑' i, term i) := by
  have a := sumTerm
  have b := (summable_nat_add_iff (f:=term) 1).mpr a
  have c := (summable_nat_add_iff (f:=term) 2).mpr a
  have e := a.tsum_eq_zero_add
  have f := b.tsum_eq_zero_add
  have z : term 0 = 0 := by simp [term, weight]
  have o : term 1 = Real.log 2 / 3 := by norm_num [term,weight]; ring
  rw [z, zero_add] at e
  rw [o] at f
  have eq : limitingCost = fun i => (2:ℝ)*term (i+1) - 3*term (i+2) - (1/3)*term i := by
    funext i
    simp only [limitingCost,loss,slope,term, pow_succ,show ∀ i : ℕ, i+2=i+1+1 from fun i => rfl]
    ring
  rw [eq]
  have limit := ((b.hasSum.mul_left 2).sub (c.hasSum.mul_left 3)).sub (a.hasSum.mul_left (1/3))
  convert limit using 1
  linarith

theorem profile :
    Tendsto (fun n => (Real.log 2 - ∑ i ∈ range n, limitingCost i) / Real.log 2)
      atTop (𝓝 ((4/3 * ∑' i, term i) / Real.log 2)) := by
  have l := ((tendsto_const_nhds (x:=Real.log 2)).sub series.tendsto_sum_nat).div_const (Real.log 2)
  simpa only [sub_sub_cancel] using l

#print axioms profile
end Curvature

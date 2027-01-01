import Q3Transform
namespace Q3Column
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def extra (h : I → ℕ) := ∑ i, h i*(h i-1)
theorem logarithm (h a q : I → ℕ) (H : Private q) :
    Real.log (distinct h a q) =
    (∑ j, logSize (h j)) + Real.log (1+(extra h : ℝ)/6) := by
  have e : (distinct h a q : ℝ) =
      (∏ i, ((h i : ℝ)+1)) * (1+(extra h : ℝ)/6) := by
    have r := congrArg (fun m : ℕ => (m:ℝ)) (closed h a q H)
    change ((6*distinct h a q:ℕ):ℝ) =
      (((∏ i,(h i+1))*(6+extra h):ℕ):ℝ) at r
    push_cast at r
    linarith
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_prod (by intros; positivity)]
  rfl
theorem stability (n : ℕ) (u v : ℕ → ℝ) {δ : ℝ} (pos : 0≤δ)
    (e : ∀ i < n, |u i-v i| ≤ δ) :
    |(∑ i ∈ range n, fee logSize i*u i) - (∑ i ∈ range n, fee logSize i*v i)| ≤
    Real.log 2 * δ := by
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fee_budget n) pos)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [←mul_sub,abs_mul,abs_of_pos (fee_pos i)]
  exact mul_le_mul_of_nonneg_left (e i (mem_range.mp hi)) (fee_pos i).le
theorem cost (h a q : I → ℕ) (H : Private q) (n : ℕ) (b : ∀ j, h j≤n+1) :
    Real.log (distinct h a q) =
     (↑(∑ j, h j) : ℝ)*Real.log 2 -
     (∑ i ∈ range n, fee logSize i * (shifts h (i+1):ℝ)) +
     Real.log (1+(extra h : ℝ)/6) := by
  rw [logarithm h a q H,transform h n b,add_sub_cancel_right]
end Q3Column
#print axioms Q3Column.stability
#print axioms Q3Column.cost
#print axioms Q3Column.logarithm

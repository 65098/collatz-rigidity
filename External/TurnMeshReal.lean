import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TurnMeshReal

private theorem support (N : ℝ) (h : 0≤N) (x y : ℝ) :
    (N*Real.exp y)*(1+(x-y)) ≤ N*Real.exp x := by
  have a := Real.add_one_le_exp (x-y)
  rw [add_comm] at a
  calc
    _ ≤ (N*Real.exp y)*Real.exp (x-y) :=
      mul_le_mul_of_nonneg_left a (mul_nonneg h (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc,← Real.exp_add,add_sub_cancel]

/-- A logarithmic approximation to a target away from the cut remains
in the same fundamental interval. No rounding error is charged per step. -/
theorem localize {N q R y w v : ℝ} (p : 0<N) (big : 2<q)
    (room : 4*N<q*R) (lo : R≤y) (hi : y+R<N)
    (target : N*Real.exp (v*Real.log 2)=N+y)
    (near : |w-v|≤2/q) :
    0≤w ∧ w<1 ∧
    N*Real.exp (w*Real.log 2) ≤ N+y+R ∧
    N+y ≤ N*Real.exp (w*Real.log 2)+R := by
  have qp : 0<q := by linarith
  have rp : 0<R := pos_of_mul_pos_right (by linarith : 0<q*R) qp.le
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logu : Real.log 2≤1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have err : |(w-v)*Real.log 2|≤2/q := by
    rw [abs_mul,abs_of_pos logp]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) logu) near
  have e := (le_div_iff₀ qp).mp err
  have l := mul_le_mul_of_nonneg_right (le_abs_self ((w-v)*Real.log 2)) qp.le
  have r := mul_le_mul_of_nonneg_right (neg_le_abs ((w-v)*Real.log 2)) qp.le
  let z := N*Real.exp (w*Real.log 2)
  have zp : 0<z := mul_pos p (Real.exp_pos _)
  have yp : 0<N+y := by linarith
  have a := support N p.le (w*Real.log 2) (v*Real.log 2)
  have b := support N p.le (v*Real.log 2) (w*Real.log 2)
  rw [target] at a b
  change _ ≤ z at a
  change z*_ ≤ _ at b
  have low : (N+y)*(q-2) ≤ z*q := by
    have d : q-2 ≤ (1+(w*Real.log 2-v*Real.log 2))*q := by nlinarith
    exact (mul_le_mul_of_nonneg_left d yp.le).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right a qp.le)
  have high : z*(q-2) ≤ (N+y)*q := by
    have d : q-2 ≤ (1+(v*Real.log 2-w*Real.log 2))*q := by nlinarith
    exact (mul_le_mul_of_nonneg_left d zp.le).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right b qp.le)
  have zmax : z<2*N := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0≤q-2)
    nlinarith [mul_lt_mul_of_pos_right hi qp]
  have right : z≤N+y+R := by
    apply le_of_mul_le_mul_right _ qp
    nlinarith
  have left : N+y≤z+R := by
    apply le_of_mul_le_mul_right _ qp
    nlinarith
  refine ⟨?_,?_,right,left⟩
  · apply nonneg_of_mul_nonneg_left _ logp
    rw [← Real.one_le_exp_iff]
    apply le_of_mul_le_mul_left _ p
    change N*1≤z
    linarith
  · apply lt_of_mul_lt_mul_right _ logp.le
    rw [one_mul,← Real.exp_lt_exp,Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply lt_of_mul_lt_mul_left _ p.le
    change z<N*2
    linarith

end TurnMeshReal

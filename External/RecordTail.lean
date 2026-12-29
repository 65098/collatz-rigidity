import UnitBudgetWords
import UnitBudget
import PeriodAtom
import UnitTailMoment

/-! Uniform exponential tail for long positive exponent sums. -/
namespace RecordTail
open Finset StreamEdge UnitBudgetWords UnitWord UnitBudget

theorem general {A : Finset (List ℕ)} {i q : ℕ} (l : q ≤ i)
    (a : ∀ w ∈ A, w.length = i ∧ (∀ z ∈ w, 0 < z) ∧ 10*i < w.sum) (y : ℕ) :
    op A (rho q) y ≤ (1/2:ℝ)^i := by
  have t := UnitTail.moment (A:=A) (j:=i)
    (fun w hw => ⟨(a w hw).1,(a w hw).2.1⟩) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
  rw [show (3/2:ℝ)/(2-3/2)=3 by norm_num] at t
  let C := (3:ℝ)^i*2^i*(2/3)^(10*i)
  calc
    _ ≤ ∑ w ∈ A, C * ((3/2:ℝ)/2)^w.sum := by
      apply sum_le_sum
      intro w hw
      obtain ⟨len,_,high⟩ := a w hw
      rw [kernel]
      split
      · have b := (PeriodAtom.bound q (endpoint y w)).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l)
        refine (mul_le_mul_of_nonneg_left b (factor_pos ..).le).trans ?_
        unfold C factor
        rw [len]
        have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
          (by norm_num : (2/3:ℝ) ≤ 1) high.le
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 3^i*2^i)) (by positivity))
        rw [mul_assoc _ ((2/3:ℝ)^_),← mul_pow (2/3:ℝ),show (2/3:ℝ)*(3/2/2)=1/2 by norm_num,
          div_pow,one_pow]
        exact le_of_eq (by ring)
      · unfold C; positivity
    _ = C * ∑ w ∈ A, ((3/2:ℝ)/2)^w.sum := (mul_sum ..).symm
    _ ≤ C * 3^i := mul_le_mul_of_nonneg_left t (by unfold C; positivity)
    _ ≤ _ := by
      unfold C
      rw [pow_mul,←mul_pow,←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem bound {A : Finset (List ℕ)} {i : ℕ} (l : 32 ≤ i)
    (a : ∀ w ∈ A, w.length = i ∧ (∀ z ∈ w, 0 < z) ∧ 10*i < w.sum) (y : ℕ) :
    op A (rho (1+k (i+1))) y ≤ (1/2:ℝ)^i :=
  general (by unfold k; omega) a y

#print axioms general
#print axioms bound
end RecordTail

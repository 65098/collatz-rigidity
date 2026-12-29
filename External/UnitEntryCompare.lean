import UnitEntry
import UnitUniform
import PlasmaLarge

/-! Cut precisely at the distinguished digit. Both the earlier digits and
the full unexpanded tail admit a one-time loss, with no limiting step. -/
namespace UnitEntry
open Finset PeriodMoment Q1Retention UnitBudgetLayer UnitUniform StreamEdge
noncomputable section

def rest (n y d : ℕ) :=
  (∑ j ∈ range d, term n y (j+1)) + rho (n+1) (2^(d+1)*y)/(2:ℝ)^(d+1)

theorem rest_compare {n : ℕ} (a : 1 ≤ n) (y d r : ℕ) :
    delta * rest n y d ≤ rest (n+r) y d := by
  rw [rest, rest, mul_add, mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    unfold term
    split
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (UnitUniform.compare a r _) (by positivity)
    · rw [mul_zero]
  · rw [←mul_div_assoc, show n+r+1=n+1+r by omega]
    exact div_le_div_of_nonneg_right (UnitUniform.compare (by omega) r _) (by positivity)

theorem isolate {x y d : ℕ} (h : 2^(d+1)*y=3*x+1)
    (p : 0<x) (q : 0<y) (n : ℕ) :
    v (n+1) y - w x * v n x = rest n y d / y := by
  have a : rest n y d + term n y (d+1) = rho (n+1) y := by
    rw [rest,add_right_comm,←sum_range_succ (f:=fun j => term n y (j+1)),truncated]
  have e : (2:ℝ)^(d+1)*y=3*x+1 := by exact_mod_cast h
  have u : 0 < (x:ℝ) := by exact_mod_cast p
  have t : 0 < (y:ℝ) := by exact_mod_cast q
  rw [v,v,←a,add_div,add_sub_assoc]
  suffices term n y (d+1) / y = w x * (rho n x / x) by rw [this,sub_self,add_zero]
  rw [term,if_pos (show 2^(d+1)*y%3=1 by omega),
    show (2^(d+1)*y-1)/3=x by omega,w]
  field_simp
  linear_combination -3 * (x:ℝ) * rho n x * e

theorem compare {x : ℕ} (a : x%2=1) (i : ℕ) {j : ℕ} (b : 2 ≤ j) (r : ℕ) :
    delta * f x i j ≤ f x i (j+r) := by
  cases i with
  | zero => exact weighted (by omega) r x
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have o := PeriodSpine.oddIter (by omega) a i
      have p : 0 < S^[i] x := by omega
      have q := orbitPos x (by omega) (i+1)
      rw [Function.iterate_succ_apply'] at q
      obtain ⟨d,h,t⟩ := PlasmaLarge.digit o
      cases d with
      | zero => omega
      | succ d =>
        rw [show j+1+r=j+r+1 by omega,f,f,Function.iterate_succ_apply',
          isolate t p q, isolate t p q, ←mul_div_assoc]
        exact div_le_div_of_nonneg_right (rest_compare (by omega) _ _ _) (by positivity)

#print axioms isolate
#print axioms compare
end
end UnitEntry

import UnitWordMix
import UnitBudgetCut
import UnitTailCube

/-! The complement of the finite center table is nonnegative with small mean. -/
namespace UnitWord
open Finset UnitBudgetWords UnitBudgetCut UnitTail StreamEdge
noncomputable section

theorem residual_period (q h : ℕ) :
    Function.Periodic (UnitBudgetCut.residual (center (h+1)) q h) (3^(q+(h+1))) := by
  intro y
  have a : Function.Periodic (op (center (h+1)) (rho q)) (3^(q+(h+1))) :=
    sum_period (center_words _) (rho_period q)
  rw [UnitBudgetCut.residual,UnitBudgetCut.residual,rho_period _ y,a y]

theorem residual_mean (q h : ℕ) :
    mean (q+(h+1)) (UnitBudgetCut.residual (center (h+1)) q h) ≤ 2*(999/1000:ℝ)^(h+1) := by
  have a : mean (q+(h+1)) (op (center (h+1)) (rho q)) =
      mean q (rho q) * ∑ w ∈ center (h+1), (1/2:ℝ)^w.sum :=
    sum_mean (center_words _) (rho_period q)
  unfold mean UnitBudgetCut.residual
  rw [sum_sub_distrib,sub_div]
  change mean (q+(h+1)) (rho (q+(h+1))) - mean (q+(h+1)) (op _ _) ≤ _
  rw [a,rho_mean,rho_mean,one_mul]
  linarith only [center_bound (h+1)]

theorem residual_bound {B i q h : ℕ} {A : Finset (List ℕ)}
    (g : ∀ w ∈ A, w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w)
    (r : 8*(q+(h+1)) ≤ i) (y : ℕ) :
    op A (UnitBudgetCut.residual (center (h+1)) q h) y ≤ fee B i * (2*(999/1000:ℝ)^(h+1)) := by
  have u : ∀ x, 0 ≤ UnitBudgetCut.residual (center (h+1)) q h x :=
    residual_nonneg (fun w a => (center_words (h+1) w a).1) q
  exact (estimate g r (residual_period q h) u y).trans
    (mul_le_mul_of_nonneg_left (residual_mean q h) (fee_pos ..).le)

#print axioms residual_period
#print axioms residual_mean
#print axioms residual_bound
end
end UnitWord

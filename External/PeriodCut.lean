import PeriodClosed

/-! No closure or prior choice of the finite cut is required. -/
namespace PeriodCut
open Finset PeriodMoment PeriodWindow PeriodClosed PeriodFlux PeriodCap
noncomputable section

def discrepancy (S : Finset ℕ) (n : ℕ) :=
  ∑ j ∈ range n, (localDrift (mark S) j - flux (mark S) j)

theorem bounds (S : Finset ℕ) (n : ℕ) :
    -3 ≤ discrepancy S n ∧ discrepancy S n ≤ mass (mark S) n := by
  have p (x : ℕ) : 0 ≤ mark S x := by unfold mark; split <;> norm_num
  have q (x : ℕ) : mark S x ≤ 1 := by unfold mark; split <;> norm_num
  have m (j : ℕ) : 0 ≤ mass (mark S) j :=
    sum_nonneg (fun x _ => mul_nonneg (p x) (cap_nonneg (v_nonneg _ _)))
  have u : 0 ≤ ∑ j ∈ range n, rim (mark S) (j+1) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun x _ =>
      mul_nonneg (p x) (cap_nonneg (v_nonneg _ _))))
  have b : (∑ j ∈ range n, rim (mark S) (j+1)) ≤ 2 := by
    apply le_trans _ (PeriodDrift.bounded n).2
    exact sum_le_sum fun j _ => sum_le_sum fun x _ =>
      mul_le_of_le_one_left (cap_nonneg (v_nonneg _ _)) (q x)
  have a : mass (mark S) 0 ≤ PeriodFlow.massSum 0 := by
    apply sum_le_sum
    intro x _
    exact (mul_le_of_le_one_left (cap_nonneg (v_nonneg _ _)) (q x)).trans
      (mul_le_of_le_one_right (v_nonneg _ _) (min_le_right _ _))
  have i := a.trans (PeriodFlow.linear 0)
  norm_num at i
  rw [discrepancy,sum_sub_distrib]
  constructor <;> linarith only [telescope (mark S) n,i,b,u,m n,m 0]

theorem simultaneous {N n L : ℕ} (a : n ∈ good N) (S : Finset ℕ)
    (size : ∀ x ∈ S, x ≤ L) :
    -3 ≤ discrepancy S n ∧ discrepancy S n ≤ 12*(L:ℝ)+4 := by
  have k := (upper S (n := n) size).trans
    (mul_le_mul_of_nonneg_left (mem_filter.mp a).2 (by positivity))
  exact ⟨(bounds S n).1,(bounds S n).2.trans (by linarith only [k])⟩

#print axioms bounds
#print axioms simultaneous
end
end PeriodCut

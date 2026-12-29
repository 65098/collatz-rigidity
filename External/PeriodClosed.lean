import PeriodWindow

/-! A simultaneous signed budget for every finite forward-closed region. -/
namespace PeriodClosed
open Finset PeriodMoment PeriodWindow PeriodFlux PeriodCap CrossScale
noncomputable section

def mark (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then 1 else 0

theorem upper (S : Finset ℕ) {n L : ℕ} (size : ∀ x ∈ S, x ≤ L) :
    mass (mark S) n ≤ (3*(L:ℝ)+1)*PeriodFlow.correction n := by
  apply le_trans _ (low (A := (period n).filter (· ∈ S)) (filter_subset _ _)
    (fun x a => size x (mem_filter.mp a).2))
  rw [mass,sum_filter]
  apply sum_le_sum
  intro x _
  by_cases a : x ∈ S
  · simp only [mark,a,if_true,one_mul,cap]
    exact mul_le_of_le_one_right (v_nonneg _ _) (min_le_right _ _)
  simp [mark,a]

theorem signed {N n L : ℕ} (a : n ∈ good N) {S : Finset ℕ}
    (size : ∀ x ∈ S, x ≤ L) (stable : ∀ x ∈ S, T x ∈ S) :
    (∑ j ∈ range n, localDrift (mark S) j) ≤ 12*(L:ℝ)+4 := by
  have p (x : ℕ) : 0 ≤ mark S x := by unfold mark; split <;> norm_num
  have m : 0 ≤ mass (mark S) 0 :=
    sum_nonneg (fun x _ => mul_nonneg (p x) (cap_nonneg (v_nonneg _ _)))
  have u : 0 ≤ ∑ j ∈ range n, rim (mark S) (j+1) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun x _ =>
      mul_nonneg (p x) (cap_nonneg (v_nonneg _ _))))
  have h (x : ℕ) : mark S x ≤ mark S (T x) := by
    by_cases b : x ∈ S
    · simp [mark,b,stable x b]
    simpa [mark,b] using p (T x)
  have f : (∑ j ∈ range n, flux (mark S) j) ≤ 0 :=
    sum_nonpos fun j _ => closed _ h j
  have k := (upper S (n := n) size).trans
    (mul_le_mul_of_nonneg_left (mem_filter.mp a).2 (by positivity))
  linarith only [m,u,f,k,telescope (mark S) n]

#print axioms upper
#print axioms signed
end
end PeriodClosed

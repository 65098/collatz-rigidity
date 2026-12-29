import Q1SparseRun
import PeriodRetention

/-! Uniform retention through any non-repeating finite path, with no
assumption on its future or on a limiting distribution. -/
namespace PeriodSurvival
open Finset CrossScale Clock24 PeriodMoment PeriodRetention Q1SparseRun
noncomputable section

theorem charged {x t k : ℕ} (p : 0<x) (h : Set.InjOn (run x) (range t : Set ℕ))
    (m : ∀ i<t, k ≤ (run x i).log2) :
    3 * spent x t ≤ cost k := by
  have b := Q1SparseRun.finite (x:=x) k ((range t).image (run x)) (by
    intro y a
    obtain ⟨i,u,rfl⟩ := mem_image.mp a
    exact ⟨positive x p i,⟨i,rfl⟩,m i (mem_range.mp u)⟩)
  rw [sum_image h] at b
  rw [spent,mul_sum]
  apply le_trans _ b
  apply sum_le_sum
  intro i _
  unfold toll
  split
  · rw [mul_zero]; positivity
  · have : (0:ℝ) < run x i := by exact_mod_cast positive x p i
    field_simp
    exact le_rfl

theorem transfer {x t k : ℕ} (p : 0<x) (h : Set.InjOn (run x) (range t : Set ℕ))
    (m : ∀ i<t, k ≤ (run x i).log2) (n : ℕ) :
    Real.exp (-(cost k / 3)) * v n x ≤ v (n+odds x t) (run x t) :=
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (show spent x t ≤ cost k/3 by linarith only [charged p h m]))) (v_nonneg n x)).trans
    (lower x t n)

theorem persistent {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (t : ℕ) :
    Real.exp (-(cost 0/3)) / x ≤ v (odds x t) (run x t) := by
  have b := transfer (t:=t) (k:=0) p h.injOn (fun _ _ => Nat.zero_le _) 0
  rwa [Nat.zero_add,v,PeriodPath.init,mul_one_div] at b

theorem tailRetention (e : ℝ) (a : 0<e) :
    ∃ K : ℕ, ∀ x t : ℕ, 0<x → Set.InjOn (run x) (range t : Set ℕ) →
      (∀ i<t, K ≤ (run x i).log2) → ∀ n : ℕ,
        (1-e) * v n x ≤ v (n+odds x t) (run x t) := by
  obtain ⟨K,b⟩ := (Q1SparseRun.tail.eventually_lt_const (by linarith : (0:ℝ)<3*e)).exists
  refine ⟨K,fun x t p h m n => ?_⟩
  have u : 1-e ≤ Real.exp (-(cost K/3)) :=
    le_trans (by linarith only [b]) (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right u (v_nonneg n x)).trans (transfer p h m n)

#print axioms charged
#print axioms transfer
#print axioms persistent
#print axioms tailRetention
end
end PeriodSurvival

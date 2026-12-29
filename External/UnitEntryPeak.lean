import UnitEntryBudget
import UnitEntryCompare

/-! One budget for all incoming rows and arbitrary choices of depth.
Early depths admit a separate summable bound on an injective orbit. -/
namespace UnitEntryPeak
open Finset PeriodMoment PeriodPropagation PeriodSpine Q1Retention CrossScale UnitEntry
noncomputable section
variable {x : ℕ}

theorem summable (a : x%2=1) (h : Function.Injective (run x)) :
    Summable (UnitPacking.peak (f x)) ∧
      (∑' i, UnitPacking.peak (f x) i) ≤ 1/(saved*UnitUniform.delta) ∧
      ∀ i, ∀ k ≥ 2, f x i k ≤ UnitPacking.peak (f x) i :=
  UnitPacking.summable saved_pos UnitUniform.delta_pos (UnitEntry.pos a)
    (fun i _ b r => UnitEntry.compare a i b r) (UnitEntryBudget.budget a h)

theorem reciprocal (p : 0<x) (h : Function.Injective (run x)) :
    Summable (fun i => (1:ℝ)/(S^[i] x)) := by
  refine summable_of_sum_le (c:=Q1SparseRun.cost 0) (fun i => by change (0:ℝ) ≤ _; positivity) ?_
  intro I
  have u := Q1SparseRun.finite (x:=x) 0 (I.image fun i => S^[i] x) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨d,_,e⟩ := reach x p i
    exact ⟨orbitPos x p i,⟨d,e⟩,Nat.zero_le _⟩)
  rwa [sum_image (inj p h).injOn] at u

theorem early (a : x%2=1) (i k : ℕ) (b : k<2) :
    f x i k ≤ 2*((1:ℝ)/(S^[i] x)) := by
  have vbound : f x i k ≤ v k (S^[i] x) := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        rw [f]
        exact sub_le_self _ (mul_nonneg
          ((Real.exp_pos _).le.trans (low_one _ (orbitPos x (by omega) i))) (v_nonneg ..))
  apply vbound.trans
  rw [v,mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (PeriodAtom.bound k _).trans
  interval_cases k <;> norm_num

def major (x i : ℕ) := UnitPacking.peak (f x) i + 2*((1:ℝ)/(S^[i] x))

theorem all (a : x%2=1) (h : Function.Injective (run x)) :
    Summable (major x) ∧ ∀ i k, f x i k ≤ major x i := by
  obtain ⟨s,_,u⟩ := summable a h
  refine ⟨s.add ((reciprocal (by omega : 0<x) h).mul_left 2),?_⟩
  intro i k
  by_cases b : 2 ≤ k
  · exact (u i k b).trans (le_add_of_nonneg_right (by positivity))
  exact (early a i k (by omega)).trans (le_add_of_nonneg_left
    ((UnitEntry.pos a i 2).trans (u i 2 le_rfl)))

#print axioms summable
#print axioms all
end
end UnitEntryPeak


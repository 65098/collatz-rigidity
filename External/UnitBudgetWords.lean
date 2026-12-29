import UnitBudgetLayer
import UnitWordKernel

/-! Finite equal-length inverse words are dominated by the Syracuse density.
A zero letter is harmless, since its kernel is identically zero. -/
namespace UnitBudgetWords
open Finset StreamEdge UnitWord
noncomputable section

def op (A : Finset (List ℕ)) (f : ℕ → ℝ) (y : ℕ) :=
  ∑ w ∈ A, kernel w f y

theorem single (n y : ℕ) (E : Finset ℕ) :
    ∑ e ∈ E, kernel [e] (rho n) y ≤ rho (n+1) y := by
  let F := E.filter (fun e => 0 < e)
  refine le_trans ?_ (UnitBudgetLayer.bound n y F (fun _ h => (mem_filter.mp h).2))
  rw [sum_filter]
  unfold F
  rw [sum_filter]
  apply sum_le_sum
  intro e _
  by_cases p : 0 < e
  · rw [if_pos p, kernel_single p]
  rw [if_neg p, show e=0 by omega]
  simp [kernel,legal,Competition.WordClock.valid]

theorem extend (n y : ℕ) (a : List ℕ) (E : Finset ℕ) :
    ∑ e ∈ E, kernel (a ++ [e]) (rho n) y ≤ kernel a (rho (n+1)) y := by
  simp_rw [kernel_append]
  by_cases h : legal y a
  · simp only [kernel, if_pos h, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (single n (endpoint y a) E) (factor_pos ..).le
  simp [kernel,h]

theorem fiber {A : Finset (List ℕ)} (a : List ℕ)
    (h : ∀ w ∈ A, ∃ e, w = a ++ [e]) (n y : ℕ) :
    op A (rho n) y ≤ kernel a (rho (n+1)) y := by
  let last := fun w : List ℕ => (w.drop a.length).headD 0
  have eq : ∀ w ∈ A, a ++ [last w] = w := by
    intro w hw
    obtain ⟨e, rfl⟩ := h w hw
    simp [last]
  have inj : Set.InjOn last A := by
    intro v hv w hw e
    exact (eq v hv).symm.trans ((congrArg (fun t => a ++ [t]) e).trans (eq w hw))
  have r := extend n y a (A.image last)
  rw [sum_image inj] at r
  exact le_trans (le_of_eq (sum_congr rfl (fun w hw => by rw [eq w hw]))) r

theorem prefix_bound {A : Finset (List ℕ)} {d : ℕ}
    (h : ∀ w ∈ A, w.length = d+1) (n y : ℕ) :
    op A (rho n) y ≤ op (A.image (List.take d)) (rho (n+1)) y := by
  unfold op
  rw [← sum_fiberwise_of_maps_to (g := List.take d) (t := A.image (List.take d))
    (fun w hw => mem_image_of_mem _ hw)]
  apply sum_le_sum
  intro a _
  apply fiber
  intro w hw
  obtain ⟨hw,eq⟩ := mem_filter.mp hw
  obtain ⟨e,b⟩ := List.length_eq_one_iff.mp (show (w.drop d).length = 1 by
    rw [List.length_drop,h w hw]; omega)
  exact ⟨e, by rw [← eq, ← b, List.take_append_drop]⟩

theorem bound {A : Finset (List ℕ)} {d : ℕ}
    (h : ∀ w ∈ A, w.length = d) (n y : ℕ) :
    op A (rho n) y ≤ rho (n+d) y := by
  induction d generalizing n A with
  | zero =>
    have u : A ⊆ {[]} := by
      intro w hw
      exact mem_singleton.mpr (List.length_eq_zero_iff.mp (h w hw))
    refine (sum_le_sum_of_subset_of_nonneg (f := fun w => kernel w (rho n) y) u ?_).trans ?_
    · intro w hw _
      simp only [mem_singleton.mp hw, kernel_nil]
      exact StreamEdge.pos ..
    rw [sum_singleton,kernel_nil,Nat.add_zero]
  | succ d ih =>
    rw [show n + (d+1) = n+1+d by omega]
    apply (prefix_bound h n y).trans
    apply ih
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    exact List.length_take_of_le (by rw [h w hw]; omega)

#print axioms single
#print axioms extend
#print axioms fiber
#print axioms prefix_bound
#print axioms bound
end
end UnitBudgetWords

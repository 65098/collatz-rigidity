import UnitBudgetWords

/-! Split a finite table of words at the last letter. The unused part of
the table supplies the complementary contribution without an infinite sum. -/
namespace UnitBudgetCut
open Finset UnitBudgetWords StreamEdge UnitWord
noncomputable section

theorem positive (q y : ℕ) (w : List ℕ) : 0 ≤ kernel w (rho q) y := by
  unfold kernel
  split
  · exact mul_nonneg (factor_pos ..).le (StreamEdge.pos ..)
  · exact le_rfl

theorem subset {A B : Finset (List ℕ)} (h : A ⊆ B) (q y : ℕ) :
    op A (rho q) y ≤ op B (rho q) y :=
  sum_le_sum_of_subset_of_nonneg h (fun w _ _ => positive q y w)

theorem disjoint {C T : Finset (List ℕ)} {h : ℕ}
    (left : ∀ w ∈ C, w.length = h) (right : ∀ w ∈ T, w.length = h+1)
    (apart : ∀ w ∈ T, w.take h ∉ C) (q y : ℕ) :
    op C (rho (q+1)) y + op T (rho q) y ≤ rho (q+(h+1)) y := by
  let U := T.image (List.take h)
  have a : Disjoint C U := by
    apply disjoint_left.mpr
    intro u hu hm
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
    exact apart w hw hu
  have b : ∀ w ∈ C ∪ U, w.length = h := by
    intro w hw
    rcases mem_union.mp hw with z | z
    · exact left w z
    obtain ⟨v,hv,rfl⟩ := mem_image.mp z
    exact List.length_take_of_le (by rw [right v hv]; omega)
  have t := bound b (q+1) y
  rw [op,sum_union a,show q+1+h=q+(h+1) by omega] at t
  exact (add_le_add le_rfl (prefix_bound right q y)).trans t

def residual (D : Finset (List ℕ)) (q h y : ℕ) : ℝ :=
  rho (q+(h+1)) y - op D (rho q) y

theorem residual_nonneg {D : Finset (List ℕ)} {h : ℕ}
    (right : ∀ w ∈ D, w.length = h+1) (q y : ℕ) :
    0 ≤ residual D q h y := sub_nonneg.mpr (bound right q y)

theorem cut {C D E : Finset (List ℕ)} {h : ℕ}
    (left : ∀ w ∈ C, w.length = h) (right : ∀ w ∈ D, w.length = h+1)
    (keep : ∀ w ∈ D, w.take h ∈ C → w ∈ E) (q y : ℕ) :
    op C (rho (q+1)) y ≤ residual D q h y + op E (rho q) y := by
  let p := fun w : List ℕ => w.take h ∈ C
  have a := disjoint (T:=D.filter (fun w => ¬p w)) left
    (fun w hw => right w (mem_filter.mp hw).1) (fun _ hw => (mem_filter.mp hw).2) q y
  have b := subset (show D.filter p ⊆ E from fun w hw =>
    keep w (mem_filter.mp hw).1 (mem_filter.mp hw).2) q y
  have d := sum_filter_add_sum_filter_not D p (fun w => kernel w (rho q) y)
  unfold residual
  unfold op at a b ⊢
  linarith only [a,b,d]

#print axioms disjoint
#print axioms residual_nonneg
#print axioms cut
end
end UnitBudgetCut

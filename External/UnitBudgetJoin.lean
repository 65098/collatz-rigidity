import UnitBudgetCut

/-! Group words by their common initial segment, then charge the loss
at each segment to the same nonnegative residual. -/
namespace UnitBudgetJoin
open Finset UnitBudgetWords StreamEdge UnitWord UnitBudgetCut
noncomputable section

def tails (A : Finset (List ℕ)) (a : List ℕ) :=
  (A.filter (fun w => w.take a.length = a)).image (List.drop a.length)

theorem mem_tails {A : Finset (List ℕ)} {a v : List ℕ} :
    v ∈ tails A a ↔ a ++ v ∈ A := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨p,t⟩ := mem_filter.mp hw
    rwa [show a ++ w.drop a.length = w by
      exact (congrArg (fun u => u ++ w.drop a.length) t.symm).trans
        (List.take_append_drop a.length w)]
  · intro h
    exact mem_image.mpr ⟨a ++ v, mem_filter.mpr ⟨h,by simp⟩, by simp⟩

theorem group {A P : Finset (List ℕ)} {m : ℕ}
    (pre : ∀ a ∈ P, a.length = m) (h : ∀ w ∈ A, w.take m ∈ P)
    (f : ℕ → ℝ) (y : ℕ) :
    op A f y = ∑ a ∈ P, kernel a (op (tails A a) f) y := by
  unfold op
  rw [← sum_fiberwise_of_maps_to (g := List.take m) (t := P) h]
  refine sum_congr rfl ?_
  intro a ha
  rw [← pre a ha]
  let V := A.filter (fun w => w.take a.length = a)
  have p : ∀ w ∈ V, a ++ w.drop a.length = w := by
    intro w hw
    exact (congrArg (fun u => u ++ w.drop a.length) (mem_filter.mp hw).2.symm).trans
      (List.take_append_drop a.length w)
  have inj : Set.InjOn (List.drop a.length : List ℕ → List ℕ) V := by
    intro v hv w hw e
    exact (p v hv).symm.trans ((congrArg (fun t => a ++ t) e).trans (p w hw))
  conv_rhs => unfold kernel
  split
  · simp only [tails,mul_sum]
    rw [sum_image (by exact inj)]
    refine sum_congr rfl ?_
    intro w hw
    conv_lhs => rw [← p w hw,kernel_concat]
    unfold kernel
    split <;> rfl
  · apply sum_eq_zero
    intro w hw
    rw [← p w hw,kernel_concat]
    unfold kernel
    split <;> first | rfl | contradiction

theorem join {A B P D : Finset (List ℕ)} {m h : ℕ}
    (pre : ∀ a ∈ P, a.length = m)
    (left : ∀ w ∈ A, w.length = m+h ∧ w.take m ∈ P)
    (right : ∀ w ∈ B, w.take m ∈ P)
    (center : ∀ w ∈ D, w.length = h+1)
    (keep : ∀ a ∈ P, ∀ w ∈ D, a ++ w.take h ∈ A → a ++ w ∈ B) (q y : ℕ) :
    op A (rho (q+1)) y - op B (rho q) y ≤ op P (residual D q h) y := by
  rw [group pre (fun w hw => (left w hw).2),group pre right,← sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  have len : ∀ v ∈ tails A a, v.length = h := by
    intro v hv
    have e := (left _ (mem_tails.mp hv)).1
    rw [List.length_append,pre a ha] at e
    omega
  have c := cut (E := tails B a) len center (fun w hw x =>
    mem_tails.mpr (keep a ha w hw (mem_tails.mp x))) q (endpoint y a)
  by_cases l : legal y a
  · simp only [kernel, if_pos l, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr c) (factor_pos ..).le
  · simp [kernel,l]

#print axioms mem_tails
#print axioms group
#print axioms join
end
end UnitBudgetJoin


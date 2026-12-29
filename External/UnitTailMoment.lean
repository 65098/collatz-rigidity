import SyracuseBalance

/-! Finite geometric moment bounds, without a countably infinite word space. -/
namespace UnitTail
open Finset
noncomputable section

theorem geom {t : ℝ} (p : 0 ≤ t) (q : t < 2) (N : ℕ) :
    (∑ i ∈ range N, (t/2)^(i+1)) ≤ t/(2-t) := by
  have b : 0 < 2-t := by linarith
  induction N with
  | zero => simpa using (div_nonneg p b.le)
  | succ N ih =>
    rw [sum_range_succ',pow_one]
    simp_rw [pow_succ (t/2) (_ + 1)]
    rw [← sum_mul]
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right ih (by positivity)) _)
    exact le_of_eq (by field_simp; ring)

def words (A : Finset (List ℕ)) (j : ℕ) : Prop :=
  ∀ w ∈ A, w.length = j ∧ ∀ a ∈ w, 0 < a

theorem moment {A : Finset (List ℕ)} {j : ℕ} {t : ℝ}
    (h : words A j) (p : 0 ≤ t) (q : t < 2) :
    (∑ w ∈ A, (t/2)^w.sum) ≤ (t/(2-t))^j := by
  have z : 0 < 2 - t := by linarith
  induction j generalizing A with
  | zero =>
    have sub : A ⊆ {[]} := by
      intro w hw
      exact mem_singleton.mpr (List.length_eq_zero_iff.mp (h w hw).1)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f := fun w : List ℕ => (t/2)^w.sum)
      sub (fun _ _ _ => by positivity))
    simp
  | succ j ih =>
    let f : List ℕ → ℕ × List ℕ := fun w => (w.headD 0 - 1, w.tail)
    let T := A.image List.tail
    let N := A.sup (fun w => w.headD 0)
    have valid : words T j := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨l,r⟩ := h x hx
      cases x with
      | nil => simp at l
      | cons a x => exact ⟨by simpa using l, fun b hb => r b (List.mem_cons_of_mem _ hb)⟩
    have peel (w : List ℕ) (hw : w ∈ A) : ((f w).1 + 1) :: (f w).2 = w := by
      obtain ⟨l,r⟩ := h w hw
      cases w with
      | nil => simp at l
      | cons a w =>
        have hp := r a (by simp)
        simp [f,Nat.sub_add_cancel hp]
    have inj : Set.InjOn f A := by
      intro u hu v hv e
      exact (peel u hu).symm.trans ((congrArg (fun a : ℕ × List ℕ =>
        (a.1+1) :: a.2) e).trans (peel v hv))
    have sub : A.image f ⊆ range N ×ˢ T := by
      intro u hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      obtain ⟨l,r⟩ := h w hw
      have big : w.headD 0 ≤ N := le_sup (f := fun w => w.headD 0) hw
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,mem_image_of_mem List.tail hw⟩
      cases w with
      | nil => simp at l
      | cons a w =>
        have hp := r a (by simp)
        simp [f] at big ⊢
        omega
    let g : ℕ × List ℕ → ℝ := fun z => (t/2)^(z.1+1) * (t/2)^z.2.sum
    calc
      _ = ∑ z ∈ A.image f, g z := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro w hw
        have e := congrArg List.sum (peel w hw)
        rw [List.sum_cons] at e
        rw [←e,pow_add]
      _ ≤ ∑ z ∈ range N ×ˢ T, g z :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold g; positivity)
      _ = (∑ i ∈ range N, (t/2)^(i+1)) * ∑ w ∈ T, (t/2)^w.sum := by
        rw [sum_product,sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
      _ ≤ _ := by
        rw [pow_succ' (t/(2-t))]
        exact mul_le_mul (geom p q N) (ih valid)
          (sum_nonneg fun _ _ => by positivity) (by positivity)

#print axioms geom
#print axioms moment
end
end UnitTail

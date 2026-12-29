import PlasmaMerge

/-! Truncation error for two finite rows with possibly different cutoffs. -/
namespace PlasmaOuter
open Finset PlasmaMerge
noncomputable section

def window (U : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ) (H : ℕ) : ℝ :=
  ∑ y ∈ U.image f with y ≤ H, (row U a f y)^2

theorem total (U : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ) :
    ∑ y ∈ U.image f, row U a f y = ∑ x ∈ U, a x :=
  sum_fiberwise_of_maps_to (g:=f) (fun _ hx => mem_image_of_mem f hx) _

variable {U : Finset ℕ} {a : ℕ → ℝ} {f g : ℕ → ℕ} {H K : ℕ} {ε B : ℝ}

theorem tail (ha : ∀ x ∈ U, 0 ≤ a x) (he : 0 ≤ ε)
    (hf : ∀ y ∈ U.image f, H < y → row U a f y ≤ ε) :
    0 ≤ energy U a f - window U a f H ∧
      energy U a f - window U a f H ≤ ε * ∑ x ∈ U, a x := by
  have r (y) : 0 ≤ row U a f y :=
    sum_nonneg fun x hx => ha x (mem_filter.mp hx).1
  unfold energy window
  rw [← sum_filter_add_sum_filter_not (U.image f) (fun y => y ≤ H)
    (fun y => (row U a f y)^2),add_sub_cancel_left]
  refine ⟨sum_nonneg fun y _ => sq_nonneg _,?_⟩
  rw [← total U a f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => ¬y ≤ H) (U.image f))
      (fun y _ _ => r y)) he)
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨mem,out⟩ := mem_filter.mp hy
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hf y mem (lt_of_not_ge out)) (r y)

theorem error (ha : ∀ x ∈ U, 0 ≤ a x) (he : 0 ≤ ε)
    (hf : ∀ y ∈ U.image f, H < y → row U a f y ≤ ε)
    (hg : ∀ y ∈ U.image g, K < y → row U a g y ≤ ε) :
    |(energy U a g - energy U a f) - (window U a g K - window U a f H)| ≤
      ε * ∑ x ∈ U, a x := by
  obtain ⟨f₀,f₁⟩ := tail ha he hf
  obtain ⟨g₀,g₁⟩ := tail ha he hg
  exact abs_le.mpr ⟨by linarith only [f₁,g₀],by linarith only [g₁,f₀]⟩

theorem error_budget (ha : ∀ x ∈ U, 0 ≤ a x) (he : 0 ≤ ε)
    (hb : ∑ x ∈ U, a x ≤ B)
    (hf : ∀ y ∈ U.image f, H < y → row U a f y ≤ ε)
    (hg : ∀ y ∈ U.image g, K < y → row U a g y ≤ ε) :
    |(energy U a g - energy U a f) - (window U a g K - window U a f H)| ≤ ε * B :=
  (error ha he hf hg).trans (mul_le_mul_of_nonneg_left hb he)

theorem mergers (n : ℕ) (ha : ∀ x ∈ U, 0 ≤ a x) (he : 0 ≤ ε)
    (hf : ∀ y ∈ U.image f, 3^n < y → row U a f y ≤ ε)
    (hg : ∀ y ∈ U.image (g ∘ f), 3^n < y → row U a (g ∘ f) y ≤ ε) :
    |(∑ x ∈ U, ∑ z ∈ U, if f x ≠ f z ∧ g (f x) = g (f z) then a x * a z else 0) -
      (window U a (g ∘ f) (3^n) - window U a f (3^n))| ≤ ε * ∑ x ∈ U, a x := by
  rw [← increment]
  exact error ha he hf hg

#print axioms total
#print axioms tail
#print axioms error
#print axioms error_budget
#print axioms mergers
end
end PlasmaOuter

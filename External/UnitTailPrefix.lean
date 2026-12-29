import UnitTailCube

/-! Prefix tails on finite positive words, with an unrestricted suffix. -/
namespace UnitTail
open Finset Filter Topology
noncomputable section
variable {A : Finset (List ℕ)} {i j B : ℕ}

theorem take_mass (h : words A i) (j : ℕ) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ ∑ u ∈ A.image (List.take j), (1/2:ℝ)^u.sum := by
  let T := A.image (List.take j)
  let D := A.image (List.drop j)
  let f : List ℕ → List ℕ × List ℕ := fun w => (w.take j,w.drop j)
  have good : words D (i-j) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨l,p⟩ := h w hw
    exact ⟨by rw [List.length_drop,l],fun a ha => p a (List.mem_of_mem_drop ha)⟩
  have d : (∑ w ∈ D, (1/2:ℝ)^w.sum) ≤ 1 := by
    simpa [show (2:ℝ)-1=1 by norm_num] using moment (t:=1) good (by norm_num) (by norm_num)
  have inj : Set.InjOn f A := by
    intro w _ z _ e
    have m := congrArg (fun a : List ℕ × List ℕ => a.1 ++ a.2) e
    simpa [f] using m
  have sub : A.image f ⊆ T ×ˢ D := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hw,mem_image_of_mem _ hw⟩
  let g : List ℕ × List ℕ → ℝ := fun a => (1/2:ℝ)^a.1.sum * (1/2:ℝ)^a.2.sum
  calc
    _ = ∑ z ∈ A.image f, g z := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro w _
      have e := congrArg List.sum (List.take_append_drop j w)
      rw [List.sum_append] at e
      rw [←e,pow_add]
    _ ≤ ∑ z ∈ T ×ˢ D, g z :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold g; positivity)
    _ ≤ _ := by
      rw [sum_product]
      apply sum_le_sum
      intro w _
      change (∑ z ∈ D, (1/2:ℝ)^w.sum * (1/2:ℝ)^z.sum) ≤ _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) d

theorem prefix_tail (h : words A i) (l : j ≤ i)
    (b : ∀ w ∈ A, 21*j + 10*B ≤ 10*(w.take j).sum ∨
        10*(w.take j).sum + 10*B ≤ 19*j) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ 2 * (40/41:ℝ)^B * (999/1000)^j := by
  apply (take_mass h j).trans
  apply both
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨m,p⟩ := h w hw
    exact ⟨List.length_take_of_le (by omega),fun a ha => p a (List.mem_of_mem_take ha)⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact b w hw

theorem geometric (i : ℕ) : (∑ j ∈ range i, (999/1000:ℝ)^j) ≤ 1000 := by
  suffices (∑ j ∈ range i, (999/1000:ℝ)^j) ≤ 1000 - 1000*(999/1000:ℝ)^i from
    this.trans (sub_le_self _ (by positivity))
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ,pow_succ]; linarith only [ih]

theorem cutoff : 2 * (40/41:ℝ)^500 * 1000 ≤ 1/2 := by
  have a : (40/41:ℝ)^500 ≤ (4/5:ℝ)^50 := by
    rw [show 500 = 10*50 by decide,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 1000)).trans (by norm_num)

#print axioms take_mass
#print axioms prefix_tail
#print axioms geometric
#print axioms cutoff
end
end UnitTail

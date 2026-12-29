import FloorPrefixOdd

/-! Halve the even inputs and use strong induction on the prefix height. -/
namespace FloorPrefixAll
open Finset CrossScale EventualMinimum FloorAtomTail

theorem half {z : ℕ} (e : z%2=0) : minimum (z/2)=minimum z := by
  have h : T z = z/2 := by unfold T; rw [if_pos e]
  have m : minimum (z/2) ≤ z/2 := min_le _ 0
  rw [EventualDensity.step z,h,min_eq_right (by omega)]

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {X b : ℕ} {Z : Finset ℕ}, good b →
    (∀ z ∈ Z, 0<z ∧ z≤X ∧ minimum z=b) → (Z.card:ℝ) ≤ (C:ℝ)*X*mass b := by
  obtain ⟨C,pos,c⟩ := FloorPrefixOdd.bound
  refine ⟨2*C,by positivity,?_⟩
  intro X b Z u t
  induction X using Nat.strong_induction_on generalizing Z with
  | h X ih =>
    by_cases p : 1 ≤ X
    · let A := Z.filter (fun z => z%2=1)
      let B := Z.filter (fun z => ¬z%2=1)
      let g (z : ℕ) := z/2
      have v := c (Z:=A) p u (by
        intro z hz
        obtain ⟨h,q⟩ := mem_filter.mp hz
        exact ⟨q,(t z h).2⟩)
      have w := ih (X/2) (by omega) (Z:=B.image g) (by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        obtain ⟨h,q⟩ := mem_filter.mp hz
        obtain ⟨o,l,m⟩ := t z h
        unfold g
        exact ⟨by omega,by omega,(half (by omega : z%2=0)).trans m⟩)
      have j : Set.InjOn g (↑B : Set ℕ) := by
        intro z hz y hy e
        have h := (mem_filter.mp hz).2
        have r := (mem_filter.mp hy).2
        unfold g at e
        omega
      rw [card_image_of_injOn j] at w
      have a : A.card + B.card = Z.card := card_filter_add_card_filter_not ..
      rw [←a]
      push_cast at w ⊢
      have d : 2*((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
      have f := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) C)) (positive b)
      linarith only [v,w,f]
    have z : Z = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨a,b,_⟩ := t x hx
      omega
    simp [z,show X=0 by omega]

#print axioms half
#print axioms bound
end FloorPrefixAll

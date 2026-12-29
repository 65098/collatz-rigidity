import FloorPrefixUnit

/-! An odd multiple of three and its translate have the same permanent
minimum if that minimum is a 3-adic unit. Count the two families separately. -/
namespace FloorPrefixOdd
open Finset CrossScale EventualMinimum FloorAtomTail

theorem move {z b : ℕ} (o : z%2=1) (r : z%3=0) (m : minimum z=b) (u : b%3≠0) :
    minimum (4*z+1)=b := by
  have h : minimum z ≤ z := min_le z 0
  have f : minimum (T z)=b := by
    rw [EventualDensity.step z] at m h
    omega
  have p : T (4*z+1) = 6*z+2 := by unfold T; split <;> omega
  have t : T (6*z+2) = 3*z+1 := by unfold T; split <;> omega
  have s : T (3*z+1) = T z := by unfold T; split_ifs <;> omega
  rw [EventualDensity.step,p,EventualDensity.step,t,EventualDensity.step,s,f]
  omega

theorem transfer {C : ℕ}
    (c : ∀ {X b : ℕ} {Z : Finset ℕ}, 1 ≤ X →
      (∀ z ∈ Z, z%2=1 ∧ z%3≠0 ∧ z≤X ∧ minimum z=b) → (Z.card:ℝ) ≤ (C:ℝ)*X*mass b)
    {X b : ℕ} {Z : Finset ℕ} (p : 1 ≤ X) (u : b%3≠0)
    (t : ∀ z ∈ Z, z%2=1 ∧ z≤X ∧ minimum z=b) :
    (Z.card:ℝ) ≤ ((6*C:ℕ):ℝ)*X*mass b := by
  let A := Z.filter (fun z => z%3≠0)
  let B := Z.filter (fun z => ¬z%3≠0)
  let g (z : ℕ) := 4*z+1
  have v := c (Z:=A) (b:=b) p (by
    intro z hz
    obtain ⟨h,q⟩ := mem_filter.mp hz
    exact ⟨(t z h).1,q,(t z h).2⟩)
  have w := c (Z:=B.image g) (b:=b) (show 1 ≤ 5*X by omega) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨h,q⟩ := mem_filter.mp hz
    obtain ⟨o,l,m⟩ := t z h
    unfold g
    exact ⟨by omega,by omega,by omega,move o (by omega) m u⟩)
  have j : Set.InjOn g (↑B : Set ℕ) := by
    intro z _ y _ e
    unfold g at e
    omega
  rw [card_image_of_injOn j] at w
  have a : A.card + B.card = Z.card := card_filter_add_card_filter_not ..
  rw [←a]
  push_cast at w ⊢
  linarith only [v,w]

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {X b : ℕ} {Z : Finset ℕ}, 1 ≤ X → good b →
    (∀ z ∈ Z, z%2=1 ∧ z≤X ∧ minimum z=b) → (Z.card:ℝ) ≤ (C:ℝ)*X*mass b := by
  obtain ⟨C,p,c⟩ := FloorPrefixUnit.bound
  exact ⟨6*C,by positivity,fun l u t => transfer c l u.2.1 t⟩

#print axioms move
#print axioms bound
end FloorPrefixOdd

-- Lean 4.30.0-rc2. The diameter bound holds also WITHIN each side.
import ForestQuietSplit
import IslandPortRatioQuietSpread
namespace IslandPortRatioQuietDiameter
open IslandPortRatioPalette ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical GuardLinkQuietGrid GuardLinkQuietActive
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
theorem whole {L : ℕ → ℤ} {D : ℤ} (P : A.Nonempty) (Q : B.Nonempty)
    (t : ∀ x∈A,∀ y∈B,|L x-L y|<D)
    (s : (∀ x∈A,∀ y∈B,L x≤L y) ∨ (∀ x∈A,∀ y∈B,L y≤L x))
    (X : x∈A∪B) (Y : y∈A∪B) : |L x-L y|<D := by
  obtain ⟨p,U⟩ := P
  obtain ⟨q,V⟩ := Q
  rcases mem_union.mp X with m|m <;> rcases mem_union.mp Y with l|l
  · have a := abs_lt.mp (t x m q V)
    have b := abs_lt.mp (t y l q V)
    rw [abs_lt]
    rcases s with s|s <;> have := s x m q V <;> have := s y l q V <;> omega
  · exact t x m y l
  · rw [abs_sub_comm];exact t y l x m
  have a := abs_lt.mp (t p U x m)
  have b := abs_lt.mp (t p U y l)
  rw [abs_lt]
  rcases s with s|s <;> have := s p U x m <;> have := s p U y l <;> omega

theorem diameter (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (M : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (X : x∈A∪B) (Y : y∈A∪B) :
    let L := potential f r a O T w i j
    |L x-L y| < weight (F f a) O T w i := by
  intro L
  obtain ⟨s,S,t,U,_⟩ := id h
  refine whole (L:=L) ⟨s,S⟩ ⟨t,U⟩ (fun x e y z =>
    IslandPortRatioQuietSpread.band p g k M b c (u e) (v z) (every p g u v H e z h)) ?_ X Y
  rcases ForestQuietSplit.split p g k R M l b c u v H h with ⟨_,r⟩|⟨_,r|r⟩
  · exact Or.inl fun x e y z => (r x e y z).le
  · exact Or.inl fun x e y z => (r x e y z).le
  exact Or.inr fun x e y z => (r x e y z).le
#print axioms diameter
end
end IslandPortRatioQuietDiameter

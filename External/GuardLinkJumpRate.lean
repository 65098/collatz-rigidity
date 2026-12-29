-- Lean 4.30.0-rc2. Explicit linear-GuardLinkJumpGrid.size family of actual arm labels.
import GuardLinkJumpGrid
namespace GuardLinkJumpRate
open GuardLinkJumpSafe GuardLinkJumpMove GuardLinkJumpBox GuardLinkJumpBatch GuardLinkJumpGrid
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPoolMatch
open IslandPortRatioPalette IslandPortRatioRelay Finset Classical
noncomputable section
variable {n : ℕ} {P : Pair n}
def width (n : ℕ) := height n/100
theorem family (h : 2^128≤n) (p : real P) :
    ∃ O T, n/2^37 < #{i : Arm n | Box P O T (width n) i} ∧
    (∀ Q x y X Y d,rule P Q x y X Y d → 3*width n≤d →
      ∀ i j : Arm n,Box P O T (width n) i → Box P O T (width n) j →
      changeAt P Q x y X Y i.1 i.2 →
      (changeAt P Q x y X Y j.1 j.2 ↔
      weight P O T (width n) i*(slot P x y j.1 j.2).Y =
      weight P O T (width n) j*(slot P x y i.1 i.2).Y)) ∧
    ∀ x y (z : ℤ),let f := fun i : Arm n => project (slot P x y i.1 i.2)
    (∀ i,Box P O T (width n) i → f i (z+2^(8*height n))=f i z) ∨
    (∀ i,Box P O T (width n) i → f i (z-2^(8*height n))=f i z) := by
  have b : (n+2)^6 ≤ 64*(n+1)^6 := by
    have := Nat.pow_le_pow_left (show n+2≤2*(n+1) by omega) 6
    rwa [mul_pow] at this
  have l : GuardLinkJumpGrid.size n (width n) ≤ 384000 := by
    unfold GuardLinkJumpGrid.size
    apply Nat.div_lt_iff_lt_mul (by omega : 0<width n+1) |>.mpr
    unfold width height
    omega
  have r : GuardLinkJumpGrid.size n (width n)^2*(n/2^37)<(n+1)*2 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2))
    omega
  obtain ⟨O,T,t⟩ := large p r
  refine ⟨O,T,t,fun _ _ _ _ _ _ a v _ _ g e => test a v g e,?_⟩
  have k : 100≤(n+1)^6 := Nat.le_trans (by omega : 100≤n+1)
    (Nat.le_self_pow (by decide) _)
  exact fun x y z => flat h p x y z (by unfold width cut height;omega) O T
#print axioms family
end
end GuardLinkJumpRate

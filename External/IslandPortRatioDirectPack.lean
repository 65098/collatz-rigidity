-- Lean 4.30.0-rc2. One common terminal budget for the full family of ladders.
import IslandPortRatioDirectAvoid
namespace IslandPortRatioDirectPack
open ForestGateFamily StripPreSpan Finset Classical GuardDualTable StripNearTest StripFuzzySpan
open IslandPortRatioDirectCost IslandPortRatioDirectAvoid GuardDualSlope Filter GateTest
noncomputable section
variable {n : ℕ}
def sizeN (n : ℕ) := cap n / ((n+1)*2)
def vals (D : Data n) := (univ : Finset (Fin (n+1) × Bool)).image fun p => out D p.1 p.2
def Pool (D : ℕ → Data n) :=
  (∀ i<sizeN n,Ok (D i) ∧ GuardDualLift.Long (D i)) ∧
  ∀ i<sizeN n,∀ j<sizeN n,i≠j → ∀ l b k c,
    ¬Around (out (D i) l b) (out (D j) k c) (tol n)
theorem pack (a : Ready n) : ∃ D : ℕ → Data n, Pool D := by
  let R := fun z v => z∈shell n → v∈shell n → ¬Around z v (tol n)
  have choose (U : Finset ℕ) (u : U.card≤cap n) :
      ∃ D : Data n, (Ok D ∧ GuardDualLift.Long D) ∧ (vals D).card≤(n+1)*2 ∧
        ∀ y∈U,∀ z∈vals D,R y z := by
    obtain ⟨D,o,l,g⟩ := a.2 (U∩shell n) inter_subset_right ((card_le_card inter_subset_left).trans u)
    refine ⟨D,⟨o,l⟩,card_image_le.trans (by simp),?_⟩
    intro y Y z Z e _
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp Z
    exact g y (mem_inter.mpr ⟨Y,e⟩) j b
  obtain ⟨D,d,h⟩ := ForestPoolPack.pack vals (fun D : Data n => Ok D ∧ GuardDualLift.Long D) R
    (fun _ _ g p q e => g q p ⟨e.2,e.1⟩) (sizeN n) ((n+1)*2) (cap n)
    (by unfold sizeN;rw [mul_comm];exact Nat.mul_div_le ..) choose
  refine ⟨D,d,?_⟩
  intro i I j J ne l b k c
  exact h i I j J ne _ (mem_image.mpr ⟨(l,b),mem_univ _,rfl⟩)
    _ (mem_image.mpr ⟨(k,c),mem_univ _,rfl⟩)
    (StripPoolFour.inside a.1 (d i I).1 l b) (StripPoolFour.inside a.1 (d j J).1 k c)
theorem gap (n : ℕ) : 2^ForestTernaryCut.bits n <
    (sizeN n+1)*((n+1)*2)*bill n*64 := by
  have v : cap n < (sizeN n+1)*((n+1)*2) :=
    by unfold sizeN;rw [mul_comm (cap n / _ + 1)];exact Nat.lt_mul_div_succ _ (by positivity)
  have l : StripPreSpan.K n < (cap n+1)*bill n :=
    by rw [mul_comm (cap n+1)];exact Nat.lt_mul_div_succ _ (by unfold bill ticks;positivity)
  unfold ForestTernaryCut.bits
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (l.trans_le (Nat.mul_le_mul_right _ v)) (by decide)
#print axioms pack
#print axioms gap
end
end IslandPortRatioDirectPack

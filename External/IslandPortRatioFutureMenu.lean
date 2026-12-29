-- Lean 4.30.0-rc2. Any prescribed menu of labels costs once for all columns, arms and suffix times.
import IslandPortRatioFutureAvoid
namespace IslandPortRatioFutureMenu
open ForestGateFamily StripPreSpan Finset Classical GuardDualTable StripNearTest StripFuzzySpan
open IslandPortRatioDirectCost IslandPortRatioFutureAvoid GuardDualSlope Filter GateTest
open IslandPortRatioDirectPack GuardLinkOrbitTail GuardLinkOrbitCover ForestTernaryCut
open CrossScale GuardLinkFlowReal
noncomputable section
variable {n k : ℕ}
theorem pack (a : Ready n) : ∃ D : ℕ → Data n, Pool D ∧ ∀ i<sizeN n,Stable (D i) := by
  let R := fun z v => z∈shell n → v∈shell n → ¬Around z v (tol n)
  have choose (U : Finset ℕ) (u : U.card≤cap n) :
      ∃ D : Data n, (Ok D ∧ GuardDualLift.Long D ∧ Stable D) ∧ (vals D).card≤(n+1)*2 ∧
        ∀ y∈U,∀ z∈vals D,R y z := by
    obtain ⟨D,⟨o,l,g⟩,s⟩ := a.2 (U∩shell n) inter_subset_right ((card_le_card inter_subset_left).trans u)
    refine ⟨D,⟨o,l,s⟩,card_image_le.trans (by simp),?_⟩
    intro y Y z Z e _
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp Z
    exact g y (mem_inter.mpr ⟨Y,e⟩) j b
  obtain ⟨D,d,h⟩ := ForestPoolPack.pack vals (fun D : Data n => Ok D ∧ GuardDualLift.Long D ∧ Stable D) R
    (fun _ _ g p q e => g q p ⟨e.2,e.1⟩) (sizeN n) ((n+1)*2) (cap n)
    (by unfold sizeN;rw [mul_comm];exact Nat.mul_div_le ..) choose
  refine ⟨D,⟨fun i I => ⟨(d i I).1,(d i I).2.1⟩,?_⟩,fun i I => (d i I).2.2⟩
  intro i I j J ne l b k c
  exact h i I j J ne _ (mem_image.mpr ⟨(l,b),mem_univ _,rfl⟩)
    _ (mem_image.mpr ⟨(k,c),mem_univ _,rfl⟩)
    (StripPoolFour.inside a.1 (d i I).1 l b) (StripPoolFour.inside a.1 (d j J).1 k c)
def Reads (n k z w : ℕ) := z∈shell n ∧ ∃ x d,Tail n k x z d ∧ label (bits n) x d=w
def Escapes (n k : ℕ) := ∀ V : Finset ℕ,V.card≤cap n →
  ∃ D : Data n, Ok D ∧ GuardDualLift.Long D ∧ Stable D ∧ ∀ j b,
    (∃ h d,h+d=clock D j b ∧ bits n≤d ∧
      Tail n k (run (source D j b) h) (GuardDualSlope.out D j b) d) ∧
    ∀ x d,Tail n k x (GuardDualSlope.out D j b) d → x/2^(d-bits n)∉V
theorem escape (a : Ready n) (s : k≤height n) (p : 2^height n<3^k)
    (r : 3^k+2^bits n*k≤2^bits n*(tol n-1)) : Escapes n k := by
  intro V v
  let H := V.filter fun w => ∃ z,Reads n k z w
  choose! Z t using fun w (m : w∈H) => (mem_filter.mp m).2
  have b : H.image Z ⊆ shell n := by
    intro z u
    obtain ⟨w,m,rfl⟩ := mem_image.mp u
    exact (t w m).1
  obtain ⟨D,⟨o,l,g⟩,stable⟩ := a.2 _ b (card_image_le.trans ((card_filter_le ..).trans v))
  have A : bits n≤height n := by
    have := (StripPoolRates.room a.1).1
    unfold bits StripPreSpan.g;omega
  refine ⟨D,o,l,stable,?_⟩
  intro j c
  constructor
  · obtain ⟨x,d,e,L⟩ := realTail a.1 o j c (show k≤2*height n by omega)
    exact ⟨x,d,e,(ForestTailBlock.read L p A).1,L⟩
  intro x d L
  rw [←(ForestTailBlock.read L p A).2.1]
  intro m
  have w : label (bits n) x d∈H :=
    mem_filter.mpr ⟨m,_,StripPoolFour.inside a.1 o j c,x,d,L,rfl⟩
  obtain ⟨y,u,R,e⟩ := (t _ w).2
  exact IslandPortRatioDirectDigits.separate R L (g _ (mem_image_of_mem Z w) j c) r e
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧ (∀ i<sizeN n, Stable (D i)) ∧ IslandPortRatioDirectDigits.Digits D k := by
  apply (IslandPortRatioFutureAvoid.forced bad).mono
  intro n a
  obtain ⟨D,h,good⟩ := pack a
  obtain ⟨k,b,p,q,r⟩ := IslandPortRatioDirectDigits.digits a.1 h
  obtain ⟨m,_,u,v,c⟩ := ForestTernaryCut.cut a.1
  have e : k=m := by
    rcases lt_trichotomy k m with z|z|z
    · have t := Nat.pow_le_pow_right (by decide : 0<3) z
      rw [pow_succ'] at t;omega
    · exact z
    have t := Nat.pow_le_pow_right (by decide : 0<3) z
    rw [pow_succ'] at t;omega
  subst m
  exact ⟨a,k,b,p,q,escape a b p c,D,h,good,r⟩
#print axioms forced
end
end IslandPortRatioFutureMenu

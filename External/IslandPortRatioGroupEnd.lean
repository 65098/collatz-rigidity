-- Lean 4.30.0-rc2. Many different parents keep disjoint output sets up to the common clock B.
import IslandPortRatioGroupResult
namespace IslandPortRatioGroupEnd
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
open IslandPortRatioGroupTree IslandPortRatioFutureAvoid IslandPortRatioGroupCount
open IslandPortRatioGroupDelay Filter GateTest IslandPortRatioDirectDigits
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
open IslandPortRatioGroupLink IslandPortRatioGroupResult StripNearTest
def level (n : ℕ) := 7915*height n/10000
theorem horizon (a : 2^128≤n) :
    IslandPortRatioGroupDelay.span n (height n)≤radius n (level n) ∧ radius n (level n)≤2^(height n-1) := by
  have d := (bounds a).1
  have u := (StripPoolRates.room a).1
  have m : height n≤2^E n := by
    have := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at this;omega
  unfold IslandPortRatioGroupDelay.span radius capacity tol
  rw [←pow_add]
  constructor
  · apply (Nat.mul_le_mul_right _ m).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold g level;omega
  apply Nat.pow_le_pow_right (by decide)
  unfold g level;omega
set_option maxHeartbeats 500000 in
theorem finish (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (h : Structure D V F G) :
    Independent D V F (level n) (2^(791*height n/1000)) 100 := by
  have d := (bounds a).1
  have t := (StripPoolRates.room a).1
  have m : radius n (low n)≤radius n (level n) := by
    apply Nat.mul_le_mul_left
    unfold capacity
    exact Nat.pow_le_pow_right (by decide) (by unfold low level;omega)
  have l : Linked D V F (level n) := fun i I j J e k b =>
    ((link a o h).1 i I j J e k b).trans (Nat.add_le_add_left m _)
  have q : Far D V (level n) (2^(791*height n/1000)) := by
    apply far o h.1
    apply lt_of_le_of_lt (IslandPortRatioGroupTree.price a _)
    have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have e := (Nat.mul_le_mul_left _ f).trans_lt h.2.1
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    rw [←pow_succ']
    apply lt_of_le_of_lt _ (show sizeN n<2*V.card by omega)
    apply le_trans _ (many a)
    apply Nat.pow_le_pow_right (by decide)
    unfold level g;omega
  obtain ⟨f,p,c⟩ := IslandPortRatioGroupTree.lift l q
  refine ⟨f,p,?_⟩
  intro i I j J ne
  refine ⟨(c i I j J ne).1,?_⟩
  intro x X e y Y u k b z w
  have v := (c i I j J ne).2 x X e y Y u k b z w
  refine ⟨v,?_⟩
  intro t T eq
  have A := mem_range.mp (h.1 X)
  have C := mem_range.mp (h.1 Y)
  have s := StripPoolFour.inside a (o.1 x A).1 k b
  have g := StripPoolFour.inside a (o.1 y C).1 z w
  have H : run (out (D x) k b) (height n)=run (out (D y) z w) (height n) := by
    rw [←Nat.add_sub_of_le (show t≤height n by omega),shifted,shifted,eq]
  have b0 := horizon a
  have b1 := b0.1.trans b0.2
  have E0 := le_antisymm (oddOrder a le_rfl b1 s g (r y C z w) H)
    (oddOrder a le_rfl b1 g s (r x A k b) H.symm)
  exact v ⟨(ForestStableFiber.near a le_rfl (r y C z w) H E0).trans (Nat.add_le_add_left b0.1 _),
    (ForestStableFiber.near a le_rfl (r x A k b) H.symm E0.symm).trans (Nat.add_le_add_left b0.1 _)⟩
#print axioms finish
end
end IslandPortRatioGroupEnd

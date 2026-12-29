-- Lean 4.30.0-rc2. Same-clock encounters of selected groups; no common parity assumption.
import IslandPortRatioGroupTree
import ForestStableDelay
namespace IslandPortRatioGroupDelay
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
open StripNearTest IslandPortRatioGroupTree IslandPortRatioFutureAvoid
noncomputable section
variable {n L t x y : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
def span (n t : ℕ) := t * 2^((2080*t+2*height n)/10000+84)
theorem budget (a : 2^128≤n)
    (b : L=low n ∧ 100*t≤99*height n ∨ L=GuardLinkMergeArm.low n ∧ 100*t≤42*height n) :
    span n t≤radius n L ∧ radius n L≤2^(height n-1) := by
  have d := (bounds a).1
  have u := (StripPoolRates.room a).1
  have m : t≤2^E n := by
    have := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at this;omega
  unfold span radius capacity tol
  rw [←pow_add]
  constructor
  · apply (Nat.mul_le_mul_right _ m).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold g low GuardLinkMergeArm.low at *
    omega
  apply Nat.pow_le_pow_right (by decide)
  unfold g low GuardLinkMergeArm.low at *
  omega
theorem oddOrder (a : 2^128≤n) (b : t≤height n) (u : span n t≤2^(height n-1))
    (s : x∈shell n) (v : y∈shell n) (r : IslandPortRatioFutureCost.Regular n y)
    (e : run x t=run y t) : odds x t≤odds y t := by
  by_contra! h
  have z := Nat.pow_le_pow_right (by decide : 0<3) (show odds y t+1≤odds x t from h)
  rw [pow_succ] at z
  have g := OddCharge.ordered x t
  have l := ForestStableLoss.bound a r b
  unfold OddCharge.loss OddCharge.base OddCharge.top at *
  rw [e] at g
  have j : 3*y≥0 := Nat.zero_le _
  have q : 2^height n=2*2^(height n-1) := by
    have := (StripPoolRates.room a).1
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤height n)]
  have w : y+span n t<3*x := by
    have := (mem_Ioc.mp s).1
    have := (mem_Ioc.mp v).2
    omega
  have p := Nat.mul_lt_mul_of_pos_left w (by positivity : 0<3^odds y t)
  unfold span at p
  have k := Nat.mul_le_mul_right x z
  rw [mul_add,←mul_assoc (3^odds y t) 3] at p
  omega
theorem apart (a : 2^128≤n)
    (b : L=low n ∧ 100*t≤99*height n ∨ L=GuardLinkMergeArm.low n ∧ 100*t≤42*height n)
    (s : x∈shell n) (v : y∈shell n) (r : IslandPortRatioFutureCost.Regular n x)
    (w : IslandPortRatioFutureCost.Regular n y) (d : ¬Around x y (radius n L)) :
    run x t≠run y t := by
  intro e
  have h := budget a b
  have l : t≤height n := by omega
  have q := le_antisymm (oddOrder a l (h.1.trans h.2) s v w e) (oddOrder a l (h.1.trans h.2) v s r e.symm)
  exact d ⟨(ForestStableFiber.near a l w e q).trans (Nat.add_le_add_left h.1 _),
    (ForestStableFiber.near a l r e.symm q.symm).trans (Nat.add_le_add_left h.1 _)⟩
#print axioms apart
end
end IslandPortRatioGroupDelay

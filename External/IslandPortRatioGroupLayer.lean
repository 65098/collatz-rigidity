-- Lean 4.30.0-rc2. Nested common partners. Both original and deeper first-landing clocks.
import IslandPortRatioGroupPrice
namespace IslandPortRatioGroupLayer
open ForestGateFamily GuardDualTable IslandPortRatioFutureScale IslandPortRatioDirectPack
open IslandPortRatioFutureArm IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioFutureAvoid IslandPortRatioDirectDigits GuardLinkFlowReal
open Finset Classical Filter GateTest CrossScale Clock24
noncomputable section
variable {n : ℕ}
open IslandPortRatioFutureSync IslandPortRatioGroupTrim IslandPortRatioGroupPrice
def Structure (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) (G : ℕ → Rest n) :=
  V⊆range (sizeN n) ∧ (sizeN n-V.card)*factor n<sizeN n ∧ Opposite D V ∧
  (∀ i∈V,big n<(cell V F (F i)).card ∧
    small n<(cell V (fun j => (F j,G j)) (F i,G i)).card) ∧
  ∃ T R : ℕ → Times n,∀ i∈V,∀ j∈V,F i=F j →
    Together (D i) (D j) (T i) ∧ T i=T j ∧
    (G i=G j → GuardLinkMergeCode.Together (D i) (D j) (R i) ∧ R i=R j)
theorem layer (a : 2^128≤n) {D : ℕ → Data n} (o : Pool D) (h : ∀ i<sizeN n,Stable (D i)) :
    ∃ V F G,Structure D V F G := by
  let S := range (sizeN n)
  have ok (i) (I : i∈S) := (o.1 i (mem_range.mp I)).1
  have low0 (i) (I : i∈S) (j : Fin (n+1)) (b : Bool) : run (out (D i) j b) (height n)≤2^low n :=
    IslandPortRatioFutureDrop.drop a (h i (mem_range.mp I) j b)
      (mem_Ioc.mp (StripPoolFour.inside a (ok i I) j b)).2
  have G (i) (I : i∈S) : ForestLotDescent.Good (D i) := by
    intro j b
    exact ⟨_,le_rfl,(low0 i I j b).trans (Nat.pow_le_pow_right (by decide) (by unfold low;omega))⟩
  choose! T r using fun i (I : i∈S) (j : Fin (n+1)) (b : Bool) =>
    hit (D:=D i) (fun k c => ⟨_,le_rfl,low0 i I k c⟩) j b
  choose! R s using fun i (I : i∈S) (j : Fin (n+1)) (b : Bool) => GuardLinkMergeArm.hit (G i I) j b
  let F := fun i => key (D i) (T i)
  let H := fun i => rest (D i) (R i)
  obtain ⟨V,v,l,d⟩ := trim S F H (big n) (small n)
  refine ⟨V,F,H,v,?_,?_,d,T,R,?_⟩
  · apply lt_of_le_of_lt _ (priceBound a)
    apply Nat.mul_le_mul_right
    rw [show S=range (sizeN n) from rfl,card_range] at l
    omega
  · intro i I j J l m p q eq
    obtain ⟨_,_,_,_,_,_,yes,_⟩ := (ok i (v I)).2 l
    obtain ⟨_,_,_,_,_,_,_,no⟩ := (ok j (v J)).2 m
    have y := (WordCover.reach _ p).mp yes
    rw [eq] at y
    exact no ((WordCover.reach _ q).mpr y)
  intro i I j J e
  have pair := decode a (ok i (v I)) (ok j (v J)) (r i (v I)) (r j (v J)) e
  have q : height n<2*M n := by
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold height M;omega
  refine ⟨pair,?_,?_⟩
  · funext k b
    have m := congrArg (fun x : Key n => (x.2.2 k b).1.val) e
    change T i k b%(2*M n)=T j k b%(2*M n) at m
    rwa [Nat.mod_eq_of_lt ((r i (v I) k b).1.trans_lt q),
      Nat.mod_eq_of_lt ((r j (v J) k b).1.trans_lt q)] at m
  intro c
  have y := recover (t:=R i) (u:=R j) pair.2.1 c
  refine ⟨GuardLinkMergeCode.decode a (ok i (v I)) (ok j (v J)) (s i (v I)) (s j (v J)) y,?_⟩
  funext k b
  have m := congrArg (fun x : GuardLinkMergeCode.Key n => (x.2.2 k b).1.val) y
  change R i k b%(2*M n)=R j k b%(2*M n) at m
  rwa [Nat.mod_eq_of_lt ((s i (v I) k b).1.trans_lt q),
    Nat.mod_eq_of_lt ((s j (v J) k b).1.trans_lt q)] at m
#print axioms layer
end
end IslandPortRatioGroupLayer

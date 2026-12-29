-- Lean 4.30.0-rc2. Many different parents keep disjoint output sets up to the common clock B.
import IslandPortRatioGroupEnd
namespace IslandPortRatioGroupJoint
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
open IslandPortRatioGroupTree IslandPortRatioFutureAvoid IslandPortRatioGroupCount
open IslandPortRatioGroupDelay Filter GateTest IslandPortRatioDirectDigits
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
open IslandPortRatioGroupLink IslandPortRatioGroupResult StripNearTest
open IslandPortRatioGroupEnd
def TogetherAt (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∀ i∈V,∀ j∈V,F i=F j → ∀ l b,∀ t≥height n,
    run (out (D i) l b) t=run (out (D j) l b) t ∧
    odds (out (D i) l b) t=odds (out (D j) l b) t
theorem collapse (h : Structure D V F G) : TogetherAt D V F := by
  obtain ⟨_,_,_,_,T,R,p⟩ := h
  intro i I j J e l b t w
  obtain ⟨u,_,c,d⟩ := (p i I j J e).1.2.2 l b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (u.1.trans w)
  exact ⟨by rw [shifted,shifted,c],
    by rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds,c,d]⟩
def Full (D : ℕ → Data n) :=
  ∃ V F G, Structure D V F G ∧ Counts V F G ∧ TogetherAt D V F ∧
    Independent D V F (level n) (2^(791*height n/1000)) 100 ∧
    Independent D V F (low n) (2^(792*height n/1000)) 99 ∧
    ∀ x∈V.image F,Independent D (cell V F x) (fun i => (F i,G i)) (GuardLinkMergeArm.low n)
      (2^(116*height n/1000)) 42
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      IslandPortRatioFutureMenu.Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧
        (∀ i<sizeN n,Stable (D i)) ∧ Digits D k ∧ Full D := by
  apply (IslandPortRatioGroupResult.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d,V,F,G,s,c,u,v⟩
  exact ⟨a,k,b,p,q,e,D,o,h,d,V,F,G,s,c,collapse s,finish a.1 o h s,u,v⟩
#print axioms forced
end
end IslandPortRatioGroupJoint

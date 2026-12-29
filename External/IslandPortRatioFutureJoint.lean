-- Lean 4.30.0-rc2. The same V, U and D, including the original Sync predicate.
import IslandPortRatioFutureLate
namespace IslandPortRatioFutureJoint
open ForestGateFamily GuardDualTable IslandPortRatioDirectPack
open IslandPortRatioFutureArm IslandPortRatioFutureCode IslandPortRatioFutureSync
open IslandPortRatioFutureAvoid IslandPortRatioDirectDigits GuardLinkFlowReal
open Finset Classical Filter GateTest CrossScale Clock24 FloorVisits
noncomputable section
variable {n : ℕ}
def Joint (D : ℕ → Data n) :=
  ∃ V⊆range (sizeN n),2^(2015*height n/10000)<V.card ∧ Opposite D V ∧
    ∃ t : Times n,(∀ l b,996*height n<1000*t l b ∧ t l b≤height n) ∧
    (∀ i∈V,∀ j∈V,Together (D i) (D j) t) ∧
    (∀ i∈V,∀ j∈V,∀ l b,∀ p≥t l b,
      run (out (D i) l b) p=run (out (D j) l b) p ∧
      odds (out (D i) l b) p=odds (out (D j) l b) p) ∧
    ∃ U⊆V,2^(84*height n/1000)<U.card ∧ (∃ w : Times n,∀ i∈U,∀ j∈U,GuardLinkMergeCode.Together (D i) (D j) w) ∧ GuardLinkMergeBoth.Sync U D
theorem joint (a : 2^128≤n) {D : ℕ → Data n} (o : Pool D) (h : ∀ i<sizeN n,Stable (D i)) :
    Joint D := by
  obtain ⟨V,s,d,p,t,m,U,u,b,w,q⟩ := nested a o h
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans d)
  refine ⟨V,s,d,p,t,?_,m,?_,U,u,b,⟨w,q⟩,U,Subset.rfl,?_,w,q,?_⟩
  · intro l c
    have r := ((m i I i I).2.2 l c).1
    have v := mem_range.mp (s I)
    exact ⟨IslandPortRatioFutureLate.late a (h i v l c) r.1
      (mem_Ioc.mp (StripPoolFour.inside a (o.1 i v).1 l c)).1 r.2.2.1,r.1⟩
  · intro j J k K l c y Y
    obtain ⟨_,_,e,f⟩ := (m j J k K).2.2 l c
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le Y
    exact ⟨by rw [shifted,shifted,e],by rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds,e,f]⟩
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) b
  exact fun j J k K => p j (u J) k (u K)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      IslandPortRatioFutureMenu.Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧
        (∀ i<sizeN n,Stable (D i)) ∧ Digits D k ∧ Joint D := by
  apply (IslandPortRatioFutureMenu.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d⟩
  exact ⟨a,k,b,p,q,e,D,o,h,d,joint a.1 o h⟩
#print axioms forced
end
end IslandPortRatioFutureJoint

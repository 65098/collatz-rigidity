-- Lean 4.30.0-rc2. Adapted from GuardLinkQuietForced. Select the pivot AFTER the joint witnesses.
import IslandPortRatioAbsoluteHit
import StripPoolDynamic
import GuardLinkQuietBound
namespace IslandPortRatioAbsoluteLedger
open IslandPortRatioAbsoluteHit
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose pol f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      (∀ U⊆range (count n),∀ D,Narrow n D → ∀ a,
        (∀ i∈U,∃ z∈lot (f i),Hits n D z a) → U.card≤2) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Strong n z (out (atRow (F f j) (r x j)) l b)) ∧
        (∀ U : Finset ℕ,(∀ t∈U,Before E t) → ∀ V0⊆W,∀ D,Narrow n D → ∀ q,
          (∀ t∈U,∃ z∈lot (f t),Hits n D z q) →
          (∀ x∈V0,∃ z,Realized f r E x z ∧ Hits n D z q) → U.card+V0.card≤2) ∧
        (∀ x∈W,∀ z,Realized f r E x z → ∀ t,Before E t → z∉lot (f t)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t
theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n) (h : IslandPortRatioFineResult.Result pol) :
    Result pol := by
  obtain ⟨f,V,o,c,s,v,k,E,e,b,p,q,Y,y,H⟩ := IslandPortRatioAbsoluteOrdered.build a h
  refine ⟨f,V,o,c,s,v,k,E,e,b,p,q,Y,y,?_⟩
  intro Z z
  obtain ⟨W,r,C,w,w0,J,D,g,t,d,B⟩ := H Z z
  have S : IslandPortRatioAbsoluteHit.Safe f r E W :=
    fun x X i I l b j u z v => d x X i I l b z (Or.inr ⟨j,u,v⟩)
  refine ⟨W,r,C,w,w0,J,D,g,t,d,?_,?_,B⟩
  · exact fun _ U _ V _ N _ L T => joint a o (e.trans s) p g S D U V N L T
  intro x X z m i I l
  exact (apart g S X m I l).1 ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol := by
  apply (IslandPortRatioFineResult.forced bad).mono
  rintro n ⟨a,h⟩
  exact ⟨a,fun pol u => build a (h pol u)⟩
#print axioms forced
end
end IslandPortRatioAbsoluteLedger

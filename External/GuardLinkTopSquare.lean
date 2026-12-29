-- Lean 4.30.0-rc2. Retain the seed, history and simultaneous pivot clauses.
import GuardLinkTopCount
namespace GuardLinkTopSquare
open StripPreSpan GuardLinkTopWindow GuardLinkTopPair GuardLinkTopSlots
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
      (∀ U⊆range (count n),∀ D,wide n D → ∀ free P, Stripe free P →
        (∀ i∈U,∃ z∈lot (f i),Touch n D z P) → U.card≤1) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ, 2^height n∈Z → Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        GuardLinkTopCount.Limit f E W r ∧
        (∀ m∈E,∀ U : Finset ℕ, wide n U → ∀ free P, Stripe free P → ∀ I⊆range (m+1), ∀ D⊆W,
          (∀ i∈I,∃ z∈lot (f i),Touch n U z P) →
          (∀ x∈D,∃ i∈E,∃ j b,Touch n U (out (atRow (F f i) (r x i)) j b) P) →
          I.card + D.card ≤ 1) ∧ W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Strong n z (out (atRow (F f j) (r x j)) l b)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t

theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n)
    (h : ForestSeedWide.Result pol) : Result pol := by
  obtain ⟨f,V,o,ch,s,b,k,E,e,c,p,t,Y,y,G⟩ := h
  refine ⟨f,V,o,ch,s,b,k,E,e,c,p,t,Y,y,?_⟩
  intro Z top budget0
  obtain ⟨W,r,C,lim,w,hW,j,d,q,hC,H,F0⟩ := G Z top budget0
  refine ⟨W,r,C,?_,lim,w,hW,j,d,q,hC,H,F0⟩
  exact GuardLinkTopCount.one a o (e.trans s) p d q
    (fun x X i J l b' t' le z Z => H x X i J l b' z (.inr ⟨t',le,Z⟩))
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol := by
  apply (ForestSeedWide.forced bad).mono
  rintro n ⟨a,h⟩
  exact ⟨a,fun pol u => build a (h pol u)⟩
#print axioms forced
end
end GuardLinkTopSquare

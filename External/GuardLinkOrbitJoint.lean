-- Lean 4.30.0-rc2. Add the interior digit constraints to the same ForestWindowResult witnesses.
import ForestWindowResult
import GuardLinkOrbitReuse
namespace GuardLinkOrbitJoint
open FloorVisits Clock24 StripPoolQuadratic StripPoolWindows IslandPortRatioAbsoluteHit
open StripPoolShield StripPoolShieldHistory StripPoolShieldJoint
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section


open GuardLinkOrbitRows GuardLinkOrbitReuse
def Interior {n : ℕ} (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ j, GuardLinkOrbitBits.Valid n j →
    (∀ x∈W,∀ m∈E,∀ l b,(∃ w,Reads (atRow (F f m) (r x m)) l b j w) ∧
      ∀ w,Reads (atRow (F f m) (r x m)) l b j w → ∀ v∈E,
      w∈menu n j (out (atRow (F f v) (r x v)) l b)) ∧
    ∀ U, Covers f E W r j U → W.card≤U.card*2^GuardLinkOrbitBits.extra n j ∧
      2^(786*height n/1000-782)<U.card ∧
      (j=height n/780 → 2^(868*height n/1000-782)<U.card)

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), History (count n) f ∧
    Chose pol f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Interior f E W r ∧ ForestWindowResult.Spread f E W r ∧ W.card*GuardLinkOrbitRange.length n≤GuardLinkTopWindow.K n ∧ StripPoolShieldCap.Limit f E W r ∧ W.card*(ForestOrbitWords.span n+1)≤GuardLinkTopWindow.K n ∧ W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Protected f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Shield n z (out (atRow (F f j) (r x j)) l b)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t



theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n) (h : ForestWindowResult.Result pol) :
    Result pol := by
  obtain ⟨f,V,o,ch,s,b,k,E,e,c,p,Y,y,g⟩ := h
  refine ⟨f,V,o,ch,s,b,k,E,e,c,p,Y,y,?_⟩
  intro Z size
  obtain ⟨W,r,C,sp,le,lim,cap,w,hW,j,d,q,hC,H,F0⟩ := g Z size
  refine ⟨W,r,C,?_,sp,le,lim,cap,w,hW,j,d,q,hC,H,F0⟩
  intro i v
  constructor
  · intro x X m M l t
    exact ⟨existsRead a v (info (p m M) ((q x X).1 m M).1 l).1 l t,
      fun _ u _ R => reuse a v p (q x X) M R u⟩
  intro U u
  exact ⟨GuardLinkOrbitRows.count a v p d q u,needed a v p d q hW u⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol :=
  (ForestWindowResult.forced bad).mono fun _ h => ⟨h.1,fun r u => build h.1 (h.2 r u)⟩
#print axioms forced
end
end GuardLinkOrbitJoint

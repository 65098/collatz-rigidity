import IslandPortRatioAbsoluteHit
import ForestOrbitResult
import StripPoolWindows
import ForestWindowFloor
import GuardLinkOrbitRange
namespace ForestWindowResult
open FloorVisits Clock24 StripPoolQuadratic StripPoolWindows IslandPortRatioAbsoluteHit
open StripPoolShield StripPoolShieldHistory StripPoolShieldJoint
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section

def Spread {n : ℕ} (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ (X Z T P J F : ℕ → ℕ) (U : Finset ℕ) (s : ℕ),
  (∀ i∈W,Realized f r E i (Z i)) →
  (∀ i∈W,Landing (2^height n) (X i) (Z i) (T i)) →
  (∑ i∈W,odds (X i) (T i))≤2^s →
  (∀ i∈W,F i∈U) → (∀ v∈U,Aligned n (cell W F v) X T P J) →
  2^(745*height n/1000-10)<U.card*(s+3)

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), History (count n) f ∧
    Chose pol f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Spread f E W r ∧ W.card*GuardLinkOrbitRange.length n≤GuardLinkTopWindow.K n ∧ StripPoolShieldCap.Limit f E W r ∧ W.card*(ForestOrbitWords.span n+1)≤GuardLinkTopWindow.K n ∧ W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Protected f E W 0 ∧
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



theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n) (h : ForestOrbitResult.Result pol) :
    Result pol := by
  obtain ⟨f,V,o,ch,s,b,k,E,e,c,p,Y,y,g⟩ := h
  refine ⟨f,V,o,ch,s,b,k,E,e,c,p,Y,y,?_⟩
  intro Z size
  obtain ⟨W,r,C,lim,cap,w,hW,j,d,q,hC,H,F0⟩ := g Z size
  refine ⟨W,r,C,?_,GuardLinkOrbitRange.words a p (card_pos.mp (by omega)) d q,
    lim,cap,w,hW,j,d,q,hC,H,F0⟩
  intro X z T P J A U l realZ L oddCount maps align
  have sh (i) (I : i∈W) : z i∈shell n := by
    obtain ⟨m,M,j,b,hz⟩ := realZ i I
    rw [←hz]
    exact StripPoolFour.inside a (IslandPortRatioPoolWord.info (p m M) ((q i I).1 m M).1 j).1 j b
  have sep (i) (I : i∈W) (v) (V : v∈W) (ne : i≠v) : Shield n (z i) (z v) := by
    obtain ⟨m,M,j,b,hz⟩ := realZ i I
    obtain ⟨u,B,t,h,hv⟩ := realZ v V
    rw [←hz,←hv]
    have R := (q i I).1 m M
    have S := (q v V).1 u B
    exact (d i I v V ne m M u B _ R.1 _ S.1 R.2.1 S.2.1 j b).1 t h
  exact ForestWindowFloor.floorBound a hW
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans cap)
    (StripPoolWindows.total a sh sep L oddCount maps align).2

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol :=
  (ForestOrbitResult.forced bad).mono fun _ h => ⟨h.1,fun r u => build h.1 (h.2 r u)⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestWindowResult.build, #[`GuardLinkOrbitRange.words, `StripPoolFour.inside, `IslandPortRatioPoolWord.info,
        `ForestWindowFloor.floorBound, `StripPoolWindows.total]),
      (`ForestWindowResult.forced, #[`ForestWindowResult.build, `ForestOrbitResult.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWindowResult

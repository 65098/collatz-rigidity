import ForestOddLate
import ForestOddHigh
namespace ForestOddResult
open ForestDelayedResult
open ForestMixedResult
open ForestRadixResult ForestMixedMass
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
open ForestTernaryResult ForestRadixLift ForestSharpEdge
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}



def Lag (b c a r x y u : ℕ) :=
  ∃ s j : ℕ,r≤s ∧ s<j ∧ j<u ∧ odds x j=odds y s ∧ run x j%2=1 ∧
    run y s%2=1 ∧ 2^b<run x j ∧ run x j<2^a ∧ c-1+3*(odds x j/2)≤j+a

def Ranked (D : ℕ → Data n) (S : Finset ℕ) (i b c : ℕ) :=
  ∃ V⊆S,S.card<2*V.card ∧ ∀ j d,
    let X := fun y => mark c (D y) j d
    ∃ t≤5*height n,∃ q,(∀ y∈S,Landing (2^b) (X y) (mark b (D i) j d) t ∧ odds (X y) t=q) ∧
    ∀ x∈V,∀ a,b+300*height n/1000000≤a → a≤c → ∀ r≤c-a,
      ∃ k<ForestMixedPrice.depth n b c r,ForestMixedPrice.depth n a c r≤k ∧
        ∃ y∈S,X x%2^r=X y%2^r ∧ X x%3^k=X y%3^k ∧ X x%3^(k+1)≠X y%3^(k+1) ∧
          ∀ u≤t,run (X x) u=run (X y) u → Lag b c a r (min (X x) (X y)) (max (X x) (X y)) u

theorem ranked (l0 : stop n≤b) (h : 2^128≤n) (L : Layer D U i b c) (M : Mixed D U b c)
    (hi : ∀ x∈U,∀ j d,2^(c-1)≤mark c (D x) j d ∧ mark c (D x) j d≤2^c) : Ranked D U i b c := by
  obtain ⟨V,v,B,H⟩ := M
  refine ⟨V,v,B,?_⟩
  intro j d X
  obtain ⟨t,T,q,Q,_⟩ := L j d
  refine ⟨t,T,q,Q,?_⟩
  intro x I a g l r R
  obtain ⟨E,e,F⟩ := (H x I j d r (by omega)).2
  obtain ⟨k,K,N,m,big⟩ := ForestMixedThreshold.pick h g l R E e
  obtain ⟨y,Y,p,f⟩ := ForestMixedWitness.witness (F k K N).1
  obtain ⟨J,w⟩ := mem_filter.mp Y
  refine ⟨k,K,m,y,J,w.symm,p,f,?_⟩
  intro u A eq
  have ne : X x≠X y := fun e => f (congrArg (fun z => z%3^(k+1)) e)
  have oddsEq := ForestMixedWitness.earlier ((Q x (v I)).2.trans (Q y J).2.symm) A eq
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le,max_eq_right lt.le]
    obtain ⟨s,z,R1,R2,R3,P,O,W,F1,F2⟩ := ForestOddLate.late l (hi x (v I) j d).1 (hi y J j d).2
      (A.trans T) lt w.symm p big eq oddsEq (ForestOddHigh.high h l0 (Q y J).1 T A)
    exact ⟨s,z,R1,R2,R3,P,O,W,(Q x (v I)).1.2.2 z (R3.trans_le A),F1,F2⟩
  rw [min_eq_right gt.le,max_eq_left gt.le]
  obtain ⟨s,z,R1,R2,R3,P,O,W,F1,F2⟩ := ForestOddLate.late l (hi y J j d).1 (hi x (v I) j d).2
    (A.trans T) gt w p.symm big eq.symm oddsEq.symm (ForestOddHigh.high h l0 (Q x (v I)).1 T A)
  exact ⟨s,z,R1,R2,R3,P,O,W,(Q y J).1.2.2 z (R3.trans_le A),F1,F2⟩

def RankedRows (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ b c,stop n≤b → b+35*height n/1000000≤c → c≤IslandPortRatioRelayTop.top n →
    ∃ A⊆cell D U b i,2^(c-(b+35*height n/1000000))<A.card ∧ Layer D A i b c ∧ Digits D A i b c ∧ Rich D A i b c ∧ Mixed D A b c ∧ Delayed D A i b c ∧ Ranked D A i b c

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧ RankedRows D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridResult.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  have s := u.trans (w.trans h.1)
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,lists a p r s e,?_,?_,?_,L⟩
  · intro i I b c l gap v
    refine ⟨?_,ForestTreeCard.bounds a p r s e l gap v I⟩
    intro A H
    obtain ⟨k,K,rfl⟩ := mem_image.mp H
    exact ForestTreeLevels.child e l (by omega) (by omega) K

  · refine ⟨fun _ l v _ I => ForestTernaryUnit.unit a p r s e l v I,?_⟩
    intro i I b c l gap v
    obtain ⟨A,X,B,H⟩ := ForestTernarySync.sync a p r s e l gap v I
    exact ⟨A,X,B,H,digits a gap v B H⟩
  intro i I b c l gap v
  obtain ⟨A,X,B,H⟩ := ForestTernarySync.sync a p r s e l gap v I

  have hi : ∀ x∈A,∀ j d,mark c (D x) j d≤2^c :=
    fun x J j d => (ForestMixedInj.bounds a p r s (by omega) v (mem_filter.mp (X J)).1 j d).2
  have M := mixed a gap v B H (fun j d => (ForestMixedInj.bounds a p r s l (by omega) I j d).1) hi
  exact ⟨A,X,B,H,digits a gap v B H,rich a gap v B H,M,delayed a H M hi,
    ranked l a H M (fun x J j d => ForestMixedInj.bounds a p r s (by omega) v (mem_filter.mp (X J)).1 j d)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddResult.ranked, #[`ForestMixedThreshold.pick,`ForestMixedWitness.witness,`ForestMixedWitness.earlier,`ForestOddLate.late,`ForestOddHigh.high]),
      (`ForestOddResult.forced, #[`ForestGridResult.forced,`ForestMixedResult.mixed,`ForestDelayedResult.delayed,`ForestOddResult.ranked,`ForestTernarySync.sync])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddResult

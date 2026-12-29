import ForestOddFamily

namespace ForestOddPack
open ForestGateFamily GuardDualTable IslandPortRatioRelayMatch IslandPortRatioRelayDrop
open Finset FloorVisits Clock24 Classical

theorem pack {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ} (h : 2^128≤n)
    (rows : ForestOddResult.RankedRows D U) (I : U.Nonempty) (j : Fin (n+1)) (d : Bool) :
    ∃ S : Finset ℕ,2^(height n/3)<S.card ∧ ∃ t≤5*height n,∃ q z,
      (∀ x∈S,Landing (2^(stop n)) x z t ∧ odds x t=q) ∧
      ∀ x∈S,∀ y∈S,x%2^(height n/3)=y%2^(height n/3) := by
  obtain ⟨i,H⟩ := I
  let c := IslandPortRatioRelayTop.top n
  have room : stop n+1320*(600*height n/1000000)≤c := ForestOddRoom.capacity h
  have size := (StripPoolRates.room h).1
  obtain ⟨A,_,p,L,_⟩ := rows i H (stop n) c le_rfl (by omega) le_rfl
  obtain ⟨t,T,q,f,g⟩ := L j d
  let X := fun x => mark c (D x) j d
  have inj : Set.InjOn X A := by
    intro x a y b e
    exact g a b (congrArg (fun z => z%3^ForestTernarySync.exponent n (stop n) c) e)
  have big : 2^(height n/3+height n/3)<(A.image X).card := by
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) p
  obtain ⟨S,s,w,e⟩ := ForestMergePrefix.share id _ _ big
  refine ⟨S,w,t,T,q,mark (stop n) (D i) j d,?_,e⟩
  intro x a
  obtain ⟨k,K,rfl⟩ := mem_image.mp (s a)
  exact f k K

theorem packBound {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ} (h : 2^128≤n)
    (rows : ForestOddResult.RankedRows D U) (hi : ∀ i∈U,∀ j d,mark (IslandPortRatioRelayTop.top n) (D i) j d≤2^(IslandPortRatioRelayTop.top n))
    (I : U.Nonempty) (j : Fin (n+1)) (d : Bool) :
    ∃ S : Finset ℕ,2^(height n/3)<S.card ∧ ∃ t≤5*height n,∃ q z,
      (∀ x∈S,Landing (2^(stop n)) x z t ∧ odds x t=q) ∧
      (∀ x∈S,∀ y∈S,x%2^(height n/3)=y%2^(height n/3)) ∧
      ∀ x∈S,x≤2^(IslandPortRatioRelayTop.top n) := by
  obtain ⟨i,H⟩ := I
  let c := IslandPortRatioRelayTop.top n
  have room : stop n+1320*(600*height n/1000000)≤c := ForestOddRoom.capacity h
  have size := (StripPoolRates.room h).1
  obtain ⟨A,sub,p,L,_⟩ := rows i H (stop n) c le_rfl (by omega) le_rfl
  obtain ⟨t,T,q,f,g⟩ := L j d
  let X := fun x => mark c (D x) j d
  have inj : Set.InjOn X A := by
    intro x a y b e
    exact g a b (congrArg (fun z => z%3^ForestTernarySync.exponent n (stop n) c) e)
  have big : 2^(height n/3+height n/3)<(A.image X).card := by
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) p
  obtain ⟨S,s,w,e⟩ := ForestMergePrefix.share id _ _ big
  refine ⟨S,w,t,T,q,mark (stop n) (D i) j d,?_,e,?_⟩
  · intro x a
    obtain ⟨k,K,rfl⟩ := mem_image.mp (s a)
    exact f k K
  intro x a
  obtain ⟨k,K,rfl⟩ := mem_image.mp (s a)
  exact hi k (mem_filter.mp (sub K)).1 j d

open ForestOddResult
open ForestDelayedResult
open ForestMixedResult
open ForestRadixResult ForestMixedMass
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
open ForestTernaryResult ForestRadixLift ForestSharpEdge

theorem full (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧ RankedRows D U ∧
            (∀ i∈U,∀ j d,mark (IslandPortRatioRelayTop.top n) (D i) j d≤2^(IslandPortRatioRelayTop.top n)) ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridResult.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  have s := u.trans (w.trans h.1)
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,lists a p r s e,?_,?_,?_,?_,L⟩
  case refine_4 =>
    intro i I j k
    have room := ForestOddRoom.capacity a
    exact (ForestMixedInj.bounds a p r s (b:=IslandPortRatioRelayTop.top n) (by omega) le_rfl I j k).2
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
      (`ForestOddPack.packBound, #[`ForestOddRoom.capacity,`ForestMergePrefix.share,`Finset.card_image_of_injOn]),
      (`ForestOddPack.full, #[`ForestGridResult.forced,`ForestOddResult.ranked,`ForestMixedInj.bounds,`ForestOddRoom.capacity]),
      (`ForestOddPack.pack, #[`ForestOddRoom.capacity,`ForestMergePrefix.share,
        `Finset.card_image_of_injOn,`ForestOddResult.RankedRows])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddPack

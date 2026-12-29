import ForestOddBases
import ForestOddSeparate
import ForestOddEvents
namespace ForestOddFamily
open ForestOddResult ForestOddStack ForestOddSchedule ForestOddChain
open ForestDelayedResult
open ForestMixedResult
open ForestRadixResult ForestMixedMass
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
open ForestTernaryResult ForestRadixLift ForestSharpEdge
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}




def Family (D : ℕ → Data n) (U : Finset ℕ) :=
  let b := stop n+stride n
  let c := b+1319*stride n
  ∃ A⊆U,2^(560*height n/1000000)<A.card ∧ ∀ j d,
    let X := fun i => mark c (D i) j d
    let Z := fun i => mark b (D i) j d
    Set.InjOn Z A ∧ ∃ f : ℕ → ℕ,Set.InjOn (fun i => X (f i)) A ∧
      ∀ i∈A,f i∈U ∧ Chain n 1319 b (X (f i)) (Z i) ∧
        ∃ t,run (X (f i)) t=Z i ∧ 1319≤odds (X (f i)) t ∧ ∃ J : ℕ → ℕ,
          (∀ l<1319,Event n b (X (f i)) t l (J l)) ∧ ∀ l<1319,∀ k<l,J l<J k

theorem family (h : 2^128≤n) (rows : RankedRows D U) (e : U.Nonempty) : Family D U := by
  obtain ⟨A,a,B,H⟩ := ForestOddBases.bases h rows e
  unfold Family
  intro b c
  refine ⟨A,a,B,?_⟩
  intro j d X Z
  have cap : b+1319*stride n≤IslandPortRatioRelayTop.top n := by
    have o := ForestOddRoom.capacity h
    change stop n+1320*stride n≤_ at o
    unfold b
    omega
  have lift (i) (I : i∈A) : ∃ x∈U,Chain n 1319 b (X x) (Z i) :=
    build h rows (a I) (by unfold b;omega) 1319 cap j d
  choose! f F G using lift
  refine ⟨H j d,f,?_,fun i I => ⟨F i I,G i I,ForestOddEvents.events (G i I)⟩⟩
  intro i I k K eq
  by_contra ne
  exact ForestOddSeparate.separate (m:=1318) (G i I) (G k K) (fun g => ne (H j d I K g)) eq

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧ RankedRows D U ∧ Family D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestOddResult.forced bad).mono
  rintro n ⟨h,D,p,V,F,G,S,g,W,w,m,f,U,u,d,e,L,T,P,R,Z⟩
  exact ⟨h,D,p,V,F,G,S,g,W,w,m,f,U,u,d,e,L,T,P,R,
    family h R (card_pos.mp ((Nat.two_pow_pos _).trans d)),Z⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddFamily.family, #[`ForestOddBases.bases,`ForestOddRoom.capacity,`ForestOddChain.build,`ForestOddEvents.events,`ForestOddSeparate.separate]),
      (`ForestOddFamily.forced, #[`ForestOddResult.forced,`ForestOddFamily.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddFamily

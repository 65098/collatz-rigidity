import ForestGridDelay
import ForestGridBranch

namespace ForestGridResult
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint ForestGridRoom
open Finset Classical GuardLinkFlowReal Clock24 CrossScale FloorVisits
open IslandPortRatioRelayDrop ForestGridDelay ForestGridSize
variable {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Branches (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ b,stop n≤b → b≤IslandPortRatioRelayTop.top n → ∀ i∈U,
    ∃ A⊆U,i∈A ∧ 2^(width n-(b+height n/50000))<A.card ∧
      StripRelayGrid.Joint n b D id A ∧
      ∀ c,b+32*height n/1000000≤c → c≤IslandPortRatioRelayTop.top n →
        ∀ Y : ℕ → ℕ,(∀ k∈A,∃ j d,IslandPortRatioRelayMatch.mark c (D k) j d=Y k) →
          2^(c-(b+32*height n/1000000))<(A.image Y).card

theorem branches (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i)) (s : U⊆range (sizeN n))
    (h : StripRelayGrid.All n (width n) D id U) : Branches D U := by
  intro b l u i I
  unfold IslandPortRatioRelayTop.top at u
  obtain ⟨A,v,k,big,j⟩ := h b l (by unfold width;omega) (by omega) i I
  exact ⟨A,v,k,big,j,fun c d e => ForestGridBranch.many a p r (v.trans s) (by omega) e d big⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      (∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i)) ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridDelay.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  exact ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,branches a p r (u.trans (w.trans h.1)) e,L⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridResult.branches, #[`ForestGridBranch.many,`StripRelayGrid.All,`ForestGridResult.Branches]),
      (`ForestGridResult.forced, #[`ForestGridDelay.forced,`ForestGridResult.branches])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridResult

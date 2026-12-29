import ForestReverseGroups
import IslandPortRatioRelayAfter

namespace ForestReverseRelay
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint Filter GateTest

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      (∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i)) ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∀ q≤7909*height n/10000,ForestReverseGroups.Batch q D V F := by
  apply (IslandPortRatioRelayPool.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_⟩
  have s : ∀ i<sizeN n,IslandPortRatioFutureAvoid.Stable (D i) :=
    fun i I j b => (r i I j b).1
  obtain ⟨V,F,G,h,c,u,v⟩ := IslandPortRatioGroupResult.groups a.1 p s
  have full : Full D := ⟨V,F,G,h,c,collapse h,IslandPortRatioGroupEnd.finish a.1 p s h,u,v⟩
  exact ⟨a.1,D,p,r,ForestReverseGroups.groups a.1 p s full⟩

open Lean in
run_cmd do
  let n := `ForestReverseRelay.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioRelayPool.forced,`IslandPortRatioGroupResult.groups,
      `IslandPortRatioGroupJoint.collapse,`IslandPortRatioGroupEnd.finish,`ForestReverseGroups.groups] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestReverseRelay

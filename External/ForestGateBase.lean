import ForestGateOrder
import ForestGateColor
import ForestGateTimes

namespace ForestGateBase
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint IslandPortRatioGroupPrice

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V, ForestReverseMeet.Meet D id W ∧ ForestGateOrder.Nested D W F := by
  apply (IslandPortRatioRelayResult.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,V,F,G,s,_,g,_⟩
  have k := (StripPoolRates.room a.1).1
  have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have m := (Nat.mul_le_mul_left _ f).trans_lt s.2.1
  obtain ⟨W,w,d,u⟩ := ForestGateColor.color a.1 p r s.1 (by omega)
  have sub := w.trans s.1
  have spread := ForestGateSpread.spread a.1 p r sub d
  exact ⟨a.1,D,p,V,F,G,s,g,W,w,u,ForestGateOrder.nested a.1 p r sub spread
    (fun i I j J => g i (w I) j (w J))⟩

open Lean in
run_cmd do
  let n := `ForestGateBase.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioRelayResult.forced,`ForestGateColor.color,`ForestGateSpread.spread,
      `ForestGateOrder.nested,`StripPoolRates.room] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestGateBase

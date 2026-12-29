import ForestGridSize
import ForestGridColor
import ForestGateBase

namespace ForestGridCore
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint IslandPortRatioGroupPrice

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      (∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i)) ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V, ForestGridColor.First D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(ForestGridSize.width n-1)<U.card ∧
            StripRelayGrid.All n (ForestGridSize.width n) D id U := by
  apply (IslandPortRatioRelayResult.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,V,F,G,s,_,g,_⟩
  have k := (StripPoolRates.room a.1).1
  have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have m := (Nat.mul_le_mul_left _ f).trans_lt s.2.1
  obtain ⟨W,w,d,u⟩ := ForestGridColor.color a.1 p r s.1 (by omega)
  have sub := w.trans s.1
  have spread := ForestGateSpread.spread a.1 p r sub d
  refine ⟨a.1,D,p,r,V,F,G,s,g,W,w,u,ForestGateOrder.nested a.1 p r sub spread
    (fun i I j J => g i (w I) j (w J)),?_⟩
  exact StripRelayGrid.grid a.1 p r (f:=id) (fun i I => Finset.mem_range.mp (sub I))
    (ForestGridSize.big a.1 d) (by unfold ForestGridSize.width;omega)

open Lean in
run_cmd do
  let n := `ForestGridCore.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioRelayResult.forced,`ForestGridColor.color,`ForestGateSpread.spread,
      `ForestGateOrder.nested,`StripPoolRates.room,`ForestGridSize.big,`StripRelayGrid.grid] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestGridCore

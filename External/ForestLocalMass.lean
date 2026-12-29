import ForestCombined
import GuardPeelHeight
import GuardTwinFar
import ForestFirst

namespace ForestLocalMass
open GuardMissEnergy GuardTwinEnergy GuardBloomCost GuardSourceTower GuardMissPeel
open GuardWalkVolume GuardMissBulk ForestMenuResidual Finset Classical
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => ForestCombined.P K A C Z

theorem good : GuardPeelHeight.good Q := by
  refine ⟨ForestCombined.clean K A C Z, fun i x m => ?_⟩
  exact ForestFirst.reg (GuardTwinFar.sub K i (ForestMenuEnergy.twin K A C Z i
    (ForestCombined.sub K A C Z i m)))

theorem bound : ∃ B : ℝ, 0≤B ∧ ∀ L q : ℕ,
    ∑ j∈Ico L (L+q^2), mass Q j ≤ 8*capital D*(2*factor D*q+192+B) := by
  obtain ⟨B,b,h⟩ := GuardMissInduced.cap K A C Z D
  refine ⟨B,b,fun L q => ?_⟩
  let H := L+q^2
  let V : Selection := fun _ _ => ∅
  let R : ℝ := 2*factor D*q+192
  have v : valid K A C Z H V := by
    intro j _ y _
    simp [V,ForestMenuExtract.Covers]
  have r : 0≤R := by have := GuardWalkRich.pos D; unfold R; positivity
  apply le_trans _ (h H V v Q (ForestCombined.sub K A C Z) R r)
  unfold total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Ico L H ⊆ range H from fun _ m => mem_range.mpr (mem_Ico.mp m).2)
    (fun _ _ _ => by unfold mass; positivity))
  apply sum_le_sum
  intro j m
  obtain ⟨l,u⟩ := mem_Ico.mp m
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  by_contra e
  have t : x∈stage Q H (fun _ => V) (fun _ => R) 1 j := mem_sdiff.mpr ⟨hx,e⟩
  have f := GuardPeelHeight.budget D Q j x (good K A C Z) (fun _ => q)
    (fun _ _ => le_rfl) t u
  simp [H] at f
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLocalMass.good, #[`ForestCombined.clean, `GuardTwinFar.sub, `ForestFirst.reg]),
      (`ForestLocalMass.bound, #[`GuardPeelHeight.budget, `GuardMissInduced.cap, `ForestLocalMass.good])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLocalMass

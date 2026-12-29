import ForestInducedPeel
import StripFanCore

namespace ForestCorePeel
open GuardMissEnergy GuardMissPair GuardTwinEnergy GuardBloomCost GuardSourceTower GuardMissPeel
open ForestMenuResidual ForestMenuEnergy Finset Classical Filter IslandPortMenuFee

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
noncomputable def U := StripFanCore.core (S K A C Z)
local notation "P" => U K A C Z

theorem tail (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) (n : ℕ) (R : ℕ → ℝ) (r : ∀ t<n, 0≤R t) (M : ℝ) (j0 : ℕ) :
    ∀ᶠ H in atTop, ∀ V : ℕ → Selection, (∀ t<n, valid K A C Z H (V t)) →
      M < ∑ j∈Ico j0 H, mass (stage P H V R n) j := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨B,_,g⟩ := ForestInducedPeel.budget K A C Z D
  have nonsum : ¬Summable (mass P) :=
    StripFanCore.survives _ (ForestMenuEnergy.survives K A C Z a p bad)
  have big : ∃ N, M + total P j0 + 8*capital D*(∑ t∈range n, (R t+B)) < total P N := by
    by_contra! b
    exact nonsum (summable_of_sum_range_le (fun _ => by unfold mass;positivity) b)
  obtain ⟨N,b⟩ := big
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop j0] with H l u
  intro V v
  have m : total P N ≤ total P H :=
    sum_le_sum_of_subset_of_nonneg (range_mono l) (fun _ _ _ => by unfold mass;positivity)
  have f := g P (StripFanCore.sub _) H V R n v r
  have e : total (stage P H V R n) j0 ≤ total P j0 := by
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (GuardMissPeel.sub P H V R n i))) (by positivity)
  rw [sum_Ico_eq_sub _ u]
  unfold total at *
  linarith only [b,m,f,e]

theorem witness (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) (n : ℕ) (R : ℕ → ℝ) (r : ∀ t<n+1, 0≤R t) (j0 : ℕ) :
    ∀ᶠ H in atTop, ∀ V : ℕ → Selection, (∀ t<n+1, valid K A C Z H (V t)) →
      ∃ j≥j0, j<H ∧ ∃ y∈P j, R n < incoming P (V n) j y ∧
        R n < outgoing P H (V n) j y ∧ y∈stage P H V R (n+1) j := by
  filter_upwards [tail K A C Z bad a p (n+1) R r 0 j0] with H h
  intro V v
  obtain ⟨j,l,b⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h V v).ne'
  obtain ⟨y,e⟩ : (stage P H V R (n+1) j).Nonempty := by
    by_contra! q
    exact b (by simp [mass,q])
  obtain ⟨_,f,g⟩ := GuardMissPeel.inside P H V R e
  have z := GuardMissInduced.mono (H:=H) (V:=V n) (GuardMissPeel.sub P H V R n) j y
  have t := lt_min_iff.mp ((lt_min f g).trans_le z)
  exact ⟨j,(mem_Ico.mp l).1,(mem_Ico.mp l).2,y,GuardMissPeel.sub P H V R _ j e,t.1,t.2,e⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCorePeel.tail, #[`ForestInducedPeel.budget, `StripFanCore.survives, `ForestMenuEnergy.survives]),
      (`ForestCorePeel.witness, #[`ForestCorePeel.tail, `GuardMissInduced.mono, `GuardMissPeel.inside])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCorePeel

import GuardPeelSpread
import StripLowOdd
import IslandPortWeightCore
import ForestInducedPeel

namespace ForestCombined
open GuardMissEnergy GuardTwinEnergy GuardBloomCost GuardSourceTower GuardMissPeel
open ForestMenuResidual ForestMenuEnergy Finset Classical Filter IslandPortMenuFee
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

def base (j : ℕ) := (S K A C Z j \ GuardPeelFiber.exception j) \ StripLowOdd.bad j
def source := StripFanCore.core (base K A C Z)
def P := IslandPortWeightCore.core (source K A C Z)
local notation "Q" => P K A C Z

theorem inside (j : ℕ) : Q j ⊆ base K A C Z j :=
  (IslandPortWeightCore.sub _ j).trans (StripFanCore.sub _ j)

theorem sub (j : ℕ) : Q j ⊆ S K A C Z j :=
  (inside K A C Z j).trans (sdiff_subset.trans sdiff_subset)

theorem clean : GuardPeelSpread.clean Q := by
  intro j y m
  have a := ForestMenuEnergy.twin K A C Z j (sub K A C Z j m)
  exact ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp a).1).1).1,
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (inside K A C Z j m)).1).2⟩

theorem large : StripHarmonic.large Q := fun i x m =>
  ForestMenuEnergy.large K A C Z i x (sub K A C Z i m)

theorem excluded {j y : ℕ} (m : y∈Q j) : y∉StripLowOdd.bad j :=
  (Finset.mem_sdiff.mp (inside K A C Z j m)).2

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) : ¬Summable (mass Q) :=
  IslandPortWeightCore.survives _ (StripFanCore.survives _
    (ForestRich.remove (ForestRich.remove (ForestMenuEnergy.survives K A C Z a p bad)
      GuardPeelFiber.paid) StripLowOdd.paid))

theorem uniform (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) (n : ℕ) (R : ℕ → ℝ) (r : ∀ t<n+1, 0≤R t) (j₀ : ℕ) :
    ∀ᶠ H in atTop, ∀ V : ℕ → Selection, (∀ t<n+1, valid K A C Z H (V t)) →
      ∃ j, j₀≤j ∧ j<H ∧ ∃ y, y∈stage Q H V R (n+1) j := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨B,_,g⟩ := ForestInducedPeel.budget K A C Z D
  have big : ∃ N, total Q j₀ + 8*capital D*(∑ t∈range (n+1), (R t+B)) < total Q N := by
    by_contra! b
    exact survives K A C Z bad a p (summable_of_sum_range_le (fun _ => by unfold mass; positivity) b)
  obtain ⟨N,b⟩ := big
  filter_upwards [eventually_ge_atTop N] with H l
  intro V v
  have m : total Q N ≤ total Q H :=
    sum_le_sum_of_subset_of_nonneg (range_mono l) (fun _ _ _ => by unfold mass; positivity)
  have z := lt_of_add_lt_add_right ((b.trans_le m).trans_le
    (g Q (sub K A C Z) H V R (n+1) v r))
  by_contra! no
  apply z.not_ge
  unfold total
  rw [← sum_filter_add_sum_filter_not _ (fun j => j<j₀)]
  have e : ∑ j∈(range H).filter (fun j => ¬j<j₀), mass (stage Q H V R (n+1)) j = 0 := by
    apply sum_eq_zero
    intro j u
    obtain ⟨t,h⟩ := mem_filter.mp u
    have eq : stage Q H V R (n+1) j = ∅ :=
      eq_empty_iff_forall_notMem.mpr (no j (by omega) (mem_range.mp t))
    simp [mass,eq]
  rw [e,add_zero]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show (range H).filter (fun j => j<j₀) ⊆ range j₀ from
      fun j u => mem_range.mpr (mem_filter.mp u).2)
    (fun _ _ _ => by unfold mass; positivity))
  exact sum_le_sum fun j _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (GuardMissPeel.sub Q H V R (n+1) j))) (by positivity)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCombined.inside, #[`StripFanCore.sub, `IslandPortWeightCore.sub]),
      (`ForestCombined.sub, #[`ForestCombined.inside]),
      (`ForestCombined.clean, #[`ForestMenuEnergy.twin, `ForestCombined.sub]),
      (`ForestCombined.large, #[`ForestMenuEnergy.large]),
      (`ForestCombined.excluded, #[`ForestCombined.inside]),
      (`ForestCombined.survives, #[`ForestMenuEnergy.survives, `GuardPeelFiber.paid,
        `StripLowOdd.paid, `StripFanCore.survives, `IslandPortWeightCore.survives]),
      (`ForestCombined.uniform, #[`ForestInducedPeel.budget, `ForestCombined.survives,
        `GuardMissPeel.sub])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end ForestCombined

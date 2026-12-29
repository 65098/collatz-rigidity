import ForestMenuExtract

namespace ForestMenuResidual
open ForestMenuEnergy ForestMenuExtract ForestMenuLocal GuardSourceTower GuardBloomCost
open StripHarmonic IslandPortMenuFee Finset Classical Filter
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

abbrev Selection := ℕ → ℕ → Finset ℕ

def valid (H : ℕ) (V : Selection) :=
  ∀ j ∈ range H, ∀ y ∈ S K A C Z j, Covers K A C Z y j (V j y)

def residual (H : ℕ) (V : Selection) : ℝ :=
  ∑ j ∈ range H, (∑ y ∈ S K A C Z j,
    ∑ k ∈ prior (S K A C Z) j y \ V j y, weight y k) / (2:ℝ)^(j+1)

theorem compare :
    ∃ L : ℝ, ∀ H V, valid K A C Z H V →
      farSum K A C Z H ≤ residual K A C Z H V + L * total (S K A C Z) H := by
  obtain ⟨L,h⟩ := uniform K A C Z
  refine ⟨L,fun H V hv => ?_⟩
  unfold farSum residual total mass
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_div_assoc, ← add_div, mul_comm L, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y hy
  have a := hv j hj y hy
  change (∑ k ∈ prior (S K A C Z) j y, weight y k) ≤ _
  exact (sum_sdiff a.1 (f:=weight y)).symm.le.trans (add_le_add le_rfl (h y j _ a))

theorem sufficient (v : IslandPortIterLog.Valid A) (p : FitsBook C Z) {R : ℝ}
    (q : ∃ᶠ H in atTop, ∃ V, valid K A C Z H V ∧
      residual K A C Z H V ≤ R * total (S K A C Z) H) : CollatzGoal.FinalBound := by
  obtain ⟨L,h⟩ := compare K A C Z
  apply ForestMenuEnergy.sufficient K A C Z v p (R:=R+L)
  apply q.mono
  rintro H ⟨V,a,b⟩
  rw [add_mul]
  exact (h H V a).trans (add_le_add b le_rfl)

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMenuResidual.compare, #[`ForestMenuExtract.uniform, `Finset.sum_sdiff]),
      (`ForestMenuResidual.sufficient, #[`ForestMenuResidual.compare, `ForestMenuEnergy.sufficient])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMenuResidual

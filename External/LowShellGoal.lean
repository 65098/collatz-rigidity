import FinalGoal
import GuardClockRestartFinal

namespace CollatzGoal
open GuardArmStrip GuardClockRestartFinal Filter

noncomputable def lowMass (T L : ℕ) : ℝ := total T L - tailMass T L

/-- Only shells satisfying 12*h < 5*T remain in this expression. -/
theorem low_eq (T L : ℕ) :
    lowMass T L = ∑ h ∈ Finset.range (T+2), if 12*h < 5*T then
      GuardRunStack.rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0 := by
  unfold lowMass total mass tailMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases e : 12*h < 5*T
  · simp [e,not_le.mpr e,GuardRunStack.rate]
  · simp [e,le_of_not_gt e,GuardRunStack.rate]

theorem low_criterion :
    FinalBound ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, lowMass T L ≤ C := by
  rw [← CollatzGoal.criterion, GuardArmStrip.criterion]
  constructor
  · rintro ⟨C,f⟩
    refine ⟨C,f.mono ?_⟩
    rintro T ⟨L,u⟩
    exact ⟨L,(sub_le_self _ (show 0 ≤ tailMass T L by
      unfold tailMass
      apply Finset.sum_nonneg
      intro h _
      split
      · unfold GuardRunStack.rate; positivity
      · exact le_rfl)).trans u⟩
  · rintro ⟨C,f⟩
    refine ⟨C+1,(f.and_eventually (vanishing 1 (by norm_num))).mono ?_⟩
    rintro T ⟨⟨L,u⟩,v⟩
    refine ⟨L,?_⟩
    unfold lowMass at u
    linarith [v L]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`CollatzGoal.lowMass, #[`GuardArmStrip.total, `GuardClockRestartFinal.tailMass]),
      (`CollatzGoal.low_eq, #[`CollatzGoal.lowMass, `GuardRunStack.rate, `GuardArmStrip.Strip]),
      (`CollatzGoal.low_criterion, #[`CollatzGoal.criterion, `GuardArmStrip.criterion,
        `GuardClockRestartFinal.vanishing, `CollatzGoal.lowMass]),
      (`GuardClockRestartFinal.vanishing, #[`IslandRestartMass.paid,
        `GuardClockRestartFinal.late, `GuardClockRestartFinal.tiny]),
      (`GuardClockRestartFinal.late, #[`OddCharge.ordered, `ChargeLanding.splitOdds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end CollatzGoal

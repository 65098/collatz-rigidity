import GuardArmMeter

namespace CollatzGoal

/-- Open target. This definition asserts no upper bound. -/
def FinalBound : Prop :=
  ∃ C : ℕ, ∀ H : ℕ, ∃ T ≥ H, ∃ L : ℕ, GuardArmMeter.pass C T L = true

theorem criterion :
    (∀ x : ℕ, 0 < x → GateTest.Converges x) ↔ FinalBound :=
  GuardArmMeter.finite

/-- Conditional only. A proof of FinalBound still has to be supplied. -/
theorem convergence_of_finalBound (bound : FinalBound) :
    ∀ x : ℕ, 0 < x → GateTest.Converges x :=
  criterion.mpr bound

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
      (`CollatzGoal.FinalBound, #[`GuardArmMeter.pass]),
      (`CollatzGoal.criterion, #[`CollatzGoal.FinalBound, `GuardArmMeter.finite]),
      (`CollatzGoal.convergence_of_finalBound, #[`CollatzGoal.FinalBound, `CollatzGoal.criterion]),
      (`GuardArmMeter.finite, #[`GuardArmMeter.passEq, `GuardArmStrip.extinct, `GuardArmStrip.uniform]),
      (`GuardArmMeter.passEq, #[`GuardArmMeter.meterEq])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end CollatzGoal

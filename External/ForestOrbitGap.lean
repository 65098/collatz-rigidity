import ForestOrbitResult
namespace ForestOrbitGap
open ForestGateFamily StripPoolPhase StripPoolAfter StripPoolCharge StripPreSpan
/-- Counting only the ternary shifts of one representative per word cannot
close the gap, even if every permitted exponent were usable. -/
theorem gap {n : ℕ} (a : 2^128≤n) :
    (2^(87*height n/100)+1)*(depth n+1)*2^(124*height n/1000) <
      GuardLinkTopWindow.K n := by
  have H := (StripPoolRates.room a).1
  have q : depth n+1≤2^speed n := by
    have := Nat.two_pow_pos (speed n)
    unfold depth horizon
    omega
  have u : 2^(87*height n/100)+1≤2^(87*height n/100+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (87*height n/100)
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul u q))
  rw [←pow_add,←pow_add]
  unfold speed GuardLinkTopWindow.K g
  exact Nat.pow_lt_pow_right (by decide) (by omega)
open Lean in
run_cmd do
  let n := `ForestOrbitGap.gap
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolRates.room, `StripPoolPhase.depth, `GuardLinkTopWindow.K, `Nat.pow_lt_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOrbitGap

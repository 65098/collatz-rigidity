import ActiveExit

namespace ExitWindow
open ActiveExit ActiveWalk

theorem nonneg (r t k : ℕ) : 0 ≤ mass r t k := by
  unfold mass
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

/-- At each clock t the shell offset r t is arbitrary. The comparison
series is independent of the choices, even for repeated shells. -/
theorem power {a b : ℕ} (l : 4*b < a) (r : ℕ → ℕ) :
    Summable (fun t => mass (r t) t (window a b t)) :=
  Summable.of_nonneg_of_le (fun t => nonneg (r t) t _) (fun t => reciprocal (r t) t _)
    (Sharp.power l)

/-- The gap threshold may also vary below the power window. -/
theorem below {a b : ℕ} (l : 4*b < a) (r k : ℕ → ℕ)
    (h : ∀ t, k t ≤ window a b t) :
    Summable (fun t => mass (r t) t (k t)) :=
  Summable.of_nonneg_of_le (fun t => nonneg (r t) t _)
    (fun t => (reciprocal _ _ _).trans (ActiveWalk.mono (h t) t)) (Sharp.power l)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ExitWindow.power, #[`ActiveExit.reciprocal, `ActiveWalk.Sharp.power]),
      (`ExitWindow.below, #[`ActiveExit.reciprocal, `ActiveWalk.mono, `ActiveWalk.Sharp.power]),
      (`ActiveExit.reciprocal, #[`ActiveExit.count]),
      (`ActiveExit.count, #[`ActiveExit.cell]),
      (`ActiveExit.cell, #[`ActiveExit.badWord, `ActiveExit.periodic]),
      (`ActiveExit.badWord, #[`InversePrefix.cut, `AdjacentLagExact.balancedMod])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ExitWindow

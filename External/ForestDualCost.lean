import ForestDualGate

namespace ForestDualCost
open ForestDualGate StripGateClock

theorem lower (n : ℕ) :
    2^bits n < (tight n+1)*((n+1)*((n+2)^6+1)^4*(12*(n+2)^6)) := by
  let J := (n+2)^6
  have g : 2^gap J ≤ 12*J := by
    rw [gap,pow_succ]
    have t := Nat.log2_self_le (by unfold J; positivity : 6*J≠0)
    omega
  let d := (n+1)*(J+1)^4*2^gap J
  have h : 2^bits n < (tight n+1)*d :=
    (Nat.div_lt_iff_lt_mul (by unfold d; positivity)).mp (Nat.lt_succ_self _)
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g))

theorem upper (n : ℕ) : cap n ≤ 2^(bits n-1) := by
  let J := (n+2)^6
  have p : 2 ≤ 2^gap J := by
    rw [gap,pow_succ]
    have := Nat.two_pow_pos (6*J).log2
    omega
  have v : cap n * 2 ≤ 2^bits n := by
    calc
      _ ≤ cap n * ((J+1)^4 * 2^gap J) := by
        apply Nat.mul_le_mul_left
        exact p.trans (Nat.le_mul_of_pos_left _ (by positivity))
      _ = tight n * ((n+1)*(J+1)^4*2^gap J) := by unfold cap; ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2)
  rw [← pow_succ]
  exact v.trans (Nat.pow_le_pow_right (by decide) (by omega))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualCost.lower, #[`Nat.div_lt_iff_lt_mul, `Nat.log2_self_le]),
      (`ForestDualCost.upper, #[`Nat.div_mul_le_self, `ForestDualGate.cap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDualCost

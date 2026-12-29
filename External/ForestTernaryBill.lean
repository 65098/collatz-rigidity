import ForestTernarySync
namespace ForestTernaryBill
open ForestGateFamily ForestTernarySync

set_option exponentiation.threshold 512 in
theorem bill {n b c : ℕ} (a : 2^128≤n) (le : b≤c) (u : c≤IslandPortRatioRelayTop.top n) :
    3^ForestTernarySync.exponent n b c≤2^(c-b+33*height n/1000000) := by
  have size : 10000000000≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have := Nat.le_self_pow (by decide : 6≠0) (n+1)
    omega
  let k := exponent n b c/306+1
  have w : 485*k ≤ c-b+33*height n/1000000 := by
    unfold IslandPortRatioRelayTop.top at u
    unfold k exponent
    omega
  calc
    _ ≤ 3^(306*k) := Nat.pow_le_pow_right (by decide) (by unfold k;omega)
    _ ≤ 2^(485*k) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) k
    _ ≤ _ := Nat.pow_le_pow_right (by decide) w

open Lean in
run_cmd do
  let n := `ForestTernaryBill.bill
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTernarySync.exponent,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTernaryBill

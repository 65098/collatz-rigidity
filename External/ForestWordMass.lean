import IslandPortRatioPoolJoint

namespace ForestWordMass
open ForestGateFamily GuardLinkFan IslandPortRatioPoolWord IslandPortRatioPoolRange StripPreSpan

theorem budget {n v : ℕ} (a : 2^128≤n) (h : 2^(98*height n/100)<v) :
    2^bits n*(2^(93*height n/100)*v+2^bits n)<v*(N n-1)^2 := by
  have H : 10000≤height n := by
    have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
    unfold height
    omega
  have z := slack a
  unfold g at z
  have b : bits n≤height n+((n+2)^6-(n+1)^6)+1 := by unfold bits cut; omega
  have r : 2^(97*height n/100-1)≤N n-1 := by
    have q := Nat.two_pow_pos (97*height n/100-1)
    unfold N
    conv_rhs => rw [show 97*height n/100=97*height n/100-1+1 by omega,pow_succ]
    omega
  have small : 2^bits n < 2^(93*height n/100)*v := by
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos (93*height n/100)))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ < 2^bits n*(2^(93*height n/100)*v+2^(93*height n/100)*v) :=
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left small _) (Nat.two_pow_pos _)
    _ = v*2^(bits n+93*height n/100+1) := by rw [pow_succ, pow_add]; ring
    _ ≤ v*(2^(97*height n/100-1))^2 := by
      rw [←pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r 2)

open Lean in
run_cmd do
  let n := `ForestWordMass.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioPoolRange.slack, `IslandPortRatioPoolWord.bits, `GuardLinkFan.N] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWordMass

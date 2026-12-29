import ForestJointCohort

namespace ForestCohortScale
open IslandPortDigitAfter GuardLinkRestart GuardLinkCohort GuardLinkFan ForestGateFamily

theorem room {n : ℕ} (a : 2^128≤n) :
    cost n^(2*2)*2^(n/16)*2^(1+2*(n/16+1)) < 2^(n/4) := by
  let c := clock (n/8)
  have w : 512*c≤n/8 := wide (by omega)
  have h : 7*(n/8)<2^c := Nat.lt_log2_self
  have s : n+2≤2^(c+1) := by rw [pow_succ]; omega
  have p := Nat.pow_le_pow_left s 6
  rw [← pow_mul] at p
  let B := (c+1)*6+5
  have b : 5*cap n+1≤2^B := by
    unfold B cap
    rw [pow_add]
    have z := Nat.two_pow_pos ((c+1)*6)
    omega
  have d : cap n+1≤2^B := by omega
  have m : cost n≤2^(B+(B+B)) := by
    rw [pow_add (2:ℕ) B (B+B),pow_add (2:ℕ) B B]
    exact Nat.mul_le_mul d (Nat.mul_le_mul d b)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m (2*2)))).trans_lt
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold B; omega)

theorem large {n : ℕ} (a : 2^128≤n) : 5≤N n := by
  have h := Nat.pow_le_pow_left (show 10≤n+1 by omega) 6
  exact (show 5≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide)
    (show 3≤97*height n/100 by unfold height; omega))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCohortScale.room, #[`IslandPortDigitAfter.wide,`Nat.lt_log2_self,`Nat.pow_lt_pow_right]),
      (`ForestCohortScale.large, #[`Nat.pow_le_pow_left,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCohortScale

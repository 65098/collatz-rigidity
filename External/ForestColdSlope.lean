import GuardLinkFlowSlope

namespace ForestColdSlope
open ForestRatioActive ForestGateFamily ForestPoolPairs GuardLinkJumpBox
open IslandPortRatioPalette GuardDualTable GuardLinkFlowSlope

theorem pos {n : ℕ} (P : Pair n) (i j : Arm n) : 0<modulus P i j := by
  rw [GuardLinkFlowCost.formula]
  positivity

theorem span {n : ℕ} (a : 2^128≤n) {P : Pair n} (p : real P) (i j : Arm n) :
    modulus P i j ≤ modulus P j i * 2^(height n/1000) := by
  have h : (n+2)^6+3≤height n/1000+(n+1)^6 := by
    have l : 1000000≤n := by omega
    suffices v : 10000*((n+2)^6+3)≤(n+1)^6+10000*(n+1)^6 by
      unfold height
      omega
    clear a
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf
    omega
  have d : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have l := (d.2 i.1).1.1
  have v := (d.2 j.1).1.2
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (level P i))
  rw [mul_assoc,←pow_add]
  exact (reciprocal a p j i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by unfold level; omega)))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestColdSlope.pos, #[`GuardLinkFlowCost.formula]),
      (`ForestColdSlope.span, #[`GuardLinkFlowSlope.reciprocal,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestColdSlope

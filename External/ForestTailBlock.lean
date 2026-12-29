import GuardLinkOrbitRows

namespace ForestTailBlock
open ForestGateFamily GuardLinkOrbitTail GuardLinkOrbitCover

theorem read {n k x z d A : ℕ} (L : Tail n k x z d) (p : 2^height n<3^k)
    (a : A≤height n) : A≤d ∧ label A x d=x/2^(d-A) ∧ x/2^(d-A)<2^A := by
  have kd : k ≤ d := L.2 ▸ ForestGateFiber.oddCount x d
  have hd : 0<d := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at p
    have := Nat.two_pow_pos (height n)
    omega
  have y : 2^height n<x := L.1.2.2 0 hd
  have h : 2^height n≤2^d := by
    apply Nat.le_of_mul_le_mul_right _ ((Nat.two_pow_pos _).trans y)
    exact (Nat.mul_le_mul_right _ p.le).trans
      ((GuardPackSpace.line L.1 L.2).1.trans (Nat.mul_le_mul_left _ (L.1.2.1.trans y.le)))
  have ad := a.trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)
  have e : label A x d=x/2^(d-A) := by
    unfold label
    conv_lhs => arg 2; rw [show d=A+(d-A) by omega, pow_add]
    rw [Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  refine ⟨ad,e,?_⟩
  rw [←e]
  have b := bound (A:=A) (Q:=1) L (by simpa using p)
  simpa using (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos A)).mp b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTailBlock.read, #[`GuardPackSpace.line,`GuardLinkOrbitCover.bound,`ForestGateFiber.oddCount])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTailBlock

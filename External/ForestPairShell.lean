import ForestPairSpectrum

namespace ForestPairShell
open ForestGateFamily

theorem shell {n u p d k M z w : ℕ} (P:p≤5*height n) (D:height n/3≤d) (U:d≤u)
    (F:ForestPairResult.Fits (u-d) p (p-k) M z w) :
    ∃ e:ℕ,e%2=1 ∧ 2^(d-height n/3)*e<2^(u-height n/3)*(5*height n+1) ∧
      (Nat.ModEq (3^p) (2^(u-height n/3)*z) (2^(u-height n/3)*w+2^(d-height n/3)*e) ∨
       Nat.ModEq (3^p) (2^(u-height n/3)*w) (2^(u-height n/3)*z+2^(d-height n/3)*e)) := by
  obtain ⟨e,E,L,R⟩ := F
  have eq : 2^(d-height n/3)*2^(u-d)=2^(u-height n/3) := by
    rw [←pow_add,show d-height n/3+(u-d)=u-height n/3 by omega]
  refine ⟨e,E,?_,?_⟩
  · rw [←eq,mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact lt_of_le_of_lt (by omega : e≤2^(u-d)*(p-k))
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)))
  · rcases R with R | R
    · left
      simpa only [mul_add,←mul_assoc,eq] using R.mul_left (2^(d-height n/3))
    · right
      simpa only [mul_add,←mul_assoc,eq] using R.mul_left (2^(d-height n/3))

theorem small {n u p d k M : ℕ} (P:p≤5*height n) (D:height n/3≤d) (U:d≤u)
    (h:2*(2^(u-height n/3)*(5*height n+1))≤3^p) :
    2*ForestPairResult.limit (u-d) (p-k) M<3^p := by
  have e : 2^(u-d)*(p-k)<2^(u-height n/3)*(5*height n+1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show u-d≤u-height n/3 by omega)))
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)))
  unfold ForestPairResult.limit
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairShell.shell, #[`Nat.ModEq.mul_left,`pow_add]),
      (`ForestPairShell.small, #[`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairShell

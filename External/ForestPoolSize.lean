import StripPoolCharge
import GuardLinkFan

namespace ForestPoolSize
open ForestGateFamily

theorem cost {n : ℕ} (a : 2^128≤n) :
    2^(height n/100)*(GuardLinkFan.N n*((n+1)*2))≤StripPoolCharge.room n := by
  have h : 100*(n+2) ≤ height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf
    omega
  have m : (n+1)*2 ≤ 2^(n+2) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self : n+1<2^(n+1)).le
  unfold GuardLinkFan.N StripPoolCharge.room
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m)).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestPoolSize.cost
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkFan.N, `StripPoolCharge.room, `Nat.lt_two_pow_self] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPoolSize

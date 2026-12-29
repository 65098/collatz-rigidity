import ForestSlotResult

namespace ForestPathCode
open Clock24 CrossScale

def code (d m i : ℕ) := (run i d + 3^m*((2+3-i%3)*2^d%3))%3^(m+1)

theorem exactCode {z d m : ℕ} (H : z%3=2) (O : odds z d=m) :
    run z d%3^(m+1)=code d m (z%2^d) := by
  have w := DeepFork.shadow (z%2^d) (z/2^d) d
  rw [Nat.mod_add_div,O] at w
  have inv : Nat.ModEq 3 (2^d*2^d) 1 := by
    rw [←mul_pow]
    simpa only [one_pow] using (show Nat.ModEq 3 (2*2) 1 by decide).pow d
  have t : Nat.ModEq 3 (2^d*(z/2^d)) (2+3-(z%2^d)%3) := by
    apply Nat.ModEq.add_left_cancel' (z%2^d)
    rw [Nat.mod_add_div]
    change z%3=_ %3
    omega
  have q : Nat.ModEq 3 (z/2^d) ((2+3-(z%2^d)%3)*2^d%3) := by
    have a := t.mul_right (2^d)
    rw [mul_right_comm] at a
    have b := inv.mul_right (z/2^d)
    rw [one_mul] at b
    exact (b.symm.trans a).trans (Nat.mod_mod ..).symm
  unfold code
  rw [w.2,←w.1,pow_succ]
  exact (q.mul_left' (3^m)).add_left _

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathCode.exactCode, #[`DeepFork.shadow,`Nat.ModEq.mul_left',`Nat.ModEq.pow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathCode

import ForestDeltaWidth

namespace ForestDeltaError
open CrossScale

def err (x t p : ℕ) : ℤ := (2:ℤ)^t*run x t - 3^p*(x:ℤ)

theorem rigid {x k t p e q z : ℕ} (H : run (x+3^k*(q+e)) t=run (x+3^k*q) t+z) :
    err (x+3^k*(q+e)) t p - err (x+3^k*q) t p = (2:ℤ)^t*z-3^(p+k)*(e:ℤ) := by
  unfold err
  rw [H,pow_add]
  push_cast
  ring

theorem nonzero {k t p e z : ℕ} (E : 0<e) (B : e<2^t) :
    (2:ℤ)^t*z-3^(p+k)*(e:ℤ)≠0 := by
  intro h
  have eq : 2^t*z=3^(p+k)*e := by exact_mod_cast sub_eq_zero.mp h
  have c := Nat.Coprime.pow t (p+k) (by decide : Nat.Coprime 2 3)
  have d : 2^t ∣ e := c.dvd_of_dvd_mul_left ⟨z,eq.symm⟩
  exact B.not_ge (Nat.le_of_dvd E d)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaError.rigid, #[`ForestDeltaError.err,`CrossScale.run]),
      (`ForestDeltaError.nonzero, #[`Nat.Coprime.pow,`Nat.Coprime.dvd_of_dvd_mul_left,`Nat.le_of_dvd])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaError

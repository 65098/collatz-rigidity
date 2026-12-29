import ForestDelayedResult

namespace ForestOddWeight
open CrossScale Clock24

theorem weight {x t i j : ℕ} (l : j<t) (e : odds x j=i) (p : run x j%2=1) :
    3*run x j*(3^(odds x t-1-i)*2^j) ≤ 2^t*run x t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have s := ChargeLanding.splitOdds x j d
  have h : i+1 ≤ odds x (j+d) := by
    obtain ⟨v,w⟩ := Nat.exists_eq_add_of_le l
    rw [w,ChargeLanding.splitOdds,odds,e,p]
    omega
  have z : 3^odds (run x j) d * run x j ≤ 2^d * run (run x j) d :=
    OddCharge.ordered _ _
  rw [←shifted,show odds (run x j) d=(odds x (j+d)-1-i)+1 by omega,pow_succ] at z
  rw [pow_add]
  exact (by convert Nat.mul_le_mul_left (2^j) z using 1 <;> ring)

theorem time {x j a c : ℕ} (lo : 2^(c-1)≤x) (v : run x j≤2^a) :
    c-1 + 3*(odds x j/2) ≤ j+a := by
  have p : 2^(3*(odds x j/2)) ≤ 3^odds x j := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^3≤3^2) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := (Nat.mul_le_mul p lo).trans ((OddCharge.ordered x j).trans (Nat.mul_le_mul_left _ v))
  rw [mul_comm,←pow_add,←pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddWeight.weight, #[`ChargeLanding.splitOdds,`Clock24.shifted,`OddCharge.ordered]),
      (`ForestOddWeight.time, #[`OddCharge.ordered,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddWeight

import ForestLotDigits

namespace ForestOddsPrice

set_option exponentiation.threshold 1024 in
theorem price {B q : ℕ} (a : 1000000≤B) (s : q≤B) (h : 57*B<100*q) :
    7^B < 2^(987*B/1000)*(4^q*3^(B-q)) := by
  have base : (7:ℕ)^1000 < 2^986*(4^570*3^430) := by decide +kernel
  have p := Nat.pow_lt_pow_left base (show B ≠ 0 by omega)
  rw [←pow_mul, Nat.mul_comm 1000, pow_mul, mul_pow, mul_pow, ←pow_mul,
      ←pow_mul, ←pow_mul, ←pow_mul] at p
  by_contra! e
  have v := Nat.pow_le_pow_left e 1000
  rw [mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul] at v
  apply (not_lt_of_ge v)
  apply p.trans_le
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  let d := q*1000-570*B
  rw [show q*1000=570*B+d by unfold d; omega,
    show 430*B=d+(B-q)*1000 by unfold d; omega,
    pow_add, pow_add, ←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddsPrice.price, #[`Nat.pow_lt_pow_left,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddsPrice

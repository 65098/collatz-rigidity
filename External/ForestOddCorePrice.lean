import ForestOddTight

namespace ForestOddCorePrice
open ForestOddTight ForestGateFamily IslandPortRatioFutureScale

theorem price {n : ℕ} (h : 2^128≤n) :
    2*(2^(height n/3)*2^(gate n-41*height n/1000000)+
    (2^gate n+1)*2^(height n/3-41*height n/1000000))<
    2^(height n/3+gate n-40*height n/1000000) := by
  have b := (scale h).1
  have d : 8≤E n := by unfold E; omega
  let e := height n/3+gate n-41*height n/1000000
  have A : height n/3+(gate n-41*height n/1000000)=e := by
    unfold e gate IslandPortRatioRelayTop.top
    omega
  have B : gate n+(height n/3-41*height n/1000000)=e := by unfold e; omega
  have C : 2^gate n+1 ≤ 2^gate n+2^gate n := Nat.add_le_add_left (Nat.two_pow_pos _) _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ C) _))
  rw [add_mul, ←pow_add, A, ←pow_add, B]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=2) (by decide) (show e+3≤height n/3+gate n-40*height n/1000000 by unfold e; omega))
  rw [pow_add]
  have := Nat.two_pow_pos e
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddCorePrice.price, #[`ForestOddTight.scale])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddCorePrice

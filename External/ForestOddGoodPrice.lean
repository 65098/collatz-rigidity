import ForestOddRigid

namespace ForestOddGoodPrice
open ForestGateFamily ForestOddTight

theorem price {n : ℕ} (h : 2^128≤n) :
    (2^gate n+1)*2^(height n/3-85*height n/1000000) <
    2^(height n/3-41*height n/1000000)*(2^(gate n-42*height n/1000000)-1) := by
  have size := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have a : 2^gate n+1 ≤ 2^(gate n+1) := by
    have := Nat.two_pow_pos (gate n)
    rw [pow_succ]
    omega
  let k := gate n-42*height n/1000000
  have b : 2^(k-1) ≤ 2^k-1 := by
    have l : 0<k := by unfold k gate IslandPortRatioRelayTop.top;omega
    have := Nat.two_pow_pos (k-1)
    rw [show 2^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel l]]
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ b)
  rw [←pow_add,←pow_add]
  unfold k gate IslandPortRatioRelayTop.top
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem half {n : ℕ} (h : 2^128≤n) :
    2*2^(height n/3-86*height n/1000000) ≤ 2^(height n/3-85*height n/1000000) := by
  have size := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at size
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddGoodPrice.half, #[`ForestOddTight.scale,`Nat.pow_le_pow_right]),
      (`ForestOddGoodPrice.price, #[`ForestOddTight.scale,`Nat.pow_lt_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddGoodPrice

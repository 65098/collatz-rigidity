import ForestBandResult

namespace ForestRangeClock
open ForestGateFamily ForestOddTight CrossScale Clock24

theorem clock {n x q k s d : ℕ} (h:2^128≤n) (K:height n/3≤2*k+height n/25)
    (Q:2^(gate n-90*height n/1000000)≤q) (S:45*height n/100<s) (D:d≤height n/50)
    (O:45*height n/100≤2*odds (x+3^k*q) (45*height n/100)+height n/25)
    (L:run (run (x+3^k*q) s) d≤2^gate n) : 53*height n/100≤s := by
  let y := x+3^k*q
  let m := odds y (45*height n/100)
  have M : m ≤ odds y (s+d) := by
    have a := ChargeLanding.splitOdds y (45*height n/100) (s+d-45*height n/100)
    rw [Nat.add_sub_of_le (by omega)] at a
    unfold m
    omega
  rw [←shifted] at L
  have bound : 3^(m+k)*2^(gate n-90*height n/1000000) ≤ 2^(s+d+gate n) := by
    rw [pow_add,pow_add,mul_assoc]
    apply le_trans _ ((OddCharge.ordered y (s+d)).trans (Nat.mul_le_mul_left _ L))
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) M)
      ((Nat.mul_le_mul_left _ Q).trans (Nat.le_add_left _ _))
  have pow : 2^(19*((m+k)/12))≤3^(m+k) := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (show 2^19≤(3:ℕ)^12 by decide) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l := (Nat.mul_le_mul_right _ pow).trans bound
  rw [←pow_add] at l
  have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp l
  have size := (StripPoolRates.room h).1
  change 45*height n/100≤2*m+height n/25 at O
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangeClock.clock, #[`OddCharge.ordered,`ChargeLanding.splitOdds,`Clock24.shifted,`StripPoolRates.room])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangeClock

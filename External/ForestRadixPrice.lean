import ForestTernaryResult

namespace ForestRadixPrice
open ForestGateFamily ForestSharpEdge

theorem price {n b c : ℕ} (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (k : ℕ) (e : k=ForestTernarySync.exponent n b c) :
    Fintype.card (Coord n)*2^k*3^k*2 <
      2^(c-(b+35*height n/1000000))*(3^(120*height n/1000000)*2^(k-120*height n/1000000)) := by
  let q := 120*height n/1000000
  have small : Fintype.card (Coord n) ≤ 2^(n+2) := by
    unfold Coord
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have bill : 3^k ≤ 2^(c-b+33*height n/1000000) := by
    rw [e]
    exact ForestTernaryBill.bill a (by omega) u
  have base : 2^(19*(q/12)) ≤ 3^q := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<3) (show 12*(q/12)≤q by omega))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^19≤3^12) _
  apply lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.mul_le_mul_right _ small) bill))
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ base))
  rw [←pow_add,←pow_add,←pow_succ,←pow_add,←pow_add]
  have h := (IslandPortRatioFutureScale.bounds a).1
  unfold IslandPortRatioFutureScale.E at h
  unfold q
  exact Nat.pow_lt_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixPrice.price, #[`ForestTernaryBill.bill,`IslandPortRatioFutureScale.bounds,
        `Nat.pow_le_pow_left,`Nat.pow_lt_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRadixPrice

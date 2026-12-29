import ForestDelayedResult

namespace ForestOddHigh
open ForestGateFamily FloorVisits CrossScale Clock24 IslandPortRatioRelayDrop IslandPortRatioRelayMask

theorem high {n b x z t u : ℕ} (h : 2^128≤n) (l : stop n≤b)
    (L : Landing (2^b) x z t) (T : t≤5*height n) (A : u≤t) :
    2^u*run x u≤2*3^odds x u*x := by
  have hpos : 0<height n := by have := (StripPoolRates.room h).1;omega
  have f : 0<fee n := by
    unfold fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
    repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact Nat.succ_pos _
  have w : 4*height n≤2^b := by
    apply le_trans (Nat.mul_le_mul_left 4 (Nat.le_succ (height n)))
    apply (Nat.le_mul_of_pos_right _ f).trans
    change level n≤2^b
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold stop at l;omega))
  have o := (ForestGateFiber.oddCount x u).trans (A.trans T)
  have c : 2*odds x u≤3*2^b := by
    omega
  have a := GuardPeakClock.loss (a:=2^b) (y:=x) u (fun i I => (L.2.2 i (I.trans_le A)).le)
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*2^b by omega)
  linarith only [a,Nat.mul_le_mul_right (2^u*run x u) c]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddHigh.high, #[`GuardPeakClock.loss,`ForestGateFiber.oddCount,`Nat.lt_log2_self])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddHigh

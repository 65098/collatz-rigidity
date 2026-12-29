import ForestBandResult

namespace ForestDeltaSlope
open ForestGateFamily ForestOddTight Clock24 FloorVisits CrossScale IslandPortRatioFutureScale

theorem slope {n x k t p q b : ℕ} (h : 2^128≤n) (X:x<2*3^k) (Q:q<2^gate n)
    (T:t≤5*height n) (D:0<t) (L:Landing (2^gate n) (x+3^k*q) b t)
    (O:odds (x+3^k*q) t=p) : 2^t≤8*3^(p+k) := by
  have lo : 2^gate n<2*b := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero D.ne'
    have a := L.2.2 s (Nat.lt_succ_self _)
    have w := L.1
    rw [run,CrossScale.T] at w
    split at w <;> omega
  obtain ⟨a,v,_⟩ := scale h
  have e : 8≤E n := by unfold E;omega
  have fee : 8*p≤2^gate n := by
    have l := (ForestGateFiber.oddCount (x+3^k*q) t).trans T
    rw [O] at l
    apply le_trans (Nat.mul_le_mul_left 8 (l.trans ((Nat.le_succ _).trans v)))
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  have room : 2≤2^gate n := Nat.pow_le_pow_right (i:=1) (n:=2) (by decide)
    (by unfold gate IslandPortRatioRelayTop.top;omega)
  have size : x+3^k*q ≤ 3^k*(2*2^gate n) := by
    have r := Nat.mul_le_mul_left (3^k) (show 2+q≤2*2^gate n by omega)
    rw [mul_add,mul_comm (3^k) 2] at r
    omega
  have line := ForestPairLine.line L O
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (gate n))
  rw [pow_add]
  linarith only [line,Nat.mul_le_mul_left (3^p) size,
    Nat.mul_le_mul_left (2^t) fee,Nat.mul_le_mul_left (2^t) lo.le,show 0≤2^gate n*2^t from Nat.zero_le _]

theorem «prefix» {i r k : ℕ} (I:i<2^r) (O:odds i r=k) : run i r<2*3^k := by
  have u := ForestSplitFiber.upper i r
  unfold OddCharge.top at u
  rw [O] at u
  have b : 2^(r-k) ≤ 2^r := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
  have w := Nat.mul_le_mul_left (3^k) (show i+2^(r-k)≤2*2^r by omega)
  linarith only [u,w,Nat.two_pow_pos r]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaSlope.slope, #[`ForestPairLine.line,`ForestOddTight.scale,`ForestGateFiber.oddCount]),
      (`ForestDeltaSlope.prefix, #[`ForestSplitFiber.upper])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaSlope

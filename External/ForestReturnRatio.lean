import ForestReturnSpace

namespace ForestReturnRatio
open ForestGateFamily Clock24 CrossScale FloorVisits ForestOddTight IslandPortRatioFutureScale

theorem ratio {n u p x y z w j : ℕ} (h : 2^128≤n) (T : u≤5*height n)
    (X : Landing (2^gate n) x z u) (Y : Landing (2^gate n) y w u)
    (E : odds x u=p) (F : odds y u=p) (J : j<u) (D : odds y j<odds x j) :
    4*run y j<3*run x j := by
  have Z : 2^gate n≤2*z := by
    cases u with
    | zero => omega
    | succ i =>
      have t := X.2.2 i (Nat.lt_succ_self i)
      rw [←X.1,run]
      unfold CrossScale.T
      split <;> omega
  have size : 32*(5*height n+1)≤2^gate n := by
    obtain ⟨b,v,_⟩ := scale h
    have pos : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
    apply (Nat.mul_le_mul_left 32 v).trans
    rw [show (32:ℕ)=2^5 by decide,←pow_add]
    unfold gate IslandPortRatioRelayTop.top
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,P⟩ := FloorVisits.label (r:=0) X J.le
  obtain ⟨B,Q⟩ := FloorVisits.label (r:=0) Y J.le
  rw [E] at P
  rw [F] at Q
  let a := odds (run x j) (u-j)
  let b := odds (run y j) (u-j)
  have lt : a+1≤b := by unfold a b;omega
  have small : a≤5*height n := (ForestGateFiber.oddCount ..).trans (by omega)
  have gap : 4*w+9*a<9*z := by have := Y.2.1;omega
  have L : 2^(u-j)*z ≤ 3^a*run x j+2^(u-j)*a := (GuardPackSpace.line A rfl).2
  have R : 3^a*3*run y j ≤ 2^(u-j)*w := by
    rw [←pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)).trans
      (GuardPackSpace.line B rfl).1
  apply Nat.lt_of_mul_lt_mul_left (a:=3^a*3)
  linarith only [L,R,Nat.mul_lt_mul_of_pos_left gap (Nat.two_pow_pos (u-j))]

open Lean in
run_cmd do
  let n := `ForestReturnRatio.ratio
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`FloorVisits.label,`ForestGateFiber.oddCount,`GuardPackSpace.line] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReturnRatio

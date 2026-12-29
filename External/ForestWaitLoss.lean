import ForestPhaseWideResult

namespace ForestWaitLoss
open ForestGateFamily Clock24 CrossScale IslandPortRatioFutureScale

theorem close {x y t b : ℕ} (e : run x t=run y t) (q : odds x t=odds y t)
    (h : ∀ j<t,2^j≤3^odds x j*2^b) : y≤x+t*2^b := by
  have bound : ∀ i≤t, OddCharge.loss x i ≤ 3^odds x i * (i * 2^b) := by
    intro i
    induction i with
    | zero => simp [OddCharge.loss,OddCharge.top,OddCharge.base,run,odds]
    | succ i ih =>
      intro l
      have m := ih (by omega)
      rw [OddCharge.exactLoss,odds]
      by_cases p : run x i%2=0
      · rw [if_pos p,p,Nat.add_zero]
        exact m.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      rw [if_neg p,show run x i%2=1 by omega,pow_succ,Nat.succ_mul i (2^b),mul_add]
      exact Nat.add_le_add (by rw [mul_comm _ 3,mul_assoc]; exact Nat.mul_le_mul_left 3 m)
        ((h i l).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))))
  have B := bound t le_rfl
  have Y := OddCharge.ordered y t
  unfold OddCharge.loss OddCharge.top OddCharge.base at B
  unfold OddCharge.top OddCharge.base at Y
  rw [←e,←q] at Y
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^odds x t by positivity)
  rw [mul_add]
  omega

theorem waitTime {n x y t : ℕ} (a : 2^128≤n) (T : t≤45*height n/100)
    (e : run x t=run y t) (q : odds x t=odds y t)
    (h : ∀ j<t,j≤2*odds x j+height n/25) : y<x+2^(15*height n/100) := by
  let b := 143*height n/1000
  obtain ⟨size,room,_⟩ := ForestOddTight.scale a
  unfold E at size
  have H (j : ℕ) (l : j<t) : 2^j≤3^odds x j*2^b := by
    have z := h j l
    have v : 2^(3*(odds x j/2))≤3^odds x j := by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left (by decide : 2^3≤3^2) _).trans
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul_right _ v)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  apply lt_of_le_of_lt (close e q H)
  apply Nat.add_lt_add_left
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show t<2^E n by omega) (Nat.two_pow_pos b))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold b E; omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestWaitLoss.close, #[`OddCharge.exactLoss,`OddCharge.ordered]),
      (`ForestWaitLoss.waitTime, #[`ForestWaitLoss.close,`ForestOddTight.scale,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWaitLoss

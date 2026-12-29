import ForestTreeResult

namespace ForestTernaryStep
open ForestGateFamily FloorVisits CrossScale Clock24

theorem segment {b c x y z t u : ℕ} (le : b≤c)
    (L : Landing (2^b) x y t) (R : Landing (2^c) x z u) :
    u≤t ∧ Landing (2^b) z y (t-u) ∧ odds z (t-u)=odds x t-odds x u := by
  have a : u≤t := le_of_not_gt fun h => (R.2.2 t h).not_ge
    (L.1 ▸ L.2.1.trans (Nat.pow_le_pow_right (by decide) le))
  refine ⟨a,⟨?_,L.2.1,?_⟩,?_⟩
  · rw [←R.1,←shifted,Nat.add_sub_of_le a,L.1]
  · intro i I
    rw [←R.1,←shifted]
    exact L.2.2 _ (by omega)
  · have q := ChargeLanding.splitOdds x u (t-u)
    rw [Nat.add_sub_of_le a,R.1] at q
    omega

theorem close {n b c x y z t : ℕ} (le : b≤c) (lo : 2^(b-1)≤z)
    (L : Landing (2^b) x z t) (R : Landing (2^b) y z t)
    (q : odds x t=odds y t) (d : t≤5*height n) (v : y≤2^c) :
    y<x+2^(c+2-b)*(5*height n+1) := by
  have A := GuardPackSpace.line L q
  have B := GuardPackSpace.line R rfl
  have g : z*y≤z*x+y*odds y t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right y A.2,Nat.mul_le_mul_right x B.1]
  have w : 2^c≤z*2^(c+2-b) := by
    apply le_trans _ (Nat.mul_le_mul_right _ lo)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e : y*odds y t<z*(2^(c+2-b)*(5*height n+1)) := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (v.trans w)).trans_lt
      (Nat.mul_lt_mul_of_pos_left ((ForestGateFiber.oddCount ..).trans_lt (Nat.lt_succ_of_le d))
        ((Nat.two_pow_pos _).trans_le w))
  apply Nat.lt_of_mul_lt_mul_left (a:=z)
  linarith only [g,e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTernaryStep.segment, #[`Clock24.shifted,`ChargeLanding.splitOdds]),
      (`ForestTernaryStep.close, #[`GuardPackSpace.line,`ForestGateFiber.oddCount])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTernaryStep

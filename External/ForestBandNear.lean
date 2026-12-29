import ForestPhaseWideResult

namespace ForestBandNear
open Clock24 CrossScale ForestGateFamily ForestOddTight IslandPortRatioRelayTop

theorem near {n x y t u : ℕ} (h : 2^128≤n) (X : x≤2^top n) (Y : y≤2^top n)
    (T : t≤u) (U : u≤5*height n) (E : run x t=run y t) (P : odds x u=odds y u)
    (L : ∀ i<u,2^gate n<run x i) (R : ∀ i<u,2^gate n<run y i)
    (D : 2^(height n/3-44*height n/1000000)≤Nat.dist x y) :
    ∃ i<t,run x i≤2^(gate n+45*height n/1000000) ∨ run y i≤2^(gate n+45*height n/1000000) := by
  have tu : 0<t := by
    by_contra! k
    have eq : x=y := by simpa [Nat.eq_zero_of_le_zero k,run] using E
    rw [eq,Nat.dist_self] at D
    exact (Nat.two_pow_pos _).not_ge D
  have posX : 0<run x t := GateTest.pos x t ((Nat.two_pow_pos _).trans (L 0 (tu.trans_le T)))
  have posY : 0<run y t := GateTest.pos y t ((Nat.two_pow_pos _).trans (R 0 (tu.trans_le T)))
  obtain ⟨b,v,_⟩ := scale h
  have d : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
  have le : gate n+45*height n/1000000≤top n := by unfold gate top; omega
  have cap : 2^(top n+2-(gate n+45*height n/1000000))*(5*height n+1)≤
      2^(height n/3-44*height n/1000000) := by
    apply (Nat.mul_le_mul_left _ v).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate top; omega)
  have q := ForestMixedWitness.earlier P T E
  by_contra! g
  have A := ForestDelayOrder.near le Y (T.trans U) E q posX (fun i I => (g i I).1)
  have B := ForestDelayOrder.near le X (T.trans U) E.symm q.symm posY (fun i I => (g i I).2)
  unfold Nat.dist at D
  omega

open Lean in
run_cmd do
  let n := `ForestBandNear.near
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestMixedWitness.earlier,`ForestDelayOrder.near,`GateTest.pos,`ForestOddTight.scale] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestBandNear

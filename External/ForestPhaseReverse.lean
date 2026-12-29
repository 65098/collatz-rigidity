import ForestPairRead

namespace ForestPhaseReverse
open ForestGateFamily FloorVisits Clock24 ForestOddTight

theorem reverse {n u p z : ℕ} {W:Finset ℕ} (h:2^128≤n) (T:u≤5*height n)
    (U:height n/3≤u) (L:∀ x∈W,Landing (2^gate n) x z u ∧ odds x u=p)
    (H:∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n)) :
    ∀ x∈W,∀ y∈W,x/2^(height n/3)≤y/2^(height n/3)+1 := by
  intro x X y Y
  obtain ⟨A,B⟩ := L x X
  obtain ⟨C,D⟩ := L y Y
  have sc := (scale h).1
  have ep : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
  have Z := IslandPortGateDest.highSide A (by omega)
  have lo : 2^(gate n-1)≤z := by
    have g : 0<gate n := by unfold gate;omega
    rw [←Nat.sub_add_cancel g,pow_succ] at Z
    change 2^(gate n-1)*2 < 2*z at Z
    omega
  have v := ForestTernaryStep.close (room h).2.1 lo C A (D.trans B.symm) T (H x X)
  have r := ForestOddTranslateRoom.room h
  have q : x/2^(height n/3)≤(y+2^(height n/3))/2^(height n/3) := Nat.div_le_div_right (show x≤y+2^(height n/3) by omega)
  rwa [Nat.add_div_right _ (Nat.two_pow_pos _)] at q

theorem two {n u p z : ℕ} {W:Finset ℕ} (h:2^128≤n) (T:u≤5*height n)
    (U:height n/3≤u) (L:∀ x∈W,Landing (2^gate n) x z u ∧ odds x u=p)
    (H:∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n)) (N:W.Nonempty) :
    ∃ q,∀ x∈W,x/2^(height n/3)=q ∨ x/2^(height n/3)=q+1 := by
  obtain ⟨y,Y,m⟩ := Finset.exists_min_image W (fun x=>x/2^(height n/3)) N
  refine ⟨y/2^(height n/3),?_⟩
  intro x X
  have b := reverse h T U L H x X y Y
  specialize m x X
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseReverse.reverse, #[`ForestTernaryStep.close,`ForestOddTranslateRoom.room]),
      (`ForestPhaseReverse.two, #[`ForestPhaseReverse.reverse,`Finset.exists_min_image])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseReverse

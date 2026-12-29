import ForestBandResult

namespace ForestDeltaSelect
open Finset ForestGateFamily ForestOddTight IslandPortRatioFutureScale

theorem select {n p : ℕ} {V:Finset ℕ} (h:2^128≤n) (P:p≤5*height n)
    (B:2^(gate n-180*height n/1000000)<V.card) (g:ℕ→ℤ)
    (H:∀ q∈V,∀ v∈V,3*(g q-g v)≤2*(p:ℤ)) :
    ∃ W⊆V,2^(gate n-181*height n/1000000)<W.card ∧ ∃ z:ℤ,∀ q∈W,g q=z := by
  obtain ⟨v,Y,m⟩ := exists_min_image V g (card_pos.mp ((Nat.two_pow_pos _).trans B))
  let F : ℕ → Fin (5*height n+1) := fun q =>
    ⟨min (g q-g v).toNat (5*height n),Nat.lt_succ_of_le (min_le_right ..)⟩
  have value (q) (Q:q∈V) : ((F q).val:ℤ)=g q-g v := by
    have := H q Q v Y
    have := m q Q
    simp only [F]
    omega
  have fee : Fintype.card (Fin (5*height n+1))*2^(gate n-181*height n/1000000)<V.card := by
    obtain ⟨c,b,_⟩ := scale h
    have e : 8≤E n := by unfold E;omega
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ B
    apply (Nat.mul_le_mul_right _ b).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  obtain ⟨W,S,D,G⟩ := IslandPortRatioFutureSync.pigeon F fee
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans D)
  refine ⟨W,S,D,g x,?_⟩
  intro q Q
  have e := value q (S Q)
  rw [G q Q x X,value x (S X)] at e
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaSelect.select, #[`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon,`Finset.exists_min_image])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaSelect

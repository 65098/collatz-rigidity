import ForestTriRich

namespace ForestTriGroup
open ForestGateFamily ForestOddTight Finset

theorem group {U:Finset ℕ} {P:Fin 4→Fin 4→ℕ→Prop} {n:ℕ} (h:2^128≤n)
    (B:2^(gate n-185*height n/1000000)<U.card)
    (H:∀ q∈U,∃ i k:Fin 4,i≠k ∧ P i k q) :
    ∃ i k:Fin 4,i≠k ∧ ∃ K⊆U,2^(gate n-186*height n/1000000)<K.card ∧ ∀ q∈K,P i k q := by
  choose! i k G using H
  have size := (scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have fee : Fintype.card (Fin 4 × Fin 4)*2^(gate n-186*height n/1000000)<U.card := by
    rw [show Fintype.card (Fin 4 × Fin 4)=2^4 by decide,←pow_add]
    apply lt_of_le_of_lt _ B
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top; omega)
  obtain ⟨K,S,b,E⟩ := IslandPortRatioFutureSync.pigeon (fun q => (i q,k q)) fee
  obtain ⟨v,V⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  refine ⟨i v,k v,(G v (S V)).1,K,S,b,?_⟩
  intro q Q
  obtain ⟨a,c⟩ := Prod.mk.inj (E v V q Q)
  rw [a,c]
  exact (G q (S Q)).2

theorem mass {n j N:ℕ} (h:2^128≤n) (J:j<height n/5)
    (B:2^(gate n-185*height n/1000000)<3^(j+1)*N) : 2^(14*height n/100)<N := by
  have size := (StripPoolRates.room h).1
  have e : 3^(j+1)≤2^(100*(j/63+1)) := by
    apply le_trans (Nat.pow_le_pow_right (n:=3) (by decide) (show j+1≤63*(j/63+1) by omega))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  by_contra! f
  apply B.not_ge
  apply (Nat.mul_le_mul e f).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriGroup.group, #[`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon]),
      (`ForestTriGroup.mass, #[`StripPoolRates.room,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriGroup

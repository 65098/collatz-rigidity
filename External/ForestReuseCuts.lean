import ForestReuseCap
import ForestTriGroup

namespace ForestReuseCuts
open ForestGateFamily ForestOddTight Finset IslandPortRatioFutureScale

theorem cuts {n s:ℕ} {U:Finset ℕ} {P:ℕ→ℕ→ℕ→Prop} (h:2^128≤n) (S:s≤5*height n)
    (B:2^(14*height n/100)<U.card) (H:∀ q∈U,∃ i<s,∃ k<s,P q i k) :
    ∃ i<s,∃ k<s,∃ L⊆U,2^(139*height n/1000)<L.card ∧ ∀ q∈L,P q i k := by
  have step (q : ℕ) : ∃ c : Fin (s+1) × Fin (s+1),q∈U →
      c.1.val<s ∧ c.2.val<s ∧ P q c.1.val c.2.val := by
    by_cases Q:q∈U
    · obtain ⟨i,I,k,K,A⟩ := H q Q
      exact ⟨(⟨i,by omega⟩,⟨k,by omega⟩),fun _=>⟨I,K,A⟩⟩
    exact ⟨(0,0),fun b=>(Q b).elim⟩
  choose f F using step
  have fee : Fintype.card (Fin (s+1) × Fin (s+1))*2^(139*height n/1000)<U.card := by
    obtain ⟨c,b,_⟩ := scale h
    have e : 8≤E n := by unfold E;omega
    rw [Fintype.card_prod,Fintype.card_fin]
    have d : s+1≤2^E n := by omega
    apply lt_of_le_of_lt _ B
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul d d)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨L,I,D,G⟩ := IslandPortRatioFutureSync.pigeon f fee
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans D)
  have g := F x (I X)
  refine ⟨_,g.1,_,g.2.1,L,I,D,?_⟩
  intro q Q
  rw [G x X q Q]
  exact (F q (I Q)).2.2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReuseCuts.cuts, #[`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReuseCuts

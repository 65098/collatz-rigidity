import ForestTreeDouble
import ForestTreeSum

namespace ForestTreeCommon
open ForestTreeSum ForestTreeWeight ForestGateFamily ForestOddTight Finset IslandPortRatioFutureScale

theorem common {n : ℕ} {S W:Finset ℕ} {f:ℕ→ℕ} (h:2^128≤n)
    (B:2^(gate n-182*height n/1000000)<S.card)
    (G:∀ q∈S,loss W ((gate n+3)/4) q<2000*height n/1000000 ∧
        loss (W.image f) ((gate n+3)/4) (f q)<2000*height n/1000000) :
    ∃ j,j+28≤gate n/4 ∧ ∃ V⊆S,2^(gate n-183*height n/1000000)<V.card ∧
      ∀ q∈V,∀ d<28,full W (j+d) q ∧ full (W.image f) (j+d) (f q) := by
  have step (q : ℕ) : ∃ j : Fin (gate n/4+1),q∈S → j.val+28≤gate n/4 ∧
      ∀ d<28,full W (j.val+d) q ∧ full (W.image f) (j.val+d) (f q) := by
    by_cases a : q∈S
    · obtain ⟨j,L,M⟩ := ForestTreeDouble.both h (fun i=>full W i q)
        (fun i=>full (W.image f) i (f q)) (G q a).1 (G q a).2
      exact ⟨⟨j,by omega⟩,fun _=>⟨L,M⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose F A using step
  have fee : Fintype.card (Fin (gate n/4+1))*2^(gate n-183*height n/1000000)<S.card := by
    obtain ⟨c,b,_⟩ := scale h
    have e : 8≤E n := by unfold E;omega
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ B
    have v : gate n/4+1≤5*height n+1 := by unfold gate IslandPortRatioRelayTop.top;omega
    apply (Nat.mul_le_mul_right _ (v.trans b)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  obtain ⟨V,I,D,J⟩ := IslandPortRatioFutureSync.pigeon F fee
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans D)
  refine ⟨(F x).val,(A x (I X)).1,V,I,D,?_⟩
  intro q Q
  rw [J x X q Q]
  exact (A q (I Q)).2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeCommon.common, #[`ForestTreeDouble.both,`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeCommon

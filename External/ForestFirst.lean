import GuardFastVisits
import ForestRich

namespace ForestFirst
open ForestFast GuardSourceTower IslandPortReturn

theorem sub (K : ℕ → ℕ → ℕ → ℕ) (h : ℕ) : fast K h ⊆ DepthPool.pool h :=
  Finset.sdiff_subset

theorem reg {K : ℕ → ℕ → ℕ → ℕ} {h x : ℕ} (m : x ∈ fast K h) : StripWidths.Regular h x := by
  refine ⟨sub K h m,fun e => ?_⟩
  exact (Finset.mem_sdiff.mp m).2 (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl e))))

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (K : ℕ → ℕ → ℕ → ℕ) :
    ¬Summable (mass (fast K)) :=
  ForestRich.remove (DepthTree.survives bad) (ForestFast.paid K)

theorem cover (K : ℕ → ℕ → ℕ → ℕ) : ∀ j, ∀ y∈fast K j,
    ∃ i≤j, ∃ x∈low (fast K) 0 i, y∈fiber (fast K) i x j := by
  intro j y m
  obtain ⟨i,l,p⟩ := earliest (fun h => (sub K h).trans (GuardBloomCost.fitsPool h)) m
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp l),p⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFirst.sub, #[`Finset.sdiff_subset]),
      (`ForestFirst.reg, #[`ForestFirst.sub, `Finset.mem_sdiff]),
      (`ForestFirst.survives, #[`ForestRich.remove, `DepthTree.survives, `ForestFast.paid]),
      (`ForestFirst.cover, #[`IslandPortReturn.earliest, `ForestFirst.sub, `GuardBloomCost.fitsPool])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFirst

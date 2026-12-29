import IslandPortVisitLane
import StripReturnLane
import IslandPortSquareClock
import StripAnchor
import ForestRich

namespace ForestTwin
open GuardSourceTower IslandPortThin IslandPortLateFee IslandPortEarliestFee Classical
open StripReturnLane IslandPortSquareClock
noncomputable section

def pool (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (j : ℕ) :=
  (IslandPortVisitLane.keep K (clock A) j ∩
    repeatSet K (clock A) (fun n => (n+1)^3) id j) \ StripAnchor.loss StripAnchor.orbit j

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (va : IslandPortIterLog.Valid A) : ¬Summable (mass (pool K A)) := by
  have sub : ∀ j, mark K (clock A) j ⊆ DepthPool.pool j := fun j =>
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨u,b,s⟩ := StripReturnLane.cubic
  have v := StripReturn.paid sub u b s
  have n : ¬Summable (mass (long (clock A) base)) := by
    intro e
    obtain ⟨x,l,b⟩ := bad
    exact b (CollatzGoal.criterion.mpr (IslandPortSquareClock.sufficient (below A) (price va) e) x l)
  have z := ForestRich.remove (ForestRich.remove (ForestRich.remove n
    (IslandPortVisitLane.paid K (clock A))) v) (StripAnchor.paid StripAnchor.orbitFits)
  intro p
  apply z
  apply Summable.of_nonneg_of_le (fun i => by unfold mass; positivity) _ p
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy',o⟩ := Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨?_,o⟩
  obtain ⟨l,f⟩ := Finset.mem_sdiff.mp hy'
  obtain ⟨m,c⟩ := Finset.mem_sdiff.mp l
  obtain ⟨a,e⟩ := Finset.mem_filter.mp m
  have r := (Finset.mem_sdiff.mp a).1
  have t : y ∈ mark K (clock A) j := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨r,fun w => c (Finset.mem_union.mpr (.inl w))⟩,e⟩
  refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨r,c⟩, Finset.mem_filter.mpr ⟨t,?_⟩⟩
  exact Classical.byContradiction fun q => f (Finset.mem_filter.mpr ⟨t,q⟩)

open Lean in
run_cmd do
  let n := `ForestTwin.survives
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestRich.remove, `IslandPortSquareClock.sufficient, `StripAnchor.paid, `StripReturnLane.cubic,
      `StripReturn.paid, `IslandPortVisitLane.paid] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end
end ForestTwin

import ForestLiveFloor
import ForestTurnRate
import TurnSeries

namespace ForestTurnShare
open ForestLiveRate GuardSourceTower LeakSeries

noncomputable def share (j : ℕ) : ℝ :=
  (OrbitPower.shell (2^j):ℝ)/(livePool j).card

theorem pos (j : ℕ) : 0 < mass livePool j := by
  by_contra! h
  have a := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤8*(1+(j.sqrt:ℝ))) h
  linarith only [a,ForestLiveFloor.bound j]

theorem split (j : ℕ) : term j = 2 * share j * mass livePool j := by
  have h := pos j
  unfold mass at h
  have n : ((livePool j).card:ℝ) ≠ 0 := by intro e; rw [e,zero_div] at h; exact h.false
  unfold term share mass
  rw [pow_succ]
  field_simp

theorem unit (j : ℕ) : share j ≤ 1 := by
  apply le_of_mul_le_mul_right _ (pos j)
  linarith only [split j,ForestTurnRate.compare j]

theorem criterion : (∀ x, 0<x → GateTest.Converges x) ↔
    Summable (fun j : ℕ => share j / (1+(j.sqrt:ℝ))) := by
  rw [TurnSeries.criterion]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun _ => by unfold share; positivity) _ (h.mul_left 4)
    intro j
    rw [div_le_iff₀ (by positivity),split]
    linarith only [mul_le_mul_of_nonneg_left (ForestLiveFloor.bound j)
      (by unfold share; positivity : 0≤share j)]
  intro h
  obtain ⟨C,p,v⟩ := ForestLiveRate.bound
  apply Summable.of_nonneg_of_le (fun _ => by unfold term; positivity) _ (h.mul_left (2*C))
  intro j
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),split]
  linarith only [mul_le_mul_of_nonneg_left (v j) (by unfold share; positivity : 0≤share j)]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTurnShare.pos, #[`ForestLiveFloor.bound]),
      (`ForestTurnShare.split, #[`ForestTurnShare.pos, `ForestTurnShare.share]),
      (`ForestTurnShare.unit, #[`ForestTurnShare.split, `ForestTurnRate.compare]),
      (`ForestTurnShare.criterion, #[`ForestTurnShare.split, `TurnSeries.criterion, `ForestLiveRate.bound, `ForestLiveFloor.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTurnShare

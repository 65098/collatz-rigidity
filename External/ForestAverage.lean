import ForestFirst
import ForestScoreCost
import ForestVariable

namespace ForestAverage
open ForestFast GuardBloomCost GuardSourceTower GuardFastVisits GuardWalkVolume
open GuardRatioHigh StripStopping GateTest Filter
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ)

theorem fit : Fits (fast K) := fun h => (ForestFirst.sub K h).trans (fitsPool h)

theorem bound (D : ActiveWalk.Budget) (H : ℕ) :
    total (fast K) H ≤ charge D (A+2) 0 * StripWeighted.stock D (fast K) 0 +
      factor D * ForestScoreCost.cost (fast K) A H := by
  apply le_trans _ (ForestScoreCost.bound D (fit K) A H)
  apply ForestVariable.atCut (A:=IslandPortReturn.fiber (fast K)) H _ (ForestFirst.cover K)
  intro i x m
  have u := (Finset.mem_filter.mp m).1
  exact scoreBound (fast K) (ForestFirst.sub K) D
    (Finset.mem_range.mp (fit K i u)) (ForestFirst.reg u).2 le_rfl

theorem grows (bad : ∃ x, 0<x ∧ ¬Converges x) :
    Tendsto (ForestScoreCost.cost (fast K) A) atTop atTop := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply tendsto_atTop.2
  intro R
  let B := charge D (A+2) 0 * StripWeighted.stock D (fast K) 0
  have a : ∃ N, B+factor D*R < total (fast K) N := by
    by_contra! b
    exact ForestFirst.survives bad K (summable_of_sum_range_le (fun i => by unfold mass;positivity) b)
  obtain ⟨N,v⟩ := a
  filter_upwards [eventually_ge_atTop N] with H h
  have m : total (fast K) N ≤ total (fast K) H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by unfold mass;positivity)
  apply le_of_mul_le_mul_left _ (GuardWalkRich.pos D)
  exact le_of_add_le_add_left (v.le.trans (m.trans (bound K A D H)))

theorem sufficient {R : ℝ} (q : ∃ᶠ H in atTop, ForestScoreCost.cost (fast K) A H ≤ R) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨H,a,b⟩ := (q.and_eventually ((grows K A ⟨x,p,n⟩).eventually (eventually_gt_atTop R))).exists
  exact b.not_ge a

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestAverage.bound, #[`ForestVariable.atCut, `ForestScoreCost.bound, `GuardFastVisits.scoreBound]),
      (`ForestAverage.grows, #[`ForestAverage.bound, `ForestFirst.survives]),
      (`ForestAverage.sufficient, #[`ForestAverage.grows, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestAverage

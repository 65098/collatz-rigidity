import ForestSandwich
import IslandPortVisitBand

namespace ForestCluster
open ForestFast GuardBloomCost GuardSourceTower GuardFastVisits GuardWalkVolume
open GuardRatioHigh StripStopping GateTest Filter IslandPortVisitBand
variable (K : ℕ → ℕ → ℕ → ℕ)
noncomputable section

def pool (j : ℕ) := fast K j \ cleared (fast K) j

theorem many {j x : ℕ} (p : x∈pool K j) :
    rank (IslandPortVisitCut.index j) ≤ (history (fast K) j x).card :=
  IslandPortVisitBand.many _ (Finset.mem_sdiff.mp p).1 (Finset.mem_sdiff.mp p).2

theorem subset (j : ℕ) : pool K j ⊆ DepthPool.pool j :=
  Finset.sdiff_subset.trans (ForestFirst.sub K j)

theorem fit : Fits (pool K) := fun j => (subset K j).trans (fitsPool j)

theorem bound (A H : ℕ) (D : ActiveWalk.Budget) :
    total (pool K) H ≤ charge D (A+2) 0 * StripWeighted.stock D (pool K) 0 +
      factor D * ForestScoreCost.cost (pool K) A H := by
  apply le_trans _ (ForestScoreCost.bound D (fit K) A H)
  apply ForestVariable.atCut (A:=IslandPortReturn.fiber (pool K)) H
  · intro i x m
    have u := (Finset.mem_filter.mp m).1
    exact scoreBound _ (subset K) D
      (Finset.mem_range.mp (fit K i u)) (ForestFirst.reg (Finset.mem_sdiff.mp u).1).2 le_rfl
  intro j y m
  obtain ⟨i,l,p⟩ := IslandPortReturn.earliest (fit K) m
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp l),p⟩

theorem grows (bad : ∃ x, 0<x ∧ ¬Converges x) (A : ℕ) :
    Tendsto (ForestScoreCost.cost (pool K) A) atTop atTop := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply tendsto_atTop.2
  intro R
  let B := charge D (A+2) 0 * StripWeighted.stock D (pool K) 0
  have a : ∃ N, B+factor D*R < total (pool K) N := by
    by_contra! b
    have s : ¬Summable (mass (pool K)) := ForestRich.remove (ForestFirst.survives bad K)
      (IslandPortVisitBand.paid _ (ForestFirst.sub K))
    exact s (summable_of_sum_range_le (fun i => by unfold mass;positivity) b)
  obtain ⟨N,v⟩ := a
  filter_upwards [eventually_ge_atTop N] with H h
  have m : total (pool K) N ≤ total (pool K) H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by unfold mass;positivity)
  apply le_of_mul_le_mul_left _ (GuardWalkRich.pos D)
  exact le_of_add_le_add_left (v.le.trans (m.trans (bound K A H D)))

theorem sufficient (A : ℕ) {R : ℝ} (q : ∃ᶠ H in atTop, ForestScoreCost.cost (pool K) A H ≤ R) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨H,a,b⟩ := (q.and_eventually ((grows K ⟨x,p,n⟩ A).eventually (eventually_gt_atTop R))).exists
  exact b.not_ge a
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCluster.many, #[`IslandPortVisitBand.many]),
      (`ForestCluster.bound, #[`ForestVariable.atCut, `ForestScoreCost.bound, `GuardFastVisits.scoreBound]),
      (`ForestCluster.grows, #[`ForestCluster.bound, `IslandPortVisitBand.paid]),
      (`ForestCluster.sufficient, #[`ForestCluster.grows, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCluster

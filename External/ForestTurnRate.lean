import ForestLiveRate
import LeakSeries
import Proofs.OrbitBoundary
import StripLaw

namespace ForestTurnRate
open ForestLiveRate GuardSourceTower LeakSeries Finset Classical Filter
open scoped Topology

theorem compare (j : ℕ) : term j ≤ 2 * mass livePool j := by
  unfold term OrbitPower.shell mass
  rw [StripLaw.count,pow_succ]
  apply le_trans _ (show ((livePool j).card:ℝ)/2^j = 2 * ((livePool j).card / (2^j*2:ℝ)) by field_simp).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t h
  have h := (@Finset.mem_filter ℕ (fun t => 2^j≤t ∧ OrbitWindows.Boundary t) (fun _ => Classical.propDecidable _) _ _).mp h
  obtain ⟨m,_,p,q⟩ := h
  exact mem_filter.mpr ⟨by rwa [pow_succ'],fun e => OrbitBoundary.disjoint p q _ _ e.1⟩

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, term j ≤ C/(1+(j.sqrt:ℝ)) := by
  obtain ⟨C,p,h⟩ := ForestLiveRate.bound
  refine ⟨2*C,by positivity,fun j => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (compare j) (by positivity : (0:ℝ)≤1+j.sqrt)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j) (by norm_num)

theorem tendsto : Tendsto term atTop (𝓝 0) := by
  obtain ⟨C,p,h⟩ := bound
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨q,b⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop (q*q)] with j l
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold term; positivity)]
  apply (h j).trans_lt
  have g : (q:ℝ)≤j.sqrt := Nat.cast_le.mpr (Nat.le_sqrt.mpr l)
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ e).mp (b.trans_le (by linarith))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTurnRate.compare, #[`OrbitBoundary.disjoint, `StripLaw.count]),
      (`ForestTurnRate.bound, #[`ForestLiveRate.bound, `ForestTurnRate.compare]),
      (`ForestTurnRate.tendsto, #[`ForestTurnRate.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTurnRate

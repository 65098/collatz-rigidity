import ForestTwin
import ForestVariable

namespace ForestTwinCost
open IslandPortSquareClock ForestTwin IslandPortEarliestFee IslandPortLateFee IslandPortThin
open GuardSourceTower GuardBloomCost GateTest Filter Classical IslandPortVisitBand
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)

def cost (H : ℕ) : ℝ :=
  ∑ i∈Finset.range H, ∑ x∈low base 0 i,
    amount (lane (clock A) (pool K A)) i x H / 2^(i+1)

theorem bound (H : ℕ) : total (pool K A) H ≤ cost K A H := by
  apply ForestVariable.atCut (A:=lane (clock A) (pool K A)) H (fun _ _ _ => le_rfl)
  intro j y m
  have v := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp m).1).2).1
  obtain ⟨i,l,t,p⟩ := first (IslandPortSquareClock.mono A) (Finset.mem_filter.mp v).2
  exact ⟨i,l,_,p,Finset.mem_filter.mpr ⟨m,t,rfl⟩⟩

theorem returns {i x j y : ℕ} (p : x∈low base 0 i) (l : i≤j)
    (m : y∈lane (clock A) (pool K A) i x j) :
    (rank (IslandPortVisitCut.index j) ≤ (history (IslandPortVisitLane.far K (clock A)) j y).card ∧
      ∀ t∈history (IslandPortVisitLane.far K (clock A)) j y, i≤t ∧ t<j ∧
        t∈IslandPortVisitBill.block (IslandPortVisitCut.index j) ∧
        y%2^(t+1)∈lane (clock A) (ForestFast.fast K) i x t ∧ code t (y%2^(t+1))=code j y) ∧
    ∃ n, (n+1)^6+1≤j ∧ j<(n+2)^6+1 ∧
      n < ((Finset.Ico ((n+1)^6+1) j).filter
        fun t => i≤t ∧ y%2^(t+1)∈lane (clock A) (ForestFast.fast K) i x t).card := by
  obtain ⟨u,b⟩ := Finset.mem_filter.mp m
  obtain ⟨s,t⟩ := Finset.mem_inter.mp (Finset.mem_sdiff.mp u).1
  refine ⟨IslandPortVisitLane.after K _ (IslandPortSquareClock.mono A) l p
    (Finset.mem_filter.mpr ⟨s,b⟩),?_⟩
  have v := StripReturnLane.recent (K:=K) (f:=fun n => (n+1)^3) (q:=id)
    (IslandPortSquareClock.mono A) p (y:=y) (j:=j) (Finset.mem_filter.mpr ⟨t,b⟩)
  simpa only [StripReturn.edge,← pow_mul,show 3*2=6 by decide,id_eq] using v

theorem delay {j y k m t : ℕ} (p : y∈pool K A j) (a : k≤j)
    (l : 96≤j-k) (b : j≤(j-k)^8)
    (g : m≤j+1+(j-k)) (d : t+(j+1+(j-k)-m)<2^((j-k)/48)) :
    CrossScale.run y m≠CrossScale.run (y%2^(k+1)) t := by
  obtain ⟨q,v⟩ := Finset.mem_sdiff.mp p
  have z := (Finset.mem_sdiff.mp (Finset.mem_inter.mp q).1).1
  exact StripAnchor.delay (Finset.mem_range.mp (fitsPool j z)) a l b v g d

theorem grows (va : IslandPortIterLog.Valid A) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    Tendsto (cost K A) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  have a : ∃ N, R < total (pool K A) N := by
    by_contra! b
    exact ForestTwin.survives bad K va (summable_of_sum_range_le (fun i => by unfold mass;positivity) b)
  obtain ⟨N,v⟩ := a
  filter_upwards [eventually_ge_atTop N] with H h
  have m : total (pool K A) N ≤ total (pool K A) H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by unfold mass;positivity)
  exact v.le.trans (m.trans (bound K A H))

theorem sufficient (va : IslandPortIterLog.Valid A) {R : ℝ} (q : ∃ᶠ H in atTop, cost K A H ≤ R) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨H,a,b⟩ := (q.and_eventually ((grows K A va ⟨x,p,n⟩).eventually (eventually_gt_atTop R))).exists
  exact b.not_ge a
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinCost.delay, #[`StripAnchor.delay]),
      (`ForestTwinCost.bound, #[`ForestVariable.atCut, `IslandPortEarliestFee.first]),
      (`ForestTwinCost.returns, #[`IslandPortVisitLane.after, `StripReturnLane.recent]),
      (`ForestTwinCost.grows, #[`ForestTwin.survives, `ForestTwinCost.bound]),
      (`ForestTwinCost.sufficient, #[`ForestTwinCost.grows, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinCost

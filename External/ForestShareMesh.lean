import StripMesh
import IslandPortLowShare
import FinalGoal

namespace ForestShareMesh
open Filter StripMesh GateTest GuardRunStack IslandLadderMass IslandPortLowShare
open ForestLiveRate ForestTurnShare GuardSourceTower CollatzGoal

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ k in atTop, Good k →
      ε ≤ ∑ i ∈ Finset.range (width k), ratio (k+1+i)/(1+((k+1+i).sqrt:ℝ)) := by
  obtain ⟨c,p,u⟩ := StripMesh.forced bad
  obtain ⟨C,b,h⟩ := ForestLiveRate.bound
  let D := 2*(C+1)
  have d : 0<D := by unfold D; positivity
  have row (j : ℕ) (l : 2^24≤j) : LeakSeries.term j ≤
      D*(ratio j/(1+(j.sqrt:ℝ))+4*rate exceptional j) := by
    rw [ForestTurnShare.split]
    have a := (le_div_iff₀ (by positivity : 0<1+(j.sqrt:ℝ))).mpr
      ((h j).trans (show C≤C+1 by linarith))
    calc
      _ ≤ 2*share j*((C+1)/(1+(j.sqrt:ℝ))) :=
        mul_le_mul_of_nonneg_left a (by unfold share; positivity)
      _ = D*(share j/(1+(j.sqrt:ℝ))) := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (IslandPortLowShare.error l) d.le
  have e : 0<c/D/8 := by positivity
  obtain ⟨N,f⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (rate exceptional)).eventually (gt_mem_nhds e))
  refine ⟨c/D/2,by positivity,?_⟩
  filter_upwards [u,eventually_ge_atTop N,eventually_ge_atTop (2^24)] with k w l r
  intro g
  have s := ((summable_nat_add_iff (k+1)).mpr IslandLadderMass.paid).sum_le_tsum
    (Finset.range (width k)) (fun _ _ => by unfold rate; positivity)
  have small : (∑ i ∈ Finset.range (width k), rate exceptional (k+1+i)) < c/D/8 := by
    simpa only [Nat.add_comm (k+1)] using s.trans_lt (f (k+1) (by omega))
  have v := (w g).trans (Finset.sum_le_sum
    (s:=Finset.range (width k)) (fun i _ => row (k+1+i) (by omega)))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,mul_comm D] at v
  linarith only [small,(div_le_iff₀ d).mpr v]

theorem sufficient (tiny : ∀ ε : ℝ, 0<ε → ∃ᶠ k in atTop,
    Good k ∧ (∑ i ∈ Finset.range (width k), ratio (k+1+i)/(1+((k+1+i).sqrt:ℝ))) < ε) :
    FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨ε,e,f⟩ := forced ⟨x,p,n⟩
  obtain ⟨k,⟨g,l⟩,u⟩ := ((tiny ε e).and_eventually f).exists
  exact l.not_ge (u g)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestShareMesh.forced, #[`StripMesh.forced, `ForestTurnShare.split, `ForestLiveRate.bound,
        `IslandPortLowShare.error, `IslandLadderMass.paid]),
      (`ForestShareMesh.sufficient, #[`ForestShareMesh.forced, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestShareMesh

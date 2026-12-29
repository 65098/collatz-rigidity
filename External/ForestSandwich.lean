import ForestAverage
import ForestReverse
import ForestDisjoint

namespace ForestSandwich
open ForestFast GuardBloomCost GuardSourceTower ForestScoreCost Filter GuardWalkVolume

theorem upper (K : ℕ → ℕ → ℕ → ℕ) (A H : ℕ) :
    ForestScoreCost.cost (fast K) A H ≤ 4 * total (fast K) H := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply le_trans _ (mul_le_mul_of_nonneg_left (ForestDisjoint.bound (fast K) H) (by norm_num : (0:ℝ)≤4))
  unfold ForestScoreCost.cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (ForestReverse.bound D (ForestFirst.sub K) (ForestFirst.reg (Finset.mem_filter.mp hx).1) A H)
    (by positivity)

theorem iffBound (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ) :
    (∃ R : ℝ, ∃ᶠ H in atTop, ForestScoreCost.cost (fast K) A H ≤ R) ↔ Summable (mass (fast K)) := by
  constructor
  · rintro ⟨R,a⟩
    obtain ⟨D⟩ := ActiveWalk.existsBudget
    apply summable_of_sum_range_le
      (c:=GuardRatioHigh.charge D (A+2) 0 * StripWeighted.stock D (fast K) 0 + factor D * R)
      (fun i => by unfold mass; positivity)
    intro N
    obtain ⟨H,b,l⟩ := (a.and_eventually (eventually_ge_atTop N)).exists
    have m : total (fast K) N ≤ total (fast K) H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) (fun _ _ _ => by unfold mass;positivity)
    exact (m.trans (ForestAverage.bound K A D H)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (GuardWalkRich.pos D).le))
  · intro s
    refine ⟨4 * ∑' j, mass (fast K) j, Eventually.frequently (Eventually.of_forall ?_)⟩
    intro H
    exact (upper K A H).trans (mul_le_mul_of_nonneg_left
      (s.sum_le_tsum _ (fun _ _ => by unfold mass; positivity)) (by norm_num))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSandwich.upper, #[`ForestReverse.bound, `ForestDisjoint.bound]),
      (`ForestSandwich.iffBound, #[`ForestSandwich.upper, `ForestAverage.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSandwich

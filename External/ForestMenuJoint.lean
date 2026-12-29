import GuardMissEnergy
import ForestMenuResidual

namespace ForestMenuJoint
open ForestMenuEnergy ForestMenuResidual ForestMenuLocal GuardSourceTower GuardBloomCost
open StripHarmonic IslandPortMenuFee Finset Classical Filter GuardMissEnergy
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

def cost (H : ℕ) (V : Selection) :=
  bill (S K A C Z) H (fun i x =>
    min (∑ k∈prior (S K A C Z) i x \ V i x, weight x k)
      (GuardMissEnergy.next (S K A C Z) H i x))

theorem bound (D : ActiveWalk.Budget) :
    ∃ L : ℝ, ∀ H V, valid K A C Z H V →
      total (S K A C Z) H ^ 2 ≤ 8*GuardTwinEnergy.capital D *
        (cost K A C Z H V + (L+97)*total (S K A C Z) H) := by
  obtain ⟨L,h⟩ := ForestMenuExtract.uniform K A C Z
  refine ⟨max L 0,fun H V hv => ?_⟩
  apply (GuardMissEnergy.joint _ H D (fits K A C Z)).trans
  apply mul_le_mul_of_nonneg_left _ (by have := GuardTwinEnergy.positive D; positivity)
  rw [show max L 0 + 97 = (max L 0 + 96) + 1 by ring,add_mul,one_mul,← add_assoc]
  apply add_le_add _ le_rfl
  unfold cost GuardMissEnergy.bill total mass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_div_assoc,← add_div,mul_comm (max L 0 + 96),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y hy
  have a := hv j hj y hy
  have z : old (S K A C Z) j y ≤ (∑ k∈prior (S K A C Z) j y \ V j y, weight y k) + max L 0 := by
    change (∑ k∈prior (S K A C Z) j y, weight y k) ≤ _
    exact (sum_sdiff a.1 (f:=weight y)).symm.le.trans
      (add_le_add le_rfl ((h y j _ a).trans (le_max_left _ _)))
  unfold both
  dsimp only
  rw [← min_add_add_right]
  apply min_le_min
  · rw [← add_assoc]
    exact (StripHarmonic.compare (large K A C Z) j y).trans (add_le_add z le_rfl)
  exact le_add_of_nonneg_right (by have := le_max_right L (0:ℝ); linarith)

theorem sufficient (v : IslandPortIterLog.Valid A) (p : FitsBook C Z) {R : ℝ}
    (q : ∃ᶠ H in atTop, ∃ V, valid K A C Z H V ∧
      cost K A C Z H V ≤ R*total (S K A C Z) H) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra z
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨L,b⟩ := bound K A C Z D
  apply survives K A C Z v p ⟨x,l,z⟩
  apply summable_of_sum_range_le (c:=max 0 (8*GuardTwinEnergy.capital D*(R+L+97)))
    (fun i => by unfold mass; positivity)
  intro N
  obtain ⟨H,⟨V,a,f⟩,g⟩ := (q.and_eventually (eventually_ge_atTop N)).exists
  have m : total (S K A C Z) N ≤ total (S K A C Z) H :=
    sum_le_sum_of_subset_of_nonneg (range_mono g) (fun _ _ _ => by unfold mass; positivity)
  apply m.trans
  rcases le_or_gt (total (S K A C Z) H) 0 with e|e
  · exact e.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply le_of_mul_le_mul_right _ e
  linarith only [b H V a,mul_le_mul_of_nonneg_left f (GuardTwinEnergy.positive D).le]

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMenuJoint.bound, #[`GuardMissEnergy.joint, `ForestMenuExtract.uniform,
        `StripHarmonic.compare, `ForestMenuEnergy.large, `Finset.sum_sdiff]),
      (`ForestMenuJoint.sufficient, #[`ForestMenuJoint.bound, `ForestMenuEnergy.survives,
        `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMenuJoint

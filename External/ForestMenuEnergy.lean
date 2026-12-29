import IslandPortMenuPool
import StripHarmonic
import GuardTwinEnergy

namespace ForestMenuEnergy
open GuardSourceTower GuardBloomCost GuardTwinEnergy Finset Classical Filter
open StripAnchor IslandPortMenuFee
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → Table)

def S (j : ℕ) := StripCousinPool.pool K A j \ IslandPortMenuPool.loss C Z j

theorem twin (j : ℕ) : S K A C Z j ⊆ ForestTwin.pool K A j :=
  Finset.sdiff_subset.trans Finset.sdiff_subset

theorem fits : Fits (S K A C Z) := fun j =>
  (twin K A C Z j).trans (ForestTwinHarmonic.fits K j)

theorem large : StripHarmonic.large (S K A C Z) := by
  intro i x p
  have z := (mem_inter.mp (mem_sdiff.mp (twin K A C Z i p)).1).1
  obtain ⟨m,n⟩ := mem_sdiff.mp z
  by_contra! b
  exact n (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨m,b⟩)))))

theorem survives (v : IslandPortIterLog.Valid A) (p : FitsBook C Z)
    (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) : ¬Summable (mass (S K A C Z)) :=
  ForestRich.remove (StripCousinPool.survives K A bad v) (IslandPortMenuPool.paid C Z p)

def farSum (H : ℕ) := ∑ j∈range H,
  (∑ y∈S K A C Z j, StripHarmonic.old (S K A C Z) j y)/(2:ℝ)^(j+1)

theorem compare (H : ℕ) :
    energy (S K A C Z) H ≤ farSum K A C Z H + 96*total (S K A C Z) H := by
  unfold energy farSum total mass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s:=S K A C Z j) fun y _ => StripHarmonic.compare (large K A C Z) j y)
    (by positivity))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem square (D : ActiveWalk.Budget) (H : ℕ) :
    total (S K A C Z) H ^ 2 ≤ 4 * capital D *
      (farSum K A C Z H + 97 * total (S K A C Z) H) := by
  apply (GuardTwinEnergy.square _ D (fits K A C Z) H).trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D; positivity)
  linarith only [compare K A C Z H]

theorem sufficient (v : IslandPortIterLog.Valid A) (p : FitsBook C Z) {R : ℝ}
    (q : ∃ᶠ H in atTop, farSum K A C Z H ≤ R*total (S K A C Z) H) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra z
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply survives K A C Z v p ⟨x,l,z⟩
  apply summable_of_sum_range_le (c:=max 0 (4*capital D*(R+97)))
    (fun i => by unfold mass; positivity)
  intro N
  obtain ⟨H,f,g⟩ := (q.and_eventually (eventually_ge_atTop N)).exists
  have m : total (S K A C Z) N ≤ total (S K A C Z) H :=
    sum_le_sum_of_subset_of_nonneg (range_mono g) (fun _ _ _ => by unfold mass; positivity)
  apply m.trans
  rcases le_or_gt (total (S K A C Z) H) 0 with e|e
  · exact e.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply le_of_mul_le_mul_right _ e
  linarith only [square K A C Z D H,mul_le_mul_of_nonneg_left f (positive D).le]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMenuEnergy.twin, #[`Finset.sdiff_subset]),
      (`ForestMenuEnergy.fits, #[`ForestTwinHarmonic.fits, `ForestMenuEnergy.twin]),
      (`ForestMenuEnergy.large, #[`ForestMenuEnergy.twin]),
      (`ForestMenuEnergy.survives, #[`ForestRich.remove, `StripCousinPool.survives, `IslandPortMenuPool.paid]),
      (`ForestMenuEnergy.compare, #[`StripHarmonic.compare, `ForestMenuEnergy.large]),
      (`ForestMenuEnergy.square, #[`GuardTwinEnergy.square, `ForestMenuEnergy.compare]),
      (`ForestMenuEnergy.sufficient, #[`ForestMenuEnergy.survives, `ForestMenuEnergy.square,
        `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end ForestMenuEnergy

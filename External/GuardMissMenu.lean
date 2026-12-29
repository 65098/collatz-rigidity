-- Lean 4.30.0-rc2. The smaller side of the uncovered pairs alone must be quadratic.
import GuardMissPair
namespace GuardMissMenu
open GuardMissEnergy GuardMissPair GuardTwinEnergy GuardBloomCost GuardSourceTower
open ForestMenuResidual ForestMenuEnergy IslandPortMenuFee Filter
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "P" => S K A C Z
def cost (H : ℕ) (V : Selection) := bill P H (smaller P H V)
theorem upper (H : ℕ) (V : Selection) : cost K A C Z H V ≤ residual K A C Z H V :=
  leBill P H (v:=incoming P V) (fun _ _ _ => min_le_left _ _)
theorem lower : ∃ L : ℝ, ∀ H V, valid K A C Z H V →
    total P H ^2 ≤ 8*capital D*(cost K A C Z H V + L*total P H) := by
  obtain ⟨L,z⟩ := ForestMenuResidual.compare K A C Z
  refine ⟨2*L+193,fun H V v => ?_⟩
  apply (joint P H D (ForestMenuEnergy.fits K A C Z)).trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D; positivity)
  have a := loss P H V
  change bill P H (both P H) + 2*residual K A C Z H V ≤ cost K A C Z H V + 2*energy P H at a
  linarith only [a,z H V v,ForestMenuEnergy.compare K A C Z H]

theorem sufficient (v : IslandPortIterLog.Valid A) (p : FitsBook C Z) (R : ℝ)
    (q : ∃ᶠ H in atTop, ∃ V, valid K A C Z H V ∧
      16*capital D*cost K A C Z H V ≤ total P H ^2 + R*total P H) :
    CollatzGoal.FinalBound := by
  obtain ⟨L,z⟩ := lower K A C Z D
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra n
  apply ForestMenuEnergy.survives K A C Z v p ⟨x,l,n⟩
  apply summable_of_sum_range_le (c:=max 0 (R+16*capital D*L)) (fun _ => by unfold mass;positivity)
  intro N
  obtain ⟨H,⟨V,a,t⟩,h⟩ := (q.and_eventually (eventually_ge_atTop N)).exists
  have m : total P N ≤ total P H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by unfold mass;positivity)
  apply m.trans
  by_contra! b
  have e := mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt b) ((le_max_left _ _).trans_lt b)
  linarith only [e,t,z H V a]
#print axioms upper
#print axioms lower
#print axioms sufficient
end
end GuardMissMenu

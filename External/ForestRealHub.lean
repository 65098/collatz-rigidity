import GuardMissMenu
import IslandPortRealCover

namespace ForestRealHub
open GuardMissPair GuardTwinEnergy GuardSourceTower GuardBloomCost ForestMenuResidual
open ForestMenuEnergy IslandPortRealCover Finset Filter Classical

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "P" => S K A C Z

theorem hub (D : ActiveWalk.Budget) :
    ∃ L : ℝ, ∀ H V, valid K A C Z H V → 0 < total P H →
      ∃ i < H, ∃ x∈P i, total P H / (8*capital D) - L ≤ smaller P H V i x := by
  obtain ⟨L,f⟩ := GuardMissMenu.lower K A C Z D
  refine ⟨L,fun H V hv pos => ?_⟩
  have ne : ((range H).sigma P).Nonempty := by
    by_contra t
    have z : total P H = 0 := by
      apply sum_eq_zero
      intro i a
      have e : P i = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨x,b⟩ =>
        t ⟨⟨i,x⟩,mem_sigma.mpr ⟨a,b⟩⟩
      simp [mass,e]
    exact pos.ne' z
  obtain ⟨⟨i,x⟩,t,best⟩ := exists_max_image _ (fun z : (j : ℕ) × ℕ =>
    smaller P H V z.1 z.2) ne
  obtain ⟨l,u⟩ := mem_sigma.mp t
  refine ⟨i,mem_range.mp l,x,u,?_⟩
  let M := smaller P H V i x
  have cap : GuardMissMenu.cost K A C Z H V ≤ M * total P H := by
    unfold GuardMissMenu.cost GuardMissEnergy.bill total mass
    rw [mul_sum]
    apply sum_le_sum
    intro j a
    rw [← mul_div_assoc,mul_comm M,← nsmul_eq_mul,← sum_const]
    exact div_le_div_of_nonneg_right (sum_le_sum fun y d =>
      best ⟨j,y⟩ (mem_sigma.mpr ⟨a,d⟩)) (by positivity)
  have c : 0 < 8*capital D := by have := positive D; positivity
  rw [sub_le_iff_le_add,div_le_iff₀ c]
  apply le_of_mul_le_mul_right _ pos
  change total P H * total P H ≤ (M + L) * (8*capital D) * total P H
  linarith only [f H V hv, mul_le_mul_of_nonneg_left cap c.le]

theorem forced {F : Plan} (v : IslandPortIterLog.Valid A) (p : sizeOK F)
    (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (R : ℝ) :
    let U := S K A labels (book F)
    ∀ᶠ H in atTop, ∀ V : Selection, (∀ i<H, ∀ x∈U i, RealCover K A F x i (V i x)) →
      ∃ i<H, ∃ x∈U i, R < incoming U V i x ∧ R < outgoing U H V i x := by
  intro U
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨L,f⟩ := hub K A labels (book F) D
  have c : 0 < 8*capital D := by have := positive D; positivity
  have big : ∃ N, max 0 ((R+L)*(8*capital D)) < total U N := by
    by_contra! b
    exact survives K A labels (book F) v (IslandPortRealCover.fits p) bad
      (summable_of_sum_range_le (fun i => by unfold mass; positivity) b)
  obtain ⟨N,n⟩ := big
  filter_upwards [eventually_ge_atTop N] with H h V w
  have a : total U N ≤ total U H := sum_le_sum_of_subset_of_nonneg
    (range_mono h) (fun _ _ _ => by unfold mass; positivity)
  obtain ⟨pos,e⟩ := max_lt_iff.mp (n.trans_le a)
  obtain ⟨i,l,x,m,t⟩ := f H V (fun j g y b =>
    IslandPortRealCover.convert K A F (w j (mem_range.mp g) y b)) pos
  have r : R < total U H / (8*capital D) - L := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ c]
    exact e
  exact ⟨i,l,x,m,lt_min_iff.mp (r.trans_le t)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRealHub.hub, #[`GuardMissMenu.lower, `Finset.exists_max_image]),
      (`ForestRealHub.forced, #[`ForestRealHub.hub, `ForestMenuEnergy.survives,
        `IslandPortRealCover.convert, `IslandPortRealCover.fits])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRealHub

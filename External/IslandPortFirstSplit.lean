-- Lean 4.30.0-rc2. An unconditional two-case consequence of any counterexample.
import IslandPortBoundedGrove
namespace IslandPortFirstSplit
open IslandPortEarliestFee IslandPortLateFee IslandPortThin GuardSourceTower
open GuardBloomBands IslandPortOnline IslandPortSubgrid GateTest Filter Classical
noncomputable section
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {T : ℕ → ℕ} (a : Monotone T) :
    (∀ R : ℝ, ∃ i x H, x∈low base 0 i ∧ R<amount (lane T base) i x H) ∨
    (∀ C : ℝ, 0≤C → ∀ w d : ℕ, ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        S⊆IslandPortBoundedGrove.layer T C w d h) := by
  by_cases q : Summable (mass (long T base))
  · exact .inr (fun _ c => IslandPortBoundedGrove.forced bad q c)
  left
  intro R
  by_contra! v
  apply q
  apply summable_of_sum_range_le (c:=max R 0) (fun _ => by unfold mass;positivity)
  intro H
  apply IslandPortEarliestFee.cap (P:=base) (A:=lane T base)
    (fun h => Finset.sdiff_subset.trans (GuardBloomCost.fitsPool h)) (le_max_right _ _)
    (fun i x t N => (v i x N t).trans (le_max_left _ _))
  intro j y m
  obtain ⟨u,l⟩ := Finset.mem_filter.mp m
  obtain ⟨h,f,g,t⟩ := IslandPortEarliestFee.first a l
  exact ⟨h,f,_,t,Finset.mem_filter.mpr ⟨u,g,rfl⟩⟩
#print axioms forced
end
end IslandPortFirstSplit

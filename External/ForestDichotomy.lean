import ForestLane
import ForestLowMass
import ForestHigh

namespace ForestDichotomy
open GuardSourceTower GuardBloomBands IslandPortThin IslandPortEarliestFee IslandPortLateFee
open IslandPortOnline IslandPortSubgrid ForestReturn GuardWalkWeight GateTest Filter Classical
noncomputable section

def LateBound (T : ℕ → ℕ) (K : ℕ) (R : ℝ) :=
  ∀ i x H, x∈low base 0 i →
    amount (lane T (StripVolume.high K)) i x H ≤ R*StripStopping.fee i x

theorem paid {T : ℕ → ℕ} (a : Monotone T) {K : ℕ} {R : ℝ}
    (c : 0≤R) (v : LateBound T K R) : Summable (mass (long T base)) := by
  have s := ForestLane.paid (S:=StripVolume.high K) a c v
  apply Summable.of_nonneg_of_le (fun j => by unfold mass;positivity) _
    ((ForestLowMass.paid K).add s)
  intro j
  have t : long T base j ⊆ StripVolume.low K j ∪ long T (StripVolume.high K) j := by
    intro y e
    obtain ⟨p,b⟩ := Finset.mem_filter.mp e
    have u := (Finset.mem_sdiff.mp p).1
    apply Finset.mem_union.mpr
    rcases le_or_gt (StripWidths.gap j y) K with l|l
    · exact .inl (Finset.mem_filter.mpr ⟨u,l⟩)
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨u,l⟩,b⟩)
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card t).trans (Finset.card_union_le _ _))) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {T : ℕ → ℕ} (a : Monotone T) (K : ℕ) :
    (∀ R : ℝ, ∃ i x H, x∈low base 0 i ∧
      R*StripStopping.fee i x < amount (lane T (StripVolume.high K)) i x H) ∨
    (∀ C : ℝ, 0≤C → ∀ w : ℕ, ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        ∀ x∈S, ∀ r<2^w, let y := x+2^(h+1)*r
        C * StripStopping.fee h x < volume (StripVolume.high (ForestHigh.threshold K h x)) (h+w) y (T h) ∧ C * StripStopping.fee h x < ledger (h+w) y (T h)) := by
  by_cases q : Summable (mass (long T base))
  · exact .inr (fun _ c w => ForestHigh.forced bad q c w K)
  left
  intro R
  by_contra! v
  apply q
  apply paid a (K:=K) (le_max_right R 0)
  intro i x H e
  exact (v i x H e).trans (mul_le_mul_of_nonneg_right (le_max_left R 0)
    (by unfold StripStopping.fee; positivity))
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDichotomy.paid, #[`ForestLane.paid, `ForestLowMass.paid]),
      (`ForestDichotomy.forced, #[`ForestDichotomy.paid, `ForestHigh.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDichotomy

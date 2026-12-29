import ForestWindowGrid
import ForestLane
import IslandPortGapJoin

namespace ForestFast
open GuardSourceTower IslandPortThin IslandPortLateFee IslandPortEarliestFee
open ForestWindow GuardBloomBands IslandPortSubgrid IslandPortOnline GateTest Filter Classical
noncomputable section

variable (K : ℕ → ℕ → ℕ → ℕ)
def removed (j : ℕ) := IslandPortGapJoin.drop K j ∪ ForestSix.slow j
def fast (j : ℕ) := DepthPool.pool j \ removed K j

theorem paid : Summable (mass (removed K)) :=
  ForestWindowGrid.unionPaid (IslandPortGapJoin.paid K) ForestSix.paid

theorem gap {T j y} (p : y∈rest (removed K) T j) :
    IslandPortGapJoin.Free K j y ∧
    j < (StripWidths.gap j y+1)^5 := by
  have m := ForestWindowGrid.sub (removed K) T j p
  have a := (Finset.mem_sdiff.mp p).2
  constructor
  · exact IslandPortGapJoin.free K m (fun b => a (Finset.mem_union.mpr (.inl b)))
  by_contra! v
  exact a (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨m,v⟩)))

def late (T : ℕ → ℕ) (R : ℝ) := ∀ i x H, x∈low base 0 i →
    amount (lane T (fast K)) i x H ≤ R*StripStopping.fee i x

theorem control {T : ℕ → ℕ} (a : Monotone T) {R : ℝ} (c : 0≤R) (v : late K T R) :
    Summable (mass (long T base)) := by
  have s := ForestLane.paid (S:=fast K) a c v
  apply Summable.of_nonneg_of_le (fun j => by unfold mass;positivity) _ ((paid K).add s)
  intro j
  have t : long T base j ⊆ removed K j ∪ long T (fast K) j := by
    intro y e
    obtain ⟨p,b⟩ := Finset.mem_filter.mp e
    apply Finset.mem_union.mpr
    by_cases l : y∈removed K j
    · exact .inl l
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp p).1,l⟩,b⟩)
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card t).trans (Finset.card_union_le _ _))) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {T : ℕ → ℕ} (a : Monotone T) :
    (∀ R : ℝ, ∃ i x H, x∈low base 0 i ∧
      R*StripStopping.fee i x < amount (lane T (fast K)) i x H) ∨
    (∀ C : ℝ, 0≤C → ∀ A w : ℕ, ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        ∀ x∈S, x∈rest (removed K) T h ∧ ∀ r<2^w,
          C < ForestRatio.score (rest (removed K) T) A (h+w) (x+2^(h+1)*r) (T h)) := by
  by_cases q : Summable (mass (long T base))
  · exact .inr (fun _ c A w => ForestWindowGrid.forced bad (paid K) q A w c)
  left
  intro R
  by_contra! v
  apply q
  apply control K a (le_max_right R 0)
  intro i x H e
  exact (v i x H e).trans (mul_le_mul_of_nonneg_right (le_max_left R 0)
    (by unfold StripStopping.fee; positivity))

theorem sufficient {T : ℕ → ℕ} (a : Monotone T) {R C : ℝ} (b : 0≤R) (c : 0≤C)
    (v : late K T R) (A w : ℕ)
    (q : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      ∀ x∈rest (removed K) T h, ∃ r<2^w,
        ForestRatio.score (rest (removed K) T) A (h+w) (x+2^(h+1)*r) (T h) ≤ C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra z
  have u := ForestWindowGrid.forced ⟨x,p,z⟩ (paid K) (control K a b v) A w c
  obtain ⟨k,f,h,l,d,t⟩ := (q.and_eventually u).exists
  obtain ⟨B,D,S,I,J,_,g,s⟩ := t 64 le_rfl (by decide)
  obtain ⟨y,e,_⟩ := ForestPredict.avoid g ∅ (by simp)
  obtain ⟨r,m,n⟩ := f h l d y (s y e).1
  exact (s y e).2 r m |>.not_ge n
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFast.paid, #[`IslandPortGapJoin.paid, `ForestSix.paid]),
      (`ForestFast.gap, #[`ForestWindowGrid.sub]),
      (`ForestFast.control, #[`ForestLane.paid, `ForestFast.paid]),
      (`ForestFast.sufficient, #[`ForestFast.control, `ForestWindowGrid.forced, `CollatzGoal.criterion]),
      (`ForestFast.forced, #[`ForestFast.control, `ForestWindowGrid.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFast

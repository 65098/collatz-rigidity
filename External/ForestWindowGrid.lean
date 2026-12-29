import ForestWindow
import ForestRatio
import GuardRatioGrid
import ForestSix

namespace ForestWindowGrid
open ForestWindow IslandPortThin IslandPortLateFee GuardSourceTower GateTest Filter
open GuardBloomBands IslandPortSubgrid IslandPortOnline GuardRatioGrid Classical
noncomputable section

def cut (E : ℕ → Finset ℕ) (T : ℕ → ℕ) (B : ℝ) (w h : ℕ) :=
  (GuardWalkRich.lifted w h ∪ (ForestSparse.dense h ∪ (long T base h ∪ E h))) ∪
  (Finset.range (2^w)).biUnion (fun r => StripScaled.poor (rest E T) B w r h)

theorem unionPaid {P Q : ℕ → Finset ℕ} (p : Summable (mass P)) (q : Summable (mass Q)) :
    Summable (mass (fun h => P h ∪ Q h)) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold mass;positivity) _ (p.add q)
  intro h
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)

theorem sub (E T j) : rest E T j ⊆ DepthPool.pool j :=
  Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)

theorem paid {E T} (e : Summable (mass E)) (q : Summable (mass (long T base)))
    {B : ℝ} (b : 0≤B) (w : ℕ) : Summable (mass (cut E T B w)) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have l : Summable (mass (GuardWalkRich.lifted w)) := by
    apply Summable.of_nonneg_of_le (fun h => by unfold mass;positivity) _ (GuardWalkRich.paid D b w)
    intro h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)) (by positivity)
  apply unionPaid (unionPaid l (unionPaid ForestSparse.paid (unionPaid q e)))
  have fit : GuardBloomCost.Fits (rest E T) := fun j => (sub E T j).trans (GuardBloomCost.fitsPool j)
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (StripScaled.poor (rest E T) B w r) h :=
    summable_sum fun r a => StripScaled.paid fit b (Finset.mem_range.mp a)
  apply Summable.of_nonneg_of_le (fun h => by unfold mass;positivity) _ z
  intro h
  simp only [mass,← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {E T}
    (e : Summable (mass E)) (q : Summable (mass (long T base)))
    (A w : ℕ) {C : ℝ} (c : 0≤C) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ Light L B F S I J ∧
        ∀ x∈S, x∈rest E T h ∧ ∀ r<2^w,
          C < ForestRatio.score (rest E T) A (h+w) (x+2^(h+1)*r) (T h) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have z : 0≤GuardRatioGrid.cost D A C w := mul_nonneg (nonneg D A c) (by positivity)
  filter_upwards [IslandPortPredictBand.forced _ (paid e q z w) bad] with k t
  obtain ⟨h,p,u,_,v⟩ := t
  refine ⟨h,p,u,fun L l r => ?_⟩
  obtain ⟨B,F,S,I,J,g,y,o⟩ := v L l r
  refine ⟨B,F,S,I,J,g,o,fun x m => ?_⟩
  have ex := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ (Finset.mem_filter.mp (y m)).1)).2
  simp only [cut,Finset.mem_union,not_or] at ex
  have root : x∈base h := Finset.mem_sdiff.mpr ⟨g.1 m,ex.1.2.1⟩
  have a : x∈rest E T h := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨root,ex.1.2.2.1⟩,ex.1.2.2.2⟩
  refine ⟨a,fun i b => ?_⟩
  have px := Finset.mem_range.mp (GuardBloomCost.fitsPool h (g.1 m))
  have v : x+2^(h+1)*i<2^(h+w+1) := by
    have j := Nat.mul_le_mul_left (2^(h+1)) b
    rw [Nat.mul_succ,← pow_add,show h+1+w=h+w+1 by omega] at j;omega
  have reg : x+2^(h+1)*i∉StripLaw.except (h+w) := fun j =>
    ex.1.1 (Finset.mem_image.mpr ⟨_,j,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt px]⟩)
  by_contra! f
  apply ex.2
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr b,Finset.mem_filter.mpr ⟨a,?_⟩⟩
  intro H
  apply (ForestWindow.cutoff root w i H).trans
  apply (ForestRatio.scored (sub E T) D v reg f).trans
  rw [GuardRatioGrid.cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (feeBound h x w i) (nonneg D A c)
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestWindowGrid.paid, #[`StripScaled.paid, `ForestWindowGrid.unionPaid]),
      (`ForestWindowGrid.forced, #[`ForestWindowGrid.paid, `ForestWindow.cutoff, `ForestRatio.scored])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWindowGrid

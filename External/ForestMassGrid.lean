import ForestAll
import ForestProfile
import GuardRankNormal

namespace ForestMassGrid
open GuardSourceTower GuardSourceGrid GuardBloomBands BandGrid GateTest Filter Classical
open ForestReturn IslandPortOnline IslandPortSubgrid
noncomputable section

def drop (C : ℝ) (w h : ℕ) :=
  ForestSparse.dense h ∪ (Finset.range (2^w)).biUnion (fun r => ForestAll.poor DepthPool.pool C w r h)

theorem paid {C : ℝ} (c : 0≤C) (w : ℕ) : Summable (mass (drop C w)) := by
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (ForestAll.poor DepthPool.pool C w r) h :=
    summable_sum fun r a => ForestAll.paid GuardBloomCost.fitsPool c (Finset.mem_range.mp a)
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (ForestSparse.paid.add z)
  intro h
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))) (by positivity)

def Rich (C : ℝ) (w h x : ℕ) :=
  ∀ r<2^w, ∃ H, C < volume DepthPool.pool (h+w) (x+2^(h+1)*r) H

theorem node {C : ℝ} {w h x H k d : ℕ}
    (m : x∈rows (BandClean.clean (drop C w) H) k d h) :
    Rich C w h x ∧
    ∀ W≥ForestSparse.span h, (h.log2+1)*(ForestPairs.hits h W x).card < 2^W := by
  have v := (BandBranch.inside m).2
  have a := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  constructor
  · intro r l
    by_contra! b
    exact a (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨v,b⟩⟩)))
  intro W l
  have z : (h.log2+1)*(ForestPairs.hits h (ForestSparse.span h) x).card < 2^(ForestSparse.span h) := by
    by_contra! b
    exact a (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨v,b⟩)))
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool h v)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (ForestMonotone.bound h x _ W l p))
  rw [← mul_assoc]
  have b := Nat.mul_lt_mul_of_pos_right z (Nat.two_pow_pos (W-ForestSparse.span h))
  rwa [← pow_add,Nat.add_sub_of_le l] at b

theorem short {C : ℝ} {w h x H k d : ℕ}
    (m : x∈rows (BandClean.clean (drop C w) H) k d h) (a : 2^128≤h) :
    ∃ r<2^GuardRankNormal.width h, ¬GuardSourceBloom.Ext DepthPool.pool (GuardRankNormal.width h) r h x := by
  have v := (BandBranch.inside m).2
  exact GuardRankNormal.gap a (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp v).1).1).2

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {C : ℝ} (c : 0≤C) (w : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ S ⊆ kept (drop C w) k h ∧
        (∀ x∈S, Rich C w h x) ∧ ¬ForestProfile.Menu L B D S I J := by
  filter_upwards [IslandPortPredictBand.forced _ (paid c w) bad] with k a
  obtain ⟨h,p,b,_,u⟩ := a
  refine ⟨h,p,b,fun L l r => ?_⟩
  obtain ⟨B,D,S,I,J,g,t,q⟩ := u L l r
  have s : S ⊆ kept (drop C w) k h := t.trans (Finset.filter_subset _ _)
  refine ⟨B,D,S,I,J,g,s,fun _ e => (node (s e)).1,?_⟩
  rintro ⟨Z,z,f⟩
  obtain ⟨x,e,v⟩ := ForestPredict.avoid q Z z
  obtain ⟨y,c,d⟩ := f x e
  exact v y c d
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMassGrid.paid, #[`ForestAll.paid, `ForestSparse.paid]),
      (`ForestMassGrid.node, #[`BandBranch.inside, `ForestMonotone.bound]),
      (`ForestMassGrid.short, #[`GuardRankNormal.gap, `BandBranch.inside]),
      (`ForestMassGrid.forced, #[`ForestMassGrid.node, `ForestPredict.avoid, `IslandPortPredictBand.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMassGrid

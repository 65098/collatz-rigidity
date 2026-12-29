-- Lean 4.30.0-rc2. Richness before the parent deadline or divergent eligible mass.
import IslandPortLateFee
import IslandPortPredictBand
namespace IslandPortLocalMass
open IslandPortEarliestFee IslandPortLateFee IslandPortThin GuardSourceTower
open ForestReturn IslandPortReturn GuardBloomBands IslandPortOnline IslandPortSubgrid
open BandGrid Classical GateTest Filter
noncomputable section

def early (T : ℕ → ℕ) (j : ℕ) := base j \ long T base j

theorem rem {h x w r y : ℕ} (l : x∈base h)
    (m : y%2^(h+w+1)=x+2^(h+1)*r) : y%2^(h+1)=x := by
  have z := Finset.mem_range.mp (GuardBloomCost.fitsPool h (Finset.mem_sdiff.mp l).1)
  rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : h+1≤h+w+1)),m,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z]

theorem cutoff {T : ℕ → ℕ} {h x : ℕ} (p : x∈base h) (w r H : ℕ) :
    volume (early T) (h+w) (x+2^(h+1)*r) H ≤
    volume (early T) (h+w) (x+2^(h+1)*r) (T h) := by
  let u := fun N => (Finset.range N).filter fun j => h+w≤j
  let f := fun j => ((fiber (early T) (h+w) (x+2^(h+1)*r) j).card:ℝ)/2^(j-(h+w))
  have a : ∑ j∈u H, f j = ∑ j∈(u H).filter (fun j => j<T h), f j := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j m
    split
    · rfl
    rename_i b
    have z : fiber (early T) (h+w) (x+2^(h+1)*r) j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y t
      obtain ⟨v,e⟩ := Finset.mem_filter.mp t
      obtain ⟨q,n⟩ := Finset.mem_sdiff.mp v
      have := (Finset.mem_filter.mp m).2
      exact n (Finset.mem_filter.mpr ⟨q,h,by omega,by omega,by rw [rem p e]; exact p⟩)
    simp [f,z]
  apply a.le.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j m
    obtain ⟨s,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,(Finset.mem_filter.mp s).2⟩
  · intro j _ _; unfold f;positivity

def drop (T : ℕ → ℕ) (C : ℝ) (w h : ℕ) :=
  ForestSparse.dense h ∪ (long T base h ∪
    (Finset.range (2^w)).biUnion (fun r => ForestAll.poor (early T) C w r h))

variable {T : ℕ → ℕ} {C : ℝ}
theorem paid (q : Summable (mass (long T base))) (c : 0≤C) (w : ℕ) :
    Summable (mass (drop T C w)) := by
  have fit : ∀ j, early T j ⊆ Finset.range (2^(j+1)) := fun j =>
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (GuardBloomCost.fitsPool j))
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (ForestAll.poor (early T) C w r) h :=
    summable_sum fun r a => ForestAll.paid fit c (Finset.mem_range.mp a)
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (ForestSparse.paid.add (q.add z))
  intro h
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)) _))) (by positivity)

theorem node {w h x H k d : ℕ}
    (m : x∈GuardSourceGrid.rows (BandClean.clean (drop T C w) H) k d h) :
    x∈early T h ∧ ∀ r<2^w, C<volume (early T) (h+w) (x+2^(h+1)*r) (T h) := by
  have a := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  simp only [drop,Finset.mem_union,not_or] at a
  have p : x∈base h := Finset.mem_sdiff.mpr ⟨(BandBranch.inside m).2,a.1⟩
  have v : x∈early T h := Finset.mem_sdiff.mpr ⟨p,a.2.1⟩
  refine ⟨v,fun r l => ?_⟩
  by_contra! b
  exact a.2.2 (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,
    Finset.mem_filter.mpr ⟨v,fun N => (cutoff p w r N).trans b⟩⟩)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (q : Summable (mass (long T base)))
    (c : 0≤C) (w : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        ∀ x∈S, x∈early T h ∧ ∀ r<2^w,
          C<volume (early T) (h+w) (x+2^(h+1)*r) (T h) := by
  filter_upwards [IslandPortPredictBand.forced _ (paid q c w) bad] with k a
  obtain ⟨h,m,n,_,p⟩ := a
  refine ⟨h,m,n,fun L l u => ?_⟩
  obtain ⟨B,D,S,I,J,g,s,v⟩ := p L l u
  exact ⟨B,D,S,I,J,g,v,fun _ e => node (Finset.mem_filter.mp (s e)).1⟩
#print axioms forced
end
end IslandPortLocalMass

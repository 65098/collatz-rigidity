-- Lean 4.30.0-rc2. All volume generations inherit one original finite deadline.
import IslandPortLocalMass
namespace IslandPortBoundedGrove
open IslandPortEarliestFee IslandPortLateFee IslandPortThin GuardSourceTower
open ForestReturn IslandPortReturn GuardBloomBands IslandPortOnline IslandPortSubgrid
open BandGrid Classical GateTest Filter IslandPortLocalMass
noncomputable section
variable (T : ℕ → ℕ) (C : ℝ) (w : ℕ)

def prune : ℕ → Pool
  | 0 => fun h => ForestSparse.dense h ∪ long T base h
  | d+1 => fun h => prune d h ∪ (Finset.range (2^w)).biUnion
      (fun r => ForestAll.poor (fun j => DepthPool.pool j \ prune d j) C w r h)

def layer (d h : ℕ) := DepthPool.pool h \ prune T C w d h

variable {T C w} {d h x i z : ℕ}
theorem inside (m : x∈layer T C w d h) : x∈early T h := by
  induction d with
  | zero =>
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
    simp only [prune,Finset.mem_union,not_or] at b
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨a,b.1⟩,b.2⟩
  | succ d ih =>
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
    exact ih (Finset.mem_sdiff.mpr ⟨a,fun t => b (Finset.mem_union.mpr (.inl t))⟩)

theorem paid (q : Summable (mass (long T base))) (c : 0≤C) (w d : ℕ) :
    Summable (mass (prune T C w d)) := by
  induction d with
  | zero =>
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (ForestSparse.paid.add q)
    intro h
    simp only [mass,← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)
  | succ d ih =>
    have fit : ∀ j, layer T C w d j ⊆ Finset.range (2^(j+1)) :=
      fun j => Finset.sdiff_subset.trans (GuardBloomCost.fitsPool j)
    have v : Summable fun h => ∑ r∈Finset.range (2^w), mass (ForestAll.poor (layer T C w d) C w r) h :=
      summable_sum fun r a => ForestAll.paid fit c (Finset.mem_range.mp a)
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (ih.add v)
    intro h
    simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add,prune]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))) (by positivity)

theorem branch (m : x∈layer T C w (d+1) h) (root : z∈base i) (l : i≤h) (a : x%2^(i+1)=z)
    {r : ℕ} (b : r<2^w) :
    C<volume (layer T C w d) (h+w) (x+2^(h+1)*r) (T i) ∧
    ∀ j≥h+w, ∀ y∈fiber (layer T C w d) (h+w) (x+2^(h+1)*r) j,
      j<T i ∧ y%2^(i+1)=z := by
  have v : x∈base h := (Finset.mem_sdiff.mp (inside m)).1
  let F := fiber (layer T C w d) (h+w) (x+2^(h+1)*r)
  have g : ∀ j≥h+w, ∀ y∈F j, j<T i ∧ y%2^(i+1)=z := by
    intro j u y p
    obtain ⟨s,e⟩ := Finset.mem_filter.mp p
    have k : y%2^(i+1)=z := by
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by omega : i+1≤h+1)),rem v e,a]
    obtain ⟨f,n⟩ := Finset.mem_sdiff.mp (inside s)
    refine ⟨?_,k⟩
    by_contra! t
    exact n (Finset.mem_filter.mpr ⟨f,i,by omega,t,by rwa [k]⟩)
  refine ⟨?_,g⟩
  obtain ⟨u,f⟩ := Finset.mem_sdiff.mp m
  rw [prune,Finset.mem_union,not_or] at f
  by_contra! t
  apply f.2
  refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr b,
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨u,f.1⟩,fun H => ?_⟩⟩
  apply le_trans _ t
  let U := fun N => (Finset.range N).filter fun j => h+w≤j
  let G := fun j => ((F j).card:ℝ)/2^(j-(h+w))
  have eq : ∑ j∈U H, G j = ∑ j∈(U H).filter (fun j => j<T i), G j := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j p
    split
    · rfl
    rename_i no
    have e : F j=∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun y hy => no (g j (Finset.mem_filter.mp p).2 y hy).1
    simp [G,e]
  apply eq.le.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j p
    obtain ⟨s,e⟩ := Finset.mem_filter.mp p
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,(Finset.mem_filter.mp s).2⟩
  · intro j _ _;unfold G; positivity

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (q : Summable (mass (long T base)))
    (c : 0≤C) (w d : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧ S⊆layer T C w d h := by
  filter_upwards [IslandPortPredictBand.forced _ (paid q c w d) bad] with k a
  obtain ⟨h,m,n,_,p⟩ := a
  refine ⟨h,m,n,fun L l u => ?_⟩
  obtain ⟨B,D,S,I,J,g,s,v⟩ := p L l u
  refine ⟨B,D,S,I,J,g,v,fun x e => ?_⟩
  have t := (Finset.mem_filter.mp (s e)).1
  exact Finset.mem_sdiff.mpr ⟨g.1 e,(Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ t)).2⟩
#print axioms forced
#print axioms branch
end
end IslandPortBoundedGrove

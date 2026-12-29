-- Lean 4.30.0-rc2. Finite repeated hits. Adapted from ForestWindowGrid and ForestFast.
import GuardFastVisits
namespace GuardFastWindow
open ForestWindow IslandPortThin IslandPortLateFee GuardSourceTower GateTest Filter ForestWindowGrid
open GuardBloomBands IslandPortSubgrid IslandPortOnline GuardRatioGrid Classical ForestFast
noncomputable section
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {E T}
    (e : Summable (mass E)) (q : Summable (mass (long T base)))
    (A w : ℕ) {C : ℝ} (c : 0≤C) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ Light L B F S I J ∧
        ∀ x∈S, x∈rest E T h ∧ ∀ r<2^w,
          C < GuardFastVisits.scoreAt (rest E T) A (h+w) (x+2^(h+1)*r) (T h) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have z : 0≤GuardRatioGrid.cost D (A+2) C w := mul_nonneg (nonneg D (A+2) c) (by positivity)
  filter_upwards [IslandPortPredictBand.forced _ (ForestWindowGrid.paid e q z w) bad] with k t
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
  apply (GuardFastVisits.scoreBound _ (sub E T) D v reg f).trans
  rw [GuardRatioGrid.cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (feeBound h x w i) (nonneg D (A+2) c)

variable (K : ℕ → ℕ → ℕ → ℕ)
theorem sufficient {T : ℕ → ℕ} (a : Monotone T) {R C : ℝ} (b : 0≤R) (c : 0≤C)
    (v : late K T R) (A w : ℕ)
    (q : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      ∀ x∈rest (removed K) T h, ∃ r<2^w,
        GuardFastVisits.scoreAt (rest (removed K) T) A (h+w) (x+2^(h+1)*r) (T h) ≤ C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra z
  have u := forced ⟨x,p,z⟩ (ForestFast.paid K) (control K a b v) A w c
  obtain ⟨k,f,h,l,d,t⟩ := (q.and_eventually u).exists
  obtain ⟨B,D,S,I,J,_,g,s⟩ := t 64 le_rfl (by decide)
  obtain ⟨y,e,_⟩ := ForestPredict.avoid g ∅ (by simp)
  obtain ⟨r,m,n⟩ := f h l d y (s y e).1
  exact (s y e).2 r m |>.not_ge n
#print axioms forced
#print axioms sufficient
end
end GuardFastWindow

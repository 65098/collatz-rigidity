-- Lean 4.30.0-rc2. The survival share must recur beyond the gap-dependent delay.
import GuardRatioHigh
import StripScaledGrid
namespace GuardRatioGrid
open GuardRatioHigh StripStopping GuardSourceGrid GuardBloomBands BandGrid Filter GateTest
open IslandPortSubgrid Classical ForestReturn
noncomputable section

def Rich (A : ℕ) (C : ℝ) (w h x : ℕ) :=
  ∀ r<2^w, ∃ J, C < score A (h+w) (x+2^(h+1)*r) J

theorem feeBound (h x w r : ℕ) : fee (h+w) (x+2^(h+1)*r) ≤ (w+1:ℝ)*fee h x := by
  have a := DeepFork.shadow x r (h+1)
  have b := DeepFork.shadow (x+1) r (h+1)
  rw [Nat.add_right_comm x 1] at b
  have j : StripWidths.gap (h+w) (x+2^(h+1)*r) ≤ StripWidths.gap h x+w := by
    unfold StripWidths.gap AdjacentSmall.gap
    rw [show h+w+1=h+1+w by omega,ChargeLanding.splitOdds (x+2^(h+1)*r),
      ChargeLanding.splitOdds (x+2^(h+1)*r+1),a.1,b.1]
    have := StripLiftRisk.oddLe (CrossScale.run (x+2^(h+1)*r) (h+1)) w
    have m := StripLiftRisk.oddLe (CrossScale.run (x+2^(h+1)*r+1) (h+1)) w
    omega
  have e : (StripWidths.gap (h+w) (x+2^(h+1)*r):ℝ) ≤ StripWidths.gap h x+(w:ℝ) := by exact_mod_cast j
  unfold fee
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (Nat.cast_nonneg (α:=ℝ) (StripWidths.gap h x))]

def cost (D : ActiveWalk.Budget) (A : ℕ) (C : ℝ) (w : ℕ) := charge D A C*(w+1)
theorem nonneg (D : ActiveWalk.Budget) (A : ℕ) {C : ℝ} (c : 0≤C) : 0≤charge D A C := by
  unfold charge
  have := D.pos
  have := GuardWalkRich.pos D
  positivity

theorem node {D : ActiveWalk.Budget} {A w H k d h x : ℕ} {C : ℝ} (c : 0≤C)
    (m : x∈rows (BandClean.clean (StripScaledGrid.cut (cost D A C w) w) H) k d h) :
    Rich A C w h x := by
  have v := (BandBranch.inside m).2
  have e := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  intro r l
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool h v)
  have a : x+2^(h+1)*r<2^(h+w+1) := by
    have j := Nat.mul_le_mul_left (2^(h+1)) l
    rw [Nat.mul_succ,← pow_add,show h+1+w=h+w+1 by omega] at j;omega
  have z : x+2^(h+1)*r∉StripLaw.except (h+w) := by
    intro u
    exact e (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨_,u,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]⟩)))))
  by_contra! b
  apply e
  apply Finset.mem_union.mpr;right
  apply Finset.mem_union.mpr;right
  refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨v,?_⟩⟩
  intro J
  apply (scored D a z (b J)).trans
  rw [cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (feeBound h x w r) (nonneg D A c)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (A w : ℕ) {C : ℝ} (c : 0≤C) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ (∀ x∈S, Rich A C w h x) ∧
        ¬ForestProfile.Menu L B F S I J := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have z : 0≤cost D A C w := mul_nonneg (nonneg D A c) (by positivity)
  filter_upwards [IslandPortPredictBand.forced _ (StripScaledGrid.paid z w) bad] with k t
  obtain ⟨h,p,u,_,v⟩ := t
  refine ⟨h,p,u,fun L l r => ?_⟩
  obtain ⟨B,F,S,I,J,g,y,q⟩ := v L l r
  refine ⟨B,F,S,I,J,g,fun _ e => node c (Finset.mem_filter.mp (y e)).1,?_⟩
  rintro ⟨Z,z,f⟩
  obtain ⟨x,e,n⟩ := ForestPredict.avoid q Z z
  obtain ⟨y,c,d⟩ := f x e
  exact n y c d

#print axioms node
#print axioms forced
end
end GuardRatioGrid

-- Lean 4.30.0-rc2. Parent-scaled returns on the same prediction grid and on all its generations.
import StripScaled
import ForestLow
namespace StripScaledGrid
open StripStopping StripWidths ForestReturn GuardSourceTower GuardSourceGrid GuardBloomBands
open BandGrid GateTest Filter Classical IslandPortOnline IslandPortSubgrid
noncomputable section

def cut (C : ℝ) (w h : ℕ) :=
  StripLaw.except h ∪ (GuardWalkRich.lifted w h ∪
    (Finset.range (2^w)).biUnion (fun r => StripScaled.poor DepthPool.pool C w r h))
def Heavy (C : ℝ) (w h x : ℕ) := ∀ r<2^w, ∃ H,
  C*fee h x < volume DepthPool.pool (h+w) (x+2^(h+1)*r) H

theorem paid {C : ℝ} (c : 0≤C) (w : ℕ) : Summable (mass (cut C w)) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have z : Summable fun h => ∑ r∈Finset.range (2^w),
      mass (StripScaled.poor DepthPool.pool C w r) h :=
    summable_sum fun r a => StripScaled.paid GuardBloomCost.fitsPool c (Finset.mem_range.mp a)
  have v : Summable (mass (GuardWalkRich.lifted w)) := by
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (GuardWalkRich.paid D c w)
    intro i
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.subset_union_left))) (by positivity)
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (StripLaw.paid.add (v.add z))
  intro h
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _)) _

def threshold (D : ActiveWalk.Budget) (A C : ℝ) := C+14*(1+D.B)*A
def Strong (A C : ℝ) (w h x : ℕ) :=
  ∀ r<2^w, ∃ H, ∀ K : ℕ, ((K:ℝ)+1)^2≤A*fee h x →
    C*fee h x < volume (StripVolume.high K) (h+w) (x+2^(h+1)*r) H

theorem node {D : ActiveWalk.Budget} {A C : ℝ} {w H k d h x : ℕ}
    (m : x∈rows (BandClean.clean (cut (threshold D A C) w) H) k d h) :
    Regular h x ∧ Heavy (threshold D A C) w h x ∧ Strong A C w h x := by
  have v := (BandBranch.inside m).2
  have e := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  have g : Heavy (threshold D A C) w h x := by
    intro r l
    by_contra! b
    exact e (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨v,b⟩⟩)))))
  refine ⟨⟨v,fun z => e (Finset.mem_union_left _ z)⟩,g,?_⟩
  intro r l
  obtain ⟨N,b⟩ := g r l
  refine ⟨N,?_⟩
  intro K f
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool h v)
  have a : x+2^(h+1)*r<2^(h+w+1) := by
    have j := Nat.mul_le_mul_left (2^(h+1)) l
    rw [Nat.mul_succ,← pow_add,show h+1+w=h+w+1 by omega] at j;omega
  have z : x+2^(h+1)*r∉StripLaw.except (h+w) := by
    intro u
    exact e (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨_,u,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]⟩)))))
  have j := mul_le_mul_of_nonneg_left f (show 0≤14*(1+D.B) by linarith [D.pos])
  have t : 0≤D.B*((K:ℝ)+1)*K :=
    mul_nonneg (mul_nonneg (by linarith [D.pos]) (by positivity)) (by positivity)
  unfold threshold at b
  linarith only [b,StripVolume.split (h+w) (x+2^(h+1)*r) N K,ForestLow.bound D a z K N,j,t]

theorem forced (D : ActiveWalk.Budget) (bad : ∃ x, 0<x ∧ ¬Converges x)
    {A C : ℝ} (a : 0≤A) (c : 0≤C) (w : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ S ⊆ kept (cut (threshold D A C) w) k h ∧
        (∀ x∈S, Regular h x ∧ Strong A C w h x) ∧ ¬ForestProfile.Menu L B F S I J := by
  have b : 0≤threshold D A C := add_nonneg c (mul_nonneg (by linarith [D.pos]) a)
  filter_upwards [IslandPortPredictBand.forced _ (paid b w) bad] with k t
  obtain ⟨h,p,u,_,v⟩ := t
  refine ⟨h,p,u,fun L l r => ?_⟩
  obtain ⟨B,F,S,I,J,g,y,q⟩ := v L l r
  have s : S ⊆ kept (cut (threshold D A C) w) k h := y.trans (Finset.filter_subset _ _)
  refine ⟨B,F,S,I,J,g,s,fun _ e => ⟨(node (s e)).1,(node (s e)).2.2⟩,?_⟩
  rintro ⟨Z,z,f⟩
  obtain ⟨x,e,n⟩ := ForestPredict.avoid q Z z
  obtain ⟨y,c,d⟩ := f x e
  exact n y c d

#print axioms paid
#print axioms node
#print axioms forced
end
end StripScaledGrid

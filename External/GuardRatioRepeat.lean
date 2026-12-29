-- Lean 4.30.0-rc2. Force repeated high-gap returns, not merely a large time interval.
import GuardRatioVisits
namespace GuardRatioRepeat
open GuardRatioVisits GuardWalkVolume GuardRatioHigh StripStopping ForestReturn DepthPool
open GuardSourceGrid GuardBloomBands GateTest Filter IslandPortSubgrid Classical
noncomputable section

def scoreAt (A i x H : ℕ) :=
  GuardRatioVisits.sum (gap i x).sqrt (A*(gap i x+1)) i x H
def Rich (A : ℕ) (C : ℝ) (w h x : ℕ) :=
  ∀ r<2^w, ∃ J, C<scoreAt A (h+w) (x+2^(h+1)*r) J

theorem scoreBound (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    {A H : ℕ} {C : ℝ} (s : scoreAt A i x H≤C) :
    volume pool i x H≤charge D (A+2) C * fee i x := by
  let g := gap i x
  have a : (g.sqrt:ℝ)*g.sqrt≤g := by exact_mod_cast Nat.sqrt_le g
  have b : (g.sqrt:ℝ)≤g := by exact_mod_cast Nat.sqrt_le_self g
  have c : fee i x=1+(g:ℝ) := rfl
  have v : 14*((g.sqrt:ℝ)+1)*(1+D.B+g.sqrt)≤14*(4+2*D.B)*fee i x := by
    rw [c]
    nlinarith [D.pos,mul_le_mul_of_nonneg_left b (show 0≤D.B by linarith [D.pos]),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) (show 0≤D.B by linarith [D.pos])]
  let T := A*(g+1)
  apply (StripVolume.split i x H g.sqrt).trans
  apply (add_le_add ((ForestLow.bound D p q g.sqrt H).trans v) (cap g.sqrt T i x H)).trans
  have r := (GuardRatioVisits.high D p q g.sqrt T H).trans (mul_le_mul_of_nonneg_left s
    (mul_nonneg (GuardWalkRich.pos D).le (show 0≤fee i x by rw [c];positivity)))
  unfold T at *
  unfold charge
  push_cast
  rw [c] at r ⊢
  linarith only [r,Nat.cast_nonneg (α:=ℝ) g]

theorem node {D : ActiveWalk.Budget} {A w H k d h x : ℕ} {C : ℝ} (c : 0≤C)
    (m : x∈rows (BandClean.clean (StripScaledGrid.cut (GuardRatioGrid.cost D (A+2) C w) w) H) k d h) :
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
  apply (scoreBound D a z (b J)).trans
  rw [GuardRatioGrid.cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (GuardRatioGrid.feeBound h x w r) (GuardRatioGrid.nonneg D (A+2) c)
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (A w : ℕ) {C : ℝ} (c : 0≤C) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ (∀ x∈S, Rich A C w h x) ∧
        ¬ForestProfile.Menu L B F S I J := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have z : 0≤GuardRatioGrid.cost D (A+2) C w := mul_nonneg (GuardRatioGrid.nonneg D (A+2) c) (by positivity)
  filter_upwards [IslandPortPredictBand.forced _ (StripScaledGrid.paid z w) bad] with k t
  obtain ⟨h,p,u,_,v⟩ := t
  refine ⟨h,p,u,fun L l r => ?_⟩
  obtain ⟨B,F,S,I,J,g,y,q⟩ := v L l r
  refine ⟨B,F,S,I,J,g,fun _ e => node c (Finset.mem_filter.mp (y e)).1,?_⟩
  rintro ⟨Z,z,f⟩
  obtain ⟨x,e,n⟩ := ForestPredict.avoid q Z z
  obtain ⟨y,c,d⟩ := f x e
  exact n y c d

theorem sufficient (A w : ℕ) {C : ℝ} (c : 0≤C) (v : ∃ᶠ k in atTop, ∀ h,
    edge k≤h → h<edge (k+1) → ∀ x∈pool h, ∃ r<2^w,
      ∀ J, scoreAt A (h+w) (x+2^(h+1)*r) J≤C) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨k,z,h,l,b,m⟩ := (v.and_eventually (forced ⟨x,p,n⟩ A w c)).exists
  obtain ⟨B,F,S,I,J,g,u,t⟩ := m 64 le_rfl (by decide)
  apply t
  refine ⟨∅,?_,?_⟩
  · simp
  intro y a
  obtain ⟨r,j,f⟩ := z h l b y (g.1 a)
  obtain ⟨H,o⟩ := u y a r j
  exact (o.not_ge (f H)).elim
#print axioms scoreBound
#print axioms forced
#print axioms sufficient
end
end GuardRatioRepeat

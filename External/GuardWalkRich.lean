-- Lean 4.30.0-rc2. Weighted return obstruction on every prescribed cylinder of every generation.
import GuardWalkWeight
namespace GuardWalkRich
open GuardWalkWeight GuardWalkVolume GuardSourceTower GuardSourceGrid GuardBloomBands
open Classical GateTest Filter ForestReturn ActiveWalk
noncomputable section

def lifted (w h : ℕ) := (StripLaw.except (h+w)).image (fun y => y%2^(h+1))
def drop (D : Budget) (C : ℝ) (w h : ℕ) :=
  lifted w h ∪ ForestMassGrid.drop (factor D*C) w h

theorem pos (D : Budget) : 0<factor D := by unfold factor;linarith [D.pos]
theorem paid (D : Budget) {C : ℝ} (c : 0≤C) (w : ℕ) :
    Summable (mass (drop D C w)) := by
  have s : Summable (mass (lifted w)) := by
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
      (((summable_nat_add_iff w).mpr StripLaw.paid).mul_left (2^w))
    intro h
    unfold mass
    rw [show h+w+1=h+1+w by omega,pow_add 2 (h+1) w,
      show (2:ℝ)^w*((StripLaw.except (h+w)).card/(2^(h+1)*2^w))=
         (StripLaw.except (h+w)).card/2^(h+1) by field_simp]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    (s.add (ForestMassGrid.paid (mul_nonneg (pos D).le c) w))
  intro h
  unfold mass drop
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)

def Rich (C : ℝ) (w h x : ℕ) := ∀ r<2^w, ∃ J, C<ledger (h+w) (x+2^(h+1)*r) J

theorem node {D C w H k d h x} (m : x∈rows (BandClean.clean (drop D C w) H) k d h) :
    Rich C w h x := by
  intro r l
  have v := (BandBranch.inside m).2
  have a := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  let y := x+2^(h+1)*r
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool h v)
  have b : y<2^(h+w+1) := by
    have t := Nat.mul_le_mul_left (2^(h+1)) l
    rw [Nat.mul_succ,← pow_add,show h+1+w=h+w+1 by omega] at t
    unfold y;omega
  have t : y∉StripLaw.except (h+w) := by
    intro e
    apply a
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨y,e,by unfold y;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]⟩))
  by_contra! z
  apply a
  apply Finset.mem_union.mpr;right
  apply Finset.mem_union.mpr;right
  refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨v,?_⟩⟩
  intro J
  exact (estimate D b t J).2.trans (mul_le_mul_of_nonneg_left (z J) (pos D).le)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {C : ℝ} (c : 0≤C) (w : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^(h+1)<(h+1)^2*((DepthPool.pool h).filter (Rich C w h)).card := by
  obtain ⟨D⟩ := existsBudget
  filter_upwards [BandClean.twice bad _ (paid D c w)] with k v
  obtain ⟨h,l,p,t⟩ := v
  refine ⟨h,l,p,t.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  exact fun _ e => Finset.mem_filter.mpr ⟨(BandBranch.inside e).2,node e⟩

theorem sufficient {C : ℝ} (c : 0≤C) (w : ℕ)
    (v : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      ∀ x∈DepthPool.pool h, ∃ r<2^w, ∀ J, ledger (h+w) (x+2^(h+1)*r) J≤C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨k,z,h,l,b,m⟩ := (v.and_eventually (forced ⟨x,p,n⟩ c w)).exists
  obtain ⟨y,a⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.two_pow_pos _).trans m))
  obtain ⟨e,q⟩ := Finset.mem_filter.mp a
  obtain ⟨r,t,f⟩ := z h l b y e
  obtain ⟨j,g⟩ := q r t
  exact g.not_ge (f j)
#print axioms paid
#print axioms node
#print axioms forced
#print axioms sufficient
end
end GuardWalkRich

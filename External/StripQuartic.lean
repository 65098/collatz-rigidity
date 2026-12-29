-- Lean 4.30.0-rc2. Refinement of the one-hole conclusion. Uniform in every retained generation.
import StripHoles
namespace StripQuartic
open StripHoles GuardSourceGrid GuardSourceTower GuardSourceBloom GuardBloomBands
open BandClean Filter Classical GateTest CrossScale Clock24
noncomputable section

def length (h : ℕ) := (h+1)^4
def exceptional (p : ℝ) := excess length (fun h => (h+1)^2) (fun h => ((h:ℝ)+1)^p)
def menu (h x : ℕ) := live h (length h) (length h) x

theorem paid {p : ℝ} (l : p<1) : Summable (mass (exceptional p)) := by
  apply StripHoles.paid
  · have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^(2-p)) := by
      simpa using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<(2:ℝ)-p))
    apply s.congr
    intro h
    rw [Real.rpow_sub (by positivity),one_div,inv_div]
    push_cast
    norm_cast
  · apply Eventually.of_forall
    intro h
    refine ⟨by positivity,?_,by positivity⟩
    rw [← pow_mul];exact Nat.le_add_left _ _

theorem meeting {h x r y : ℕ} (l : r<2^length h) (v : r∉menu h x)
    (e : y%2^(h+1+length h)=x+2^(h+1)*r) :
    run y (length h)=run (y+1) (length h) :=
  killed (Nat.le_add_left _ _) l v e

theorem rate {p : ℝ} {h x : ℕ} (m : x<2^(h+1)) (e : x∉exceptional p h) :
    ((menu h x).card:ℝ)/2^length h ≤ 1/((h:ℝ)+1)^p := by
  have f : ((h:ℝ)+1)^p*((menu h x).card:ℝ) ≤ 2^length h := by
    by_contra! a
    apply e
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr m,?_⟩
    rw [← pow_mul]; exact a
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact f

theorem every {p : ℝ} {H w d h x : ℕ} (m : x∈rows (clean (exceptional p) H) w d h) :
    ((labels h (length h) x).card:ℝ) ≤ (menu h x).card ∧
    ((menu h x).card:ℝ)/2^length h ≤ 1/((h:ℝ)+1)^p := by
  have a := (BandBranch.inside m).2
  have b := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  have l := Finset.mem_range.mp (GuardBloomCost.fitsPool h a)
  exact ⟨Nat.cast_le.mpr (Finset.card_le_card (StripHoles.sub (Nat.le_add_left _ _))),rate l b⟩

theorem forced {p : ℝ} (l : p<1) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^(h+1)<(h+1)^2*(BandGrid.kept (exceptional p) k h).card ∧
      ∀ x∈BandGrid.kept (exceptional p) k h, (∀ r<2^k, Ext DepthPool.pool k r h x) ∧
        ((menu h x).card:ℝ)/2^length h ≤ 1/((h:ℝ)+1)^p ∧
        ∀ r<2^length h, r∉menu h x → ¬Ext DepthPool.pool (length h) r h x := by
  filter_upwards [BandClean.twice bad _ (paid l)] with k q
  obtain ⟨h,a,b,c⟩ := q
  refine ⟨h,a,b,c,?_⟩
  intro x e
  refine ⟨?_,(every e).2,?_⟩
  · intro r z
    obtain ⟨j,y,g,_,u,t,_⟩ := BandBranch.branch e r z
    exact ⟨j,g,y,(BandBranch.inside u).2,t⟩
  intro r z t f
  exact t (StripHoles.sub (Nat.le_add_left _ _) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z,f⟩))

#print axioms paid
#print axioms meeting
#print axioms every
#print axioms forced
end
end StripQuartic

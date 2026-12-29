-- Lean 4.30.0-rc2. Prelanding protection on both genuine arms, with an arbitrary outside list.
import StripPoolSeries
namespace StripPoolEdge
open ForestGateFamily ForestGateUniversal StripPreSpan StripPoolCharge StripPoolSeries
open IslandLadderMass IslandPortLowShare StripGateClock StripFuzzySpan GuardDualTable
open FloorVisits CrossScale GateTest Finset Classical Filter
open StripPreSeries (band)
open StripPreEdge (Before Touch)
noncomputable section
variable {n h d x r : ℕ}
def Meets (n : ℕ) (U : Finset ℕ) (x : ℕ) := ∃ z∈list n U,∃ d j,
  Before n x d ∧ Around z (run x d/2^j) (tol n)
def Clean (U : Finset ℕ) (F : Data n) := ∀ j r,r≤1 →
  ¬Touch n (X F j+r) ∧ ¬Meets n U (X F j+r)
theorem allowed (W : ℕ → Finset ℕ) (a : band h n) (b : x∈edge h)
    (w : x∉hits W h) (ex : x∉StripPreSeries.reject h) (v : r≤1) :
    ¬Touch n (x+r) ∧ ¬Meets n (W n) (x+r) := by
  refine ⟨StripPreEdge.allowed a b ex v,?_⟩
  have good : ¬exceptional h (x+r) := by
    intro p
    have m : x+r∈StripPreSeries.errors h := mem_filter.mpr ⟨mem_range.mpr
      (by rw [← pow_succ'];exact StripPreEdge.range b v),p⟩
    apply ex;apply mem_union_right
    rcases Nat.eq_zero_or_pos r with e|e
    · subst r;exact mem_union_left _ m
    exact mem_union_right _ (mem_image.mpr ⟨_,m,by rw [show r=1 by omega];rfl⟩)
  rintro ⟨z,t,d,j,q,f⟩
  obtain ⟨l,g0,y,_⟩ := (StripGateBridge.tune (by have := a.1;omega) a.2).1
  obtain ⟨i,u,p⟩ := reaches l g0 y (StripPreEdge.range b v) good
  have e : d ≤ i := le_of_not_gt fun c => (q i c).not_ge p
  have m := (mem_filter.mp b).2.1
  have h0 := StripPreEdge.range b (le_refl 1)
  have h1 : x∈mark (list n (W n)) n h r := mem_filter.mpr ⟨mem_Ico.mpr ⟨m,by omega⟩,z,t,d,j,
    e.trans (u.trans ((Nat.le_succ _).trans (time a.1 a.2))),
    e.trans (u.trans ((Nat.le_succ _).trans (StripPreSpan.size a.1 a.2).2.2.2)),
    fun k c => (q k c).le,f⟩
  apply w
  have y0 : ∃ m,band h m := ⟨n,a⟩
  rw [hits,dif_pos y0,ForestGateUniversal.unique y0.choose_spec.2 a.2]
  rcases Nat.eq_zero_or_pos r with t|t
  · subst r;exact mem_union_left _ h1
  rw [show r=1 by omega] at h1;exact mem_union_right _ h1


#print axioms allowed
end
end StripPoolEdge

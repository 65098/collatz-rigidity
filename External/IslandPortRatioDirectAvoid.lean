-- Lean 4.30.0-rc2. Choose the terminal list after the scale, once for every column.
import IslandPortRatioDirectCost
namespace IslandPortRatioDirectAvoid
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripPreSeries StripNearTest FloorVisits StripFuzzySpan
open IslandPortRatioDirectCost GuardDualSlope Filter GateTest
noncomputable section
variable {n h r x z t : ℕ} {W : ℕ → Finset ℕ}
theorem avoid (a : 2^128≤n) (b : InBlock h n) (v : r≤1)
    (e : x∈IslandPortLowShare.edge h) (u : z∈W n)
    {d : ℕ} (L : Landing (2^height n) (x+r) t d) (p : d≤6*h)
    (m : x∉IslandPortRatioDirectCost.reject W h) : ¬Around z t (tol n) := by
  intro c
  apply m
  have y : ∃ n,band h n := ⟨n,a,b⟩
  rw [IslandPortRatioDirectCost.reject,dif_pos y,ForestGateUniversal.unique y.choose_spec.2 b]
  have s := StripPreSpan.size a b
  have d0 : d<ticks n := by unfold ticks;omega
  have d1 := (ForestGateFiber.oddCount (x+r) d).trans_lt d0
  have g : x∈hit (W n) n h r := by
    refine mem_biUnion.mpr ⟨(z,d,odds (x+r) d),mem_product.mpr ⟨u,mem_product.mpr
      ⟨mem_range.mpr d0,mem_range.mpr d1⟩⟩,mem_filter.mpr ⟨mem_Ico.mpr
      ⟨(mem_filter.mp e).2.1,?_⟩,⟨?_,fun i I => (L.2.2 i I).le,?_⟩,rfl⟩⟩
    · simpa using StripPreEdge.range e (by decide : 0≤1)
    · exact p.trans ((Nat.le_succ _).trans s.2.2.2)
    change Around z (run (x+r) d / 2^0) (tol n)
    simp only [pow_zero, Nat.div_one, L.1];exact c
  rcases Nat.eq_zero_or_pos r with w|w
  · subst r;exact mem_union_left _ g
  exact mem_union_right _ (by rwa [show r=1 by omega] at g)
def Good (U : Finset ℕ) (D : Data n) := Ok D ∧ GuardDualLift.Long D ∧
  ∀ z∈U,∀ j b,¬Around z (out D j b) (tol n)
theorem schedule (q : Fits W) (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : Data n,Good (W n) D := by
  apply ((ForestLateSelect.forced _ (IslandPortRatioDirectCost.paid q) bad).and_eventually
    (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,h,t⟩,a⟩
  obtain ⟨U,v,_,r,_⟩ := StripRichClosed.trim a g t
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le r)
  have o := StripTriGraph.ok (ForestLateTable.source g (v I))
  refine ⟨D i,o,(h i (v I)).1,?_⟩
  intro z Z j b
  obtain ⟨u,e,L,R,l,p,_⟩ := o.2 j
  have m := StripGateDual.edgeOf (mem_filter.mp e).1
  cases b
  · exact avoid a u (by decide : 0≤1) m Z L l ((h i (v I)).2 j)
  exact avoid a u (le_refl 1) m Z R p ((h i (v I)).2 j)
def Ready (n : ℕ) := 2^128≤n ∧ ∀ U⊆shell n,U.card≤cap n → ∃ D : Data n,Good U D
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) : ∃ᶠ n in atTop,Ready n := by
  have pick (n : ℕ) : ∃ U⊆shell n,U.card≤cap n ∧ ((∃ D : Data n,Good U D) →
      ∀ V⊆shell n,V.card≤cap n → ∃ D : Data n,Good V D) := by
    by_cases p : ∀ V⊆shell n,V.card≤cap n → ∃ D : Data n,Good V D
    · exact ⟨∅,empty_subset _,by simp,fun _ => p⟩
    push Not at p
    obtain ⟨U,u,b,d⟩ := p
    exact ⟨U,u,b,fun ⟨D,g⟩ => (d D g).elim⟩
  choose V u b d using pick
  exact ((schedule (W:=V) (fun n => ⟨u n,b n⟩) bad).and_eventually
    (eventually_ge_atTop (2^128))).mono fun n h => ⟨h.2,d n h.1⟩
#print axioms forced
end
end IslandPortRatioDirectAvoid

-- Lean 4.30.0-rc2. Joint list and future regularity at each scale.
import IslandPortRatioFutureCost
namespace IslandPortRatioFutureAvoid
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripNearTest FloorVisits StripFuzzySpan
open IslandPortRatioDirectCost GuardDualSlope Filter GateTest
open StripPreSeries (band)
noncomputable section
variable {n h r x z t : ℕ} {W : ℕ → Finset ℕ}
def Stable (D : Data n) := ∀ j b,IslandPortRatioFutureCost.Regular n (out D j b)
def Good (U : Finset ℕ) (D : Data n) := IslandPortRatioDirectAvoid.Good U D ∧ Stable D
theorem safe (a : 2^128≤n) (b : InBlock h n) (v : r≤1)
    (e : x∈IslandPortLowShare.edge h) (u : z∈shell n)
    (L : Landing (2^height n) (x+r) z t) (p : t≤6*h)
    (m : x∉IslandPortRatioFutureCost.reject h) : IslandPortRatioFutureCost.Regular n z := by
  by_contra f
  apply m
  have y : ∃ n,band h n := ⟨n,a,b⟩
  rw [IslandPortRatioFutureCost.reject,dif_pos y,ForestGateUniversal.unique y.choose_spec.2 b]
  have s := StripPreSpan.size a b
  have d0 : t<ticks n := by unfold ticks;omega
  have d1 := (ForestGateFiber.oddCount (x+r) t).trans_lt d0
  have w := StripPreEdge.range e v
  have g : x∈IslandPortRatioFutureCost.hits n h r := by
    exact mem_biUnion.mpr ⟨(z,t,odds (x+r) t),mem_product.mpr ⟨IslandPortRatioFutureCost.test u f,
      mem_product.mpr ⟨mem_range.mpr d0,mem_range.mpr d1⟩⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega : x<2^(h+1)),w.le,L,rfl⟩⟩
  rcases Nat.eq_zero_or_pos r with w|w
  · subst r;exact mem_union_left _ g
  exact mem_union_right _ (by rwa [show r=1 by omega] at g)
theorem schedule (q : Fits W) (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : Data n,Good (W n) D := by
  have paid := StripPoolClosed.addPaid (IslandPortRatioDirectCost.paid q) IslandPortRatioFutureCost.paid
  apply ((ForestLateSelect.forced _ paid bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,h,t⟩,a⟩
  obtain ⟨U,v,_,r,_⟩ := StripRichClosed.trim a g t
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le r)
  have o := StripTriGraph.ok (ForestLateTable.source g (v I))
  refine ⟨D i,⟨o,(h i (v I)).1,?_⟩,?_⟩
  · intro z Z j b
    obtain ⟨u,e,L,R,l,p,_⟩ := o.2 j
    have m := StripGateDual.edgeOf (mem_filter.mp e).1
    cases b
    · exact IslandPortRatioDirectAvoid.avoid a u (by decide : 0≤1) m Z L l
        (fun w => (h i (v I)).2 j (mem_union_left _ w))
    exact IslandPortRatioDirectAvoid.avoid a u (le_refl 1) m Z R p
      (fun w => (h i (v I)).2 j (mem_union_left _ w))
  intro j b
  obtain ⟨u,e,L,R,l,p,_⟩ := o.2 j
  have m := StripGateDual.edgeOf (mem_filter.mp e).1
  cases b
  · exact safe a u (by decide : 0≤1) m (StripPoolFour.inside a o j false) L l
      (fun w => (h i (v I)).2 j (mem_union_right _ w))
  exact safe a u (le_refl 1) m (StripPoolFour.inside a o j true) R p
    (fun w => (h i (v I)).2 j (mem_union_right _ w))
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
end IslandPortRatioFutureAvoid

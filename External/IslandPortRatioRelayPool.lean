-- Lean 4.30.0-rc2. Pull back an arbitrary polynomially sparse terminal exceptional set.
import IslandPortRatioRelayMask
namespace IslandPortRatioRelayCost
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripNearTest FloorVisits IslandPortRatioDirectCost
open IslandPortRatioFutureFiber IslandPortRatioFutureTail GuardClockTail
noncomputable section
variable {n h : ℕ}
open IslandPortRatioFutureCost (price)
def mask := IslandPortRatioRelayMask.blocked
def hits (n h r : ℕ) :=
  ((IslandPortRatioRelayMask.blocked n) ×ˢ (range (ticks n) ×ˢ range (ticks n))).biUnion fun w =>
    fiber n h r w.1 w.2.1 w.2.2
def excluded (n h : ℕ) := hits n h 0 ∪ hits n h 1
theorem cost (a : 2^128≤n) (b : InBlock h n) :
    (excluded n h).card*(h+1)^2 ≤ 2^h := by
  have w (r) : (hits n h r).card≤(mask n).card*(ticks n*ticks n)*widthE n h := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (widthE n h) (fun z Z =>
      IslandPortRatioFutureFiber.count a b (mem_inter.mp (mem_product.mp Z).1).1
        (mem_range.mp (mem_product.mp (mem_product.mp Z).2).1) z.2.2)).trans
    simp [smul_eq_mul,mask,IslandPortRatioRelayMask.blocked]
  have m := (card_union_le ..).trans (Nat.add_le_add (w 0) (w 1))
  have v := StripPreSpan.size a b
  have e : 2^height n*2^(h+2-height n)=2^h*4 := by
    rw [show 4=2^2 by decide,←pow_add,←pow_add];congr 1;omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul m
    (Nat.pow_le_pow_left (show h+1≤20*height n+1 by omega) 2)))
  have f := IslandPortRatioRelayMask.cost n
  unfold price at f
  unfold widthE
  unfold mask
  linarith only [Nat.mul_le_mul_right (2^(h+2-height n)) f,e]
open StripPreSeries (band frac)
def reject (h : ℕ) := if p : ∃ n,band h n then excluded p.choose h else ∅
theorem paid : Summable (StripGateClock.scaled (reject)) := by
  have p : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have u : Summable (frac (reject)) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold frac;positivity) _ p
    intro h
    have w : (reject h).card*(h+1)^2≤2^h := by
      unfold reject
      split
      next e => exact cost e.choose_spec.1 e.choose_spec.2
      simp
    unfold frac
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast w
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled;positivity) _ (u.mul_left 4)
  intro h
  unfold frac
  rw [← mul_div_assoc]
  exact StripGateClock.cost _ _

#print axioms paid
end
end IslandPortRatioRelayCost

namespace IslandPortRatioRelayAvoid
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripNearTest FloorVisits StripFuzzySpan
open IslandPortRatioDirectCost GuardDualSlope Filter GateTest
open StripPreSeries (band)
noncomputable section
variable {n h r x z t : ℕ} {W : ℕ → Finset ℕ}
def Stable (D : Data n) := ∀ j b,IslandPortRatioFutureCost.Regular n (out D j b) ∧ out D j b∉IslandPortRatioRelayMask.blocked n
def Good (U : Finset ℕ) (D : Data n) := IslandPortRatioDirectAvoid.Good U D ∧ Stable D
theorem safe (a : 2^128≤n) (b : InBlock h n) (v : r≤1)
    (e : x∈IslandPortLowShare.edge h) (u : z∈shell n)
    (L : Landing (2^height n) (x+r) z t) (p : t≤6*h)
    (m : x∉IslandPortRatioRelayCost.reject h) : z∉IslandPortRatioRelayMask.blocked n := by
  intro f
  apply m
  have y : ∃ n,band h n := ⟨n,a,b⟩
  rw [IslandPortRatioRelayCost.reject,dif_pos y,ForestGateUniversal.unique y.choose_spec.2 b]
  have s := StripPreSpan.size a b
  have d0 : t<ticks n := by unfold ticks;omega
  have d1 := (ForestGateFiber.oddCount (x+r) t).trans_lt d0
  have w := StripPreEdge.range e v
  have g : x∈IslandPortRatioRelayCost.hits n h r := by
    exact mem_biUnion.mpr ⟨(z,t,odds (x+r) t),mem_product.mpr ⟨f,
      mem_product.mpr ⟨mem_range.mpr d0,mem_range.mpr d1⟩⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega : x<2^(h+1)),w.le,L,rfl⟩⟩
  rcases Nat.eq_zero_or_pos r with w|w
  · subst r;exact mem_union_left _ g
  exact mem_union_right _ (by rwa [show r=1 by omega] at g)
theorem schedule (q : Fits W) (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : Data n,Good (W n) D := by
  have paid := StripPoolClosed.addPaid (IslandPortRatioDirectCost.paid q) (StripPoolClosed.addPaid IslandPortRatioFutureCost.paid IslandPortRatioRelayCost.paid)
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
  have h0 := fun w => (h i (v I)).2 j (mem_union_right _ w)
  cases b
  · exact ⟨IslandPortRatioFutureAvoid.safe a u (by decide : 0≤1) m (StripPoolFour.inside a o j false) L l
      (fun w => h0 (mem_union_left _ w)),safe a u (by decide : 0≤1) m (StripPoolFour.inside a o j false) L l
      (fun w => h0 (mem_union_right _ w))⟩
  exact ⟨IslandPortRatioFutureAvoid.safe a u (le_refl 1) m (StripPoolFour.inside a o j true) R p
      (fun w => h0 (mem_union_left _ w)),safe a u (le_refl 1) m (StripPoolFour.inside a o j true) R p
      (fun w => h0 (mem_union_right _ w))⟩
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
end IslandPortRatioRelayAvoid

namespace IslandPortRatioRelayPool
open ForestGateFamily StripPreSpan Finset Classical GuardDualTable StripNearTest StripFuzzySpan
open IslandPortRatioDirectCost IslandPortRatioRelayAvoid GuardDualSlope Filter GateTest
open IslandPortRatioDirectPack GuardLinkOrbitTail GuardLinkOrbitCover ForestTernaryCut
open CrossScale GuardLinkFlowReal
noncomputable section
variable {n k : ℕ}
theorem pack (a : Ready n) : ∃ D : ℕ → Data n, Pool D ∧ ∀ i<sizeN n,Stable (D i) := by
  let R := fun z v => z∈shell n → v∈shell n → ¬Around z v (tol n)
  have choose (U : Finset ℕ) (u : U.card≤cap n) :
      ∃ D : Data n, (Ok D ∧ GuardDualLift.Long D ∧ Stable D) ∧ (vals D).card≤(n+1)*2 ∧
        ∀ y∈U,∀ z∈vals D,R y z := by
    obtain ⟨D,⟨o,l,g⟩,s⟩ := a.2 (U∩shell n) inter_subset_right ((card_le_card inter_subset_left).trans u)
    refine ⟨D,⟨o,l,s⟩,card_image_le.trans (by simp),?_⟩
    intro y Y z Z e _
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp Z
    exact g y (mem_inter.mpr ⟨Y,e⟩) j b
  obtain ⟨D,d,h⟩ := ForestPoolPack.pack vals (fun D : Data n => Ok D ∧ GuardDualLift.Long D ∧ Stable D) R
    (fun _ _ g p q e => g q p ⟨e.2,e.1⟩) (sizeN n) ((n+1)*2) (cap n)
    (by unfold sizeN;rw [mul_comm];exact Nat.mul_div_le ..) choose
  refine ⟨D,⟨fun i I => ⟨(d i I).1,(d i I).2.1⟩,?_⟩,fun i I => (d i I).2.2⟩
  intro i I j J ne l b k c
  exact h i I j J ne _ (mem_image.mpr ⟨(l,b),mem_univ _,rfl⟩)
    _ (mem_image.mpr ⟨(k,c),mem_univ _,rfl⟩)
    (StripPoolFour.inside a.1 (d i I).1 l b) (StripPoolFour.inside a.1 (d j J).1 k c)
def Reads (n k z w : ℕ) := z∈shell n ∧ ∃ x d,Tail n k x z d ∧ label (bits n) x d=w
def Escapes (n k : ℕ) := ∀ V : Finset ℕ,V.card≤cap n →
  ∃ D : Data n, Ok D ∧ GuardDualLift.Long D ∧ Stable D ∧ ∀ j b,
    (∃ h d,h+d=clock D j b ∧ bits n≤d ∧
      Tail n k (run (source D j b) h) (GuardDualSlope.out D j b) d) ∧
    ∀ x d,Tail n k x (GuardDualSlope.out D j b) d → x/2^(d-bits n)∉V
theorem escape (a : Ready n) (s : k≤height n) (p : 2^height n<3^k)
    (r : 3^k+2^bits n*k≤2^bits n*(tol n-1)) : Escapes n k := by
  intro V v
  let H := V.filter fun w => ∃ z,Reads n k z w
  choose! Z t using fun w (m : w∈H) => (mem_filter.mp m).2
  have b : H.image Z ⊆ shell n := by
    intro z u
    obtain ⟨w,m,rfl⟩ := mem_image.mp u
    exact (t w m).1
  obtain ⟨D,⟨o,l,g⟩,stable⟩ := a.2 _ b (card_image_le.trans ((card_filter_le ..).trans v))
  have A : bits n≤height n := by
    have := (StripPoolRates.room a.1).1
    unfold bits StripPreSpan.g;omega
  refine ⟨D,o,l,stable,?_⟩
  intro j c
  constructor
  · obtain ⟨x,d,e,L⟩ := realTail a.1 o j c (show k≤2*height n by omega)
    exact ⟨x,d,e,(ForestTailBlock.read L p A).1,L⟩
  intro x d L
  rw [←(ForestTailBlock.read L p A).2.1]
  intro m
  have w : label (bits n) x d∈H :=
    mem_filter.mpr ⟨m,_,StripPoolFour.inside a.1 o j c,x,d,L,rfl⟩
  obtain ⟨y,u,R,e⟩ := (t _ w).2
  exact IslandPortRatioDirectDigits.separate R L (g _ (mem_image_of_mem Z w) j c) r e
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧ (∀ i<sizeN n, Stable (D i)) ∧ IslandPortRatioDirectDigits.Digits D k := by
  apply (IslandPortRatioRelayAvoid.forced bad).mono
  intro n a
  obtain ⟨D,h,good⟩ := pack a
  obtain ⟨k,b,p,q,r⟩ := IslandPortRatioDirectDigits.digits a.1 h
  obtain ⟨m,_,u,v,c⟩ := ForestTernaryCut.cut a.1
  have e : k=m := by
    rcases lt_trichotomy k m with z|z|z
    · have t := Nat.pow_le_pow_right (by decide : 0<3) z
      rw [pow_succ'] at t;omega
    · exact z
    have t := Nat.pow_le_pow_right (by decide : 0<3) z
    rw [pow_succ'] at t;omega
  subst m
  exact ⟨a,k,b,p,q,escape a b p c,D,h,good,r⟩
#print axioms forced
end
end IslandPortRatioRelayPool

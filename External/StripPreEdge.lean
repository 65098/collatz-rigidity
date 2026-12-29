-- Lean 4.30.0-rc2. The full left-convergent / right-nonconvergent boundary.
-- The event allows arbitrary time up to and including the first entrance, on either arm.
import StripPreSeries
namespace StripPreEdge
open ForestGateFamily ForestGateUniversal StripPreSpan StripPreCharge StripPreSeries
open IslandLadderMass IslandPortLowShare StripGateClock StripFuzzySpan
open FloorVisits CrossScale GateTest Finset Classical Filter
noncomputable section
variable {n h d x r : ℕ}
def Before (n x d : ℕ) := ∀ i<d, 2^height n<run x i
def Touch (n x : ℕ) := ∃ z∈StripFuzzyMass.targets n,∃ d j,
  Before n x d ∧ Around z (run x d/2^j) (tol n)
def struck (h : ℕ) := (edge h).filter fun x => ∃ n,band h n ∧ (Touch n x ∨ Touch n (x+1))
def rest (h : ℕ) := edge h \ struck h
theorem range {x} (a : x∈edge h) (v : r≤1) : x+r<2^(h+1) := by
  have u := mem_filter.mp a
  have p := mem_range.mp u.1
  rw [← pow_succ'] at p
  by_contra! b
  have e : x+1=2^(h+1) := by omega
  apply u.2.2.2
  rw [e]
  exact ⟨h+1,by simpa using PrimitiveRoots.halve (h+1) 1⟩

theorem allowed (a : band h n) (b : x∈edge h) (w : x∉reject h) (v : r≤1) :
    ¬Touch n (x+r) := by
  have good : ¬exceptional h (x+r) := by
    intro p
    have m : x+r∈errors h := mem_filter.mpr ⟨mem_range.mpr
      (by rw [← pow_succ'];exact range b v),p⟩
    apply w;apply mem_union_right
    rcases Nat.eq_zero_or_pos r with e|e
    · subst r;exact mem_union_left _ m
    exact mem_union_right _ (mem_image.mpr ⟨_,m,by rw [show r=1 by omega];rfl⟩)
  rintro ⟨z,t,d,j,q,f⟩
  obtain ⟨l,g,y,_⟩ := (StripGateBridge.tune (by have := a.1;omega) a.2).1
  obtain ⟨i,u,p⟩ := reaches l g y (range b v) good
  have e : d ≤ i := le_of_not_gt fun c => (q i c).not_ge p
  have m := (mem_filter.mp b).2.1
  have h0 := range b (le_refl 1)
  have h1 : x∈marked n h r := mem_filter.mpr ⟨mem_Ico.mpr ⟨m,by omega⟩,z,t,d,j,
    e.trans (u.trans ((Nat.le_succ _).trans (StripPreSpan.size a.1 a.2).2.2.2)),
    fun k c => (q k c).le,f⟩
  apply w;apply mem_union_left
  have y0 : ∃ m,band h m := ⟨n,a⟩
  rw [hits,dif_pos y0,ForestGateUniversal.unique y0.choose_spec.2 a.2]
  rcases Nat.eq_zero_or_pos r with t|t
  · subst r;exact mem_union_left _ h1
  rw [show r=1 by omega] at h1;exact mem_union_right _ h1

theorem sub (h) : struck h⊆reject h := by
  intro x m
  obtain ⟨b,n,a,t⟩ := mem_filter.mp m
  by_contra z
  exact t.elim (allowed a b z (by decide : 0≤1)) (allowed a b z le_rfl)

theorem paid : Summable (frac struck) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold frac;positivity) _ full
  exact fun h => div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub h))) (by positivity)
def weight (h : ℕ) := ∑ x∈struck h, (1:ℝ)/(x:ℝ)
theorem reciprocal : Summable weight := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold weight;positivity) _ paid
  intro h
  apply le_trans (b:=∑ _x∈struck h,(1:ℝ)/2^h)
  · apply sum_le_sum
    intro i u
    have t := (mem_filter.mp (mem_filter.mp u).1).2.1
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast t
  simp only [frac,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_refl]

theorem criterion : (∀ x,0<x → Converges x) ↔ Summable (frac rest) := by
  rw [TurnSeries.criterion]
  have e : LeakSeries.term = (fun h => frac rest h+frac struck h) := by
    funext h
    have b := card_sdiff_add_card_eq_card (show struck h⊆edge h from filter_subset ..)
    simp only [LeakSeries.term,frac,rest,← add_div,← Nat.cast_add,b,IslandPortLowShare.eq]
  rw [e];exact ⟨fun u => by simpa using u.sub paid,fun u => u.add paid⟩
#print axioms allowed
#print axioms paid
#print axioms reciprocal
#print axioms criterion
end
end StripPreEdge

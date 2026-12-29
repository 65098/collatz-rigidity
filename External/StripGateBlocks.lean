-- Lean 4.30.0-rc2. Square windows of true boundary share, removing a
-- prespecified or postselected phase cover of summable incidence cost.
import StripGateShare
namespace StripGateBlocks
open StripGatePixel StripGateClock StripGateShare GateTest ForestLiveRate
open Filter Finset Classical
noncomputable section
abbrev Plan := ℕ → ℕ → Finset ℕ
def window (q : ℕ) := Ico (q^2) ((q+1)^2)
def precision (q : ℕ) := gate q-gap ((q+1)^2)-1
def rent (P : Plan) (q : ℕ) :=
    (∑ j∈window q, bill (P q j) (precision q))/((q:ℝ)+1)
def left (P : Plan) (q j : ℕ) :=
    Good j \ part j (gate q) (precision q) (P q j)
def rest (P : Plan) (q : ℕ) :=
    (∑ j∈window q, ((left P q j).card:ℝ)/(livePool j).card)/((q:ℝ)+1)
def full (q : ℕ) :=
    (∑ j∈window q, ((Good j).card:ℝ)/(livePool j).card)/((q:ℝ)+1)

theorem schedule : ∀ᶠ q in atTop, ∀ j∈window q, valid j (gate q) (precision q) := by
  obtain ⟨n,p⟩ := eventually_atTop.mp large
  filter_upwards [eventually_ge_atTop n] with q a
  intro j m
  obtain ⟨l,u⟩ := mem_Ico.mp m
  have c := p j (by nlinarith)
  have r := (p ((q+1)^2) (by nlinarith)).2
  obtain ⟨g,h⟩ := gate_range m c.1
  have t : gap j ≤ gap ((q+1)^2) := by
    have e : (6*j).log2 ≤ (6*(q+1)^2).log2 := by
      apply (Nat.le_log2 (by nlinarith : 6*(q+1)^2≠0)).mpr
      exact (Nat.log2_self_le (by omega : 6*j≠0)).trans (Nat.mul_le_mul_left _ u.le)
    unfold gap;omega
  have y : (q+1)^2 ≤ 2*q^2 := by
    have : 3≤q := by by_contra! t;nlinarith [c.1]
    nlinarith
  refine ⟨c.1,c.2,g,h,?_⟩
  unfold precision gate span;omega

theorem prefixSum (N : ℕ) : ∑ q∈range N, full q =
    ∑ j∈range (N^2), scaled Good j := by
  induction N with
  | zero => simp
  | succ q ih =>
    have p : q^2≤(q+1)^2 := Nat.pow_le_pow_left (Nat.le_succ q) _
    rw [sum_range_succ,ih,← sum_range_add_sum_Ico (scaled Good) p]
    unfold full window
    rw [sum_div]
    congr 1
    apply sum_congr rfl
    intro j m
    obtain ⟨l,r⟩ := mem_Ico.mp m
    rw [pow_two] at l r
    have e : j.sqrt=q := le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr r))
      (Nat.le_sqrt.mpr l)
    rw [scaled,e,add_comm (q:ℝ)]

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable full := by
  rw [StripGateClock.criterion]
  constructor
  · intro s
    apply summable_of_sum_range_le (c:=∑' j, scaled Good j) (fun q => by unfold full;positivity)
    intro H
    rw [prefixSum]
    exact s.sum_le_tsum _ (fun _ _ => by unfold scaled;positivity)
  intro s
  apply summable_of_sum_range_le (c:=∑' q, full q) (fun _ => by unfold scaled;positivity)
  intro H
  apply le_trans _ (s.sum_le_tsum (range (H+1)) (fun _ _ => by unfold full;positivity))
  rw [prefixSum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (show H≤(H+1)^2 by nlinarith))
    (fun _ _ _ => by unfold scaled;positivity)

theorem sandwich : ∃ C : ℝ, 0≤C ∧ ∀ᶠ q in atTop, ∀ P : Plan,
    rest P q ≤ full q ∧ full q ≤ rest P q + C*rent P q := by
  obtain ⟨C,c,g⟩ := StripGateShare.bound
  refine ⟨C,c,?_⟩
  filter_upwards [schedule] with q a
  intro P
  unfold full rest rent
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum (fun j _ => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j m
  apply le_trans _ (add_le_add le_rfl (g (a j m) (P q j)))
  unfold portion left
  rw [← add_div,← Nat.cast_add,card_sdiff_add_card_eq_card
    (show part j (gate q) (precision q) (P q j) ⊆ Good j from filter_subset _ _)]

theorem residual (P : Plan) (p : Summable (rent P)) :
    (∀ x, 0<x → Converges x) ↔ Summable (rest P) := by
  rw [criterion]
  obtain ⟨C,c,a⟩ := sandwich
  constructor
  · intro s
    apply Summable.of_norm_bounded_eventually s
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [a] with q v
    rw [Real.norm_of_nonneg (by unfold rest;positivity)]
    exact (v P).1
  intro s
  apply Summable.of_norm_bounded_eventually (s.add (p.mul_left C))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [a] with q v
  rw [Real.norm_of_nonneg (by unfold full;positivity)]
  exact (v P).2

def used (P : Plan) (q : ℕ) := (window q).biUnion (P q)
def whereAt (P : Plan) (q p : ℕ) := (window q).filter fun j => p∈P q j

theorem incidence (P : Plan) (q : ℕ) :
    rent P q = (∑ p∈used P q, ((whereAt P q p).card:ℝ)) /
      ((2:ℝ)^(precision q)*(q+1)) := by
  have eq (j : ℕ) (m : j∈window q) :
      ((P q j).card:ℝ) = ∑ p∈used P q, if p∈P q j then (1:ℝ) else 0 := by
    rw [← sum_filter,show (used P q).filter (fun p => p∈P q j)=P q j by
      ext p
      exact ⟨fun a => (mem_filter.mp a).2, fun v => mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨j,m,v⟩,v⟩⟩,sum_const,nsmul_eq_mul,mul_one]
  unfold rent bill
  rw [← sum_div,div_div,sum_congr rfl eq,sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl

theorem cover (P : Plan) (p : Summable (rent P))
    (h : ∀ᶠ q in atTop, ∀ j∈window q, ∀ x∈Good j,
      admits (gate q) (precision q) j x (P q j)) :
    ∀ x, 0<x → Converges x := by
  apply (residual P p).mpr
  apply summable_zero.congr_atTop
  filter_upwards [h] with q g
  have u : ∀ j∈window q, left P q j=∅ := by
    intro j m
    apply sdiff_eq_empty_iff_subset.mpr
    exact fun x v => mem_filter.mpr ⟨v,g j m x v⟩
  unfold rest
  rw [sum_eq_zero (fun j m => by rw [u j m];simp),zero_div]
#print axioms schedule
#print axioms criterion
#print axioms sandwich
#print axioms residual
#print axioms incidence
#print axioms cover
end
end StripGateBlocks

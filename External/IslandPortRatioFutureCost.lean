-- Lean 4.30.0-rc2. Pull back an arbitrary polynomially sparse terminal exceptional set.
import IslandPortRatioFutureFiber
namespace IslandPortRatioFutureCost
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripNearTest FloorVisits IslandPortRatioDirectCost
open IslandPortRatioFutureFiber IslandPortRatioFutureTail GuardClockTail
noncomputable section
variable {n h : ℕ}
def price (n : ℕ) := 8*ticks n*ticks n*ticks n*(20*height n+1)^2
def level (n : ℕ) := 4*(height n+1)*price n
def mask (n : ℕ) := shell n ∩ (range (height n+1)).biUnion
  fun t => bad (height n+1) t (level n)
def Regular (n z : ℕ) := ∀ t≤height n, |dev z t|≤radius t (level n)
theorem test {z : ℕ} (u : z∈shell n) (e : ¬Regular n z) : z∈mask n := by
  unfold Regular at e
  push Not at e
  obtain ⟨t,b,c⟩ := e
  refine mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le b),
    mem_filter.mpr ⟨mem_range.mpr ?_,c⟩⟩⟩
  exact (mem_Ioc.mp u).2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
theorem small (n : ℕ) : (mask n).card*price n≤2^height n := by
  let B := height n
  let F := fun t => bad (B+1) t (level n)
  have p : 0<level n := by unfold level price ticks;positivity
  have b : (mask n).card≤∑ t∈range (B+1),(F t).card :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  have d := (Nat.mul_le_mul_right (level n) b)
  rw [sum_mul] at d
  have m := d.trans (sum_le_sum (fun t T => IslandPortRatioFutureTail.cost (B+1) t
    (level n) (mem_range.mp T).le p))
  rw [sum_const,smul_eq_mul,card_range,pow_succ] at m
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*(B+1) by positivity)
  change 4*(B+1)*((mask n).card*price n)≤4*(B+1)*2^B
  change (mask n).card*(4*(B+1)*price n)≤_ at m
  linarith only [m]
def hits (n h r : ℕ) :=
  (mask n ×ˢ (range (ticks n) ×ˢ range (ticks n))).biUnion fun w =>
    fiber n h r w.1 w.2.1 w.2.2
def excluded (n h : ℕ) := hits n h 0 ∪ hits n h 1
theorem cost (a : 2^128≤n) (b : InBlock h n) :
    (excluded n h).card*(h+1)^2 ≤ 2^h := by
  have w (r) : (hits n h r).card≤(mask n).card*(ticks n*ticks n)*widthE n h := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (widthE n h) (fun z Z =>
      IslandPortRatioFutureFiber.count a b (mem_inter.mp (mem_product.mp Z).1).1
        (mem_range.mp (mem_product.mp (mem_product.mp Z).2).1) z.2.2)).trans
    simp [smul_eq_mul,mask]
  have m := (card_union_le ..).trans (Nat.add_le_add (w 0) (w 1))
  have v := StripPreSpan.size a b
  have e : 2^height n*2^(h+2-height n)=2^h*4 := by
    rw [show 4=2^2 by decide,←pow_add,←pow_add];congr 1;omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul m
    (Nat.pow_le_pow_left (show h+1≤20*height n+1 by omega) 2)))
  have f := small n
  unfold price at f
  unfold widthE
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
#print axioms small
#print axioms paid
end
end IslandPortRatioFutureCost

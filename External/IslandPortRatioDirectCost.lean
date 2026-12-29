-- Lean 4.30.0-rc2. Direct terminal-only list; polynomial overhead.
import StripPoolClosed
import ForestLotDigits
namespace IslandPortRatioDirectCost
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripPreSeries StripPoolCharge StripNearTest FloorVisits
noncomputable section
variable {n h r : ℕ}
def ticks (n : ℕ) := 120*height n+1
def bill (n : ℕ) := ticks n*ticks n*(20*height n+1)^2*16
def cap (n : ℕ) := StripPreSpan.K n/bill n
def hit (U : Finset ℕ) (n h r : ℕ) :=
  (U ×ˢ (range (ticks n) ×ˢ range (ticks n))).biUnion fun w =>
    StripPreCharge.bucket n h r w.1 w.2.1 0 w.2.2
def bothHits (U : Finset ℕ) (n h : ℕ) := hit U n h 0 ∪ hit U n h 1
theorem cost {U : Finset ℕ} (a : 2^128≤n) (b : InBlock h n)
    (u : U⊆shell n) (c : U.card≤cap n) :
    (bothHits U n h).card*(h+1)^2 ≤ 2^h := by
  have w (r) (v : r≤1) : (hit U n h r).card≤U.card*(ticks n*ticks n)*width n h := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (width n h) (fun z Z =>
      StripPoolCharge.count a b v (u (mem_product.mp Z).1) z.2.1 0 z.2.2)).trans
    simp [smul_eq_mul]
  have m := (card_union_le ..).trans (Nat.add_le_add (w 0 (by decide)) (w 1 le_rfl))
  have v := StripPreSpan.size a b
  have f := (Nat.le_div_iff_mul_le (by unfold bill ticks;positivity : 0<bill n)).mp c
  have e : StripPreSpan.K n*width n h=2^h*8 := by
    unfold StripPreSpan.K width
    rw [show 8=2^3 by decide,←pow_add,←pow_add];congr 1;omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
  apply le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul m
    (Nat.pow_le_pow_left (show h+1≤20*height n+1 by omega) 2)))
  unfold bill at f
  linarith only [Nat.mul_le_mul_right (width n h) f,e]
def reject (W : ℕ → Finset ℕ) (h : ℕ) :=
  if p : ∃ n,band h n then bothHits (W p.choose) p.choose h else ∅
def Fits (W : ℕ → Finset ℕ) := ∀ n,W n⊆shell n ∧ (W n).card≤cap n
theorem paid {W : ℕ → Finset ℕ} (q : Fits W) : Summable (StripGateClock.scaled (reject W)) := by
  have p : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have u : Summable (frac (reject W)) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold frac;positivity) _ p
    intro h
    have w : (reject W h).card*(h+1)^2≤2^h := by
      unfold reject
      split
      next e => exact cost e.choose_spec.1 e.choose_spec.2 (q _).1 (q _).2
      simp
    unfold frac
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast w
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled;positivity) _ (u.mul_left 4)
  intro h
  unfold frac
  rw [← mul_div_assoc]
  exact StripGateClock.cost _ _
#print axioms cost
#print axioms paid
end
end IslandPortRatioDirectCost

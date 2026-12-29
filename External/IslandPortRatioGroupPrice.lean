-- Lean 4.30.0-rc2. Exponentially small total loss.
import IslandPortRatioGroupTrim
namespace IslandPortRatioGroupPrice
open ForestGateFamily GuardDualTable IslandPortRatioFutureScale IslandPortRatioDirectPack
open IslandPortRatioFutureArm IslandPortRatioFutureCode IslandPortRatioFutureRoom
open IslandPortRatioFuturePrice Finset Classical
variable {n : ℕ}
def big (n : ℕ) := 2^(2015*height n/10000)
def small (n : ℕ) := 2^(84*height n/1000)
def factor (n : ℕ) := 2^(3*height n/10000)
theorem priceBound (a : 2^128≤n) :
    (Fintype.card (Key n)*big n+Fintype.card (Key n × Rest n)*small n)*factor n<sizeN n := by
  have g := (StripPoolRates.room a).1
  have w : 100000*((n+2)^6+1+tax n+5*E n+12)≤100001*(n+1)^6 := by
    have s : 10000000≤n := by omega
    clear a g
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    unfold tax E
    ring_nf;omega
  have j : (n+1)^6≤(n+2)^6 := Nat.pow_le_pow_left (by omega) 6
  rw [Fintype.card_prod (α:=Key n) (β:=Rest n),mul_assoc (Fintype.card (Key n))]
  have b : Fintype.card (Rest n)*small n≤big n := (IslandPortRatioFuturePrice.room a).2
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ b)))
  rw [←two_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ (IslandPortRatioFutureRoom.price n))))
  apply lt_of_lt_of_le _ (many a)
  unfold big factor
  rw [←pow_add,←pow_succ',←pow_add]
  change 2^(width n+tax n+_+1+_)<_
  apply Nat.pow_lt_pow_right (by decide)
  unfold width cut low StripPreSpan.g height at *
  omega
#print axioms priceBound
end IslandPortRatioGroupPrice

-- Lean 4.30.0-rc2
import IslandPortRatioRelayUnified
namespace IslandPortRatioRelayScale
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioRelayDensity
open IslandPortRatioRelayDrop IslandPortRatioRelayHeavy IslandPortRatioRelayResult
open IslandPortRatioRelayUnified IslandPortRatioRelayFiber
variable {n b : ℕ}
theorem quotaBound (a : 2^128≤n) (u : height n/5000≤b) :
    2^(b-height n/5000)<quota n b := by
  obtain ⟨r,t,c⟩ := bounds a
  have w : 8≤E n := by unfold E;omega
  have m : steps (height n)≤2^E n := by
    unfold steps IslandPortRatioDirectCost.ticks at *;omega
  have h : loss n*((n+1)*2)≤2^(9*E n+13) := by
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left m 3) (bank a).2) c
    rw [←pow_mul,←pow_add,←pow_add] at z
    have q := Nat.mul_le_mul_right 4 z
    rw [show (4:ℕ)=2^2 by decide,←pow_add,show E n*3+(5*E n+11)+E n+2=9*E n+13 by omega] at q
    unfold loss
    convert q using 1;ring
  have k := ForestReversePrice.price a
  have l : tax n≤2^(height n/10000+2) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (2908*height n/10000))
    rw [←pow_add]
    exact k.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have g : (n+1)*2*pay n≤2^(9*E n+13+(height n/10000+2)) := by
    rw [pow_add];unfold pay
    convert Nat.mul_le_mul h l using 1;ring
  have pos : 0<pay n := by
    have : 0<tax n := Fintype.card_pos
    unfold pay loss steps IslandPortRatioDirectCost.bill IslandPortRatioDirectCost.ticks
    apply Nat.mul_pos _ this
    repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact Nat.succ_pos _
  unfold quota
  rw [Nat.div_div_eq_div_mul,←Nat.succ_le_iff,Nat.le_div_iff_mul_le (Nat.mul_pos pos (by positivity : 0<(n+1)*2)),mul_comm (pay n)]
  have y : 2^(b-height n/5000)+1≤2^(b-height n/5000+1) := by
    rw [pow_succ];have := Nat.two_pow_pos (b-height n/5000);omega
  apply (Nat.mul_le_mul y g).trans
  rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
def cut (n : ℕ) := 5805*height n/10000
theorem room (a : 2^128≤n) :
    5*stop n≤cut n ∧ cut n≤IslandPortRatioRelayTop.top n ∧
    2*height n≤deadline n (cut n) ∧ 2^(5803*height n/10000)<quota n (cut n) := by
  have w := ForestReversePrice.cap a
  have r := (bounds a).1
  have h : 8≤E n := by unfold E;omega
  unfold deadline cut IslandPortRatioRelayTop.top
  refine ⟨by omega,by omega,by omega,?_⟩
  apply lt_of_le_of_lt _ (quotaBound a (by omega))
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms room
end IslandPortRatioRelayScale

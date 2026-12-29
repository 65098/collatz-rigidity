-- Lean 4.30.0-rc2. Polynomial bills and explicit room.
import IslandPortRatioFutureMenu
namespace IslandPortRatioFutureScale
open IslandPortRatioFutureCost IslandPortRatioDirectCost IslandPortRatioDirectPack
open ForestGateFamily StripPreSpan
def E (n : ℕ) := 6*(n+1)+8
theorem bounds {n : ℕ} (a : 2^128≤n) :
    1000000000000*E n≤height n ∧ ticks n≤2^E n ∧ n+1≤2^E n := by
  constructor
  · unfold E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have u : 100000≤n := by omega
    clear a
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    ring_nf;omega
  have c : n+1≤2^(n+1) := Nat.lt_two_pow_self.le
  have d := Nat.pow_le_pow_left c 6
  rw [←pow_mul,mul_comm (n+1)] at d
  have g := Nat.two_pow_pos (6*(n+1))
  unfold E
  rw [pow_add]
  constructor
  · unfold ticks height;omega
  exact c.trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
theorem bank {n : ℕ} (a : 2^128≤n) :
    level n≤2^(6*E n+5) ∧ (n+1)*2*bill n*64≤2^(5*E n+11) := by
  obtain ⟨_,t,u⟩ := bounds a
  have r : 20*height n+1≤2^E n := by unfold ticks at t;omega
  have s : height n+1≤2^E n := by unfold ticks at t;omega
  constructor
  · unfold level price
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 s)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 t) t) t)
        (Nat.pow_le_pow_left r 2))).trans
    rw [show 4=2^2 by decide,show 8=2^3 by decide,←pow_mul]
    simp only [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold bill
  apply (Nat.mul_le_mul_right 64 (Nat.mul_le_mul (Nat.mul_le_mul_right 2 u)
    (Nat.mul_le_mul_right 16 (Nat.mul_le_mul (Nat.mul_le_mul t t) (Nat.pow_le_pow_left r 2))))).trans
  rw [show 64=2^6 by decide,show 16=2^4 by decide,←pow_mul,←pow_succ]
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem many {n : ℕ} (a : 2^128≤n) : 2^(height n-g n-5*E n-11)≤sizeN n := by
  have h := gap n
  have b := (bank a).2
  by_contra! q
  apply h.not_ge
  rw [mul_assoc,mul_assoc,←mul_assoc ((n+1)*2)]
  apply (Nat.mul_le_mul q b).trans
  unfold ForestTernaryCut.bits
  rw [←pow_add]
  have := (bounds a).1
  have : 8≤E n := by unfold E;omega
  unfold g
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms many
end IslandPortRatioFutureScale

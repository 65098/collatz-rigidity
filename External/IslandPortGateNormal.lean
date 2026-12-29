-- Lean 4.30.0-rc2. Typical post-landing displacement, uniform until the last clock.
import ForestGatePacking
namespace IslandPortGateNormal
open ForestGateFamily CrossScale Clock24 OddCharge Finset Classical GuardClockTail
noncomputable section
def horizon (n : ℕ) := 6*(extra n/6+1)
def normal (n x : ℕ) := ¬breach (horizon n) x (horizon n)
def lower (n : ℕ) := height n-216*extra n/1000
def upper (n : ℕ) := height n-extra n/5
theorem shape {n : ℕ} (a : 20≤n) : 100000≤extra n ∧
    10*extra n≤height n ∧ height n≤10*extra n+9 ∧
    extra n≤horizon n ∧ horizon n≤extra n+6 := by
  have := Nat.pow_le_pow_left (show 21≤n+1 by omega) 6
  unfold horizon extra height;omega

theorem tall {n x t : ℕ} (a : 20≤n) (p : normal n x)
    (h : 2^height n<2*x) (l : t≤extra n) : 2^lower n < run x t := by
  obtain ⟨c,f,_,u,v⟩ := shape a
  have m : t≤2*odds x t+horizon n/128 := le_of_not_gt fun g => p ⟨t,by omega,.inr g⟩
  have b : 2^(t+lower n+1) ≤ 3^odds x t*2^height n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (12:ℕ)≠0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds x t),pow_mul 3]
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^19≤3^12) _))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold lower;omega)
  have z := b.trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))
  rw [pow_succ,pow_add,mul_left_comm (3^_),mul_comm 2] at z
  exact Nat.lt_of_mul_lt_mul_left ((Nat.lt_of_mul_lt_mul_right z).trans_le (ordered x t))

theorem short {n x : ℕ} (a : 20≤n) (p : normal n x) (h : x≤2^height n) :
    run x (extra n) < 2^upper n := by
  let t := extra n
  obtain ⟨c,f,_,u,v⟩ := shape a
  have m : 2*odds x t≤t+horizon n/128 := le_of_not_gt fun g => p ⟨t,u,.inl g⟩
  have b : 3^odds x t*2^(height n+1) ≤ 2^(t+upper n) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (41:ℕ)≠0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds x t),pow_mul 3]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^41≤2^65) _)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold upper;unfold t at *;omega)
  have z : x+2^t≤2^(height n+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show t≤height n by unfold t;omega)
    rw [pow_succ];omega
  rw [pow_add 2 t] at b
  exact Nat.lt_of_mul_lt_mul_left ((StripLiftRisk.small x t).trans_le ((Nat.mul_le_mul_left _ z).trans b))
#print axioms tall
#print axioms short
end
end IslandPortGateNormal

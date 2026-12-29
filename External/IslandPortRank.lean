-- Lean 4.30.0-rc2. A global rank-one constraint for repeated endpoints.
import IslandPortStamp
namespace IslandPortRank
open Real IslandPortStamp
def Change (k : ℕ) (a b : ℤ) :=
  ∃ y z u v, Stamp k y z u v ∧ Stamp k y z (u+a) (v+b)

theorem bound {k : ℕ} {a b : ℤ} (p : Change k a b) :
    |(b:ℝ)|≤2*2^k ∧ |(a:ℝ)*log 2+b*log 3|≤2/2^(3*k) := by
  obtain ⟨y,z,u,v,⟨l,f⟩,m,g⟩ := p
  constructor
  · have : |b|≤2*(2:ℤ)^k := by rw [abs_le] at *;omega
    exact_mod_cast this
  rw [abs_le] at f g ⊢
  push_cast at g
  rw [show (2:ℝ)/2^(3*k)=2*(1/2^(3*k)) by ring]
  constructor <;> linarith

theorem rank {k : ℕ} (w : 3≤k) {a b c d : ℤ}
    (p : Change k a b) (q : Change k c d) : a*d=c*b := by
  obtain ⟨u,l⟩ := bound p
  obtain ⟨v,m⟩ := bound q
  have t := mul_le_mul l v (abs_nonneg _) (by positivity)
  have r := mul_le_mul m u (abs_nonneg _) (by positivity)
  rw [← abs_mul] at t r
  have e := (abs_sub _ _).trans (add_le_add t r)
  rw [show ((a:ℝ)*log 2+b*log 3)*d-(c*log 2+d*log 3)*b =
      (a*d-c*b:ℝ)*log 2 by ring,abs_mul,abs_of_pos (by linarith [Real.log_two_gt_d9] : 0<log 2)] at e
  have s : (2:ℝ)/2^(3*k)*(2*2^k)≤1/8 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have j : (2:ℝ)^(k+5)≤2^(3*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at j
    linarith
  by_contra! n
  have z : 1≤|(a:ℝ)*d-c*b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr n)
  have g := mul_le_mul_of_nonneg_right z (show 0≤log 2 by linarith [Real.log_two_gt_d9])
  linarith [Real.log_two_gt_d9]
#print axioms rank
end IslandPortRank

-- Lean 4.30.0-rc2. No external irrationality measure.
import IslandPortReuse
namespace IslandPortGap
open IslandPortCycle Real

theorem one {i j : ℕ} (p : 0< i) (q : 0< j)
    (l : |log i-log j|<1/(i+1:ℝ)) : i=j := by
  have g : (0:ℝ)< i := by exact_mod_cast p
  have t : (0:ℝ)< j := by exact_mod_cast q
  rcases lt_trichotomy i j with a|a|a
  · have w : (i:ℝ)+1≤ j := by exact_mod_cast a
    have u := log_le_sub_one_of_pos (div_pos g t)
    rw [log_div g.ne' t.ne'] at u
    have v : (i:ℝ)/(j:ℝ)≤ i/(i+1:ℝ) := by gcongr
    have : (i:ℝ)/(i+1:ℝ)+1/(i+1:ℝ)=1 := by field_simp
    linarith [(abs_lt.mp l).1]
  · exact a
  have w : (j:ℝ)+1≤ i := by exact_mod_cast a
  have u := log_le_sub_one_of_pos (div_pos t g)
  rw [log_div t.ne' g.ne'] at u
  have v : (j:ℝ)/(i:ℝ)≤1-1/(i+1:ℝ) := by
    rw [div_le_iff₀ g,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
    have : (i:ℝ)/(i+1:ℝ)≤1 := by rw [div_le_iff₀ (by positivity)];linarith
    linarith
  linarith [(abs_lt.mp l).2]

theorem posCase {a b : ℤ} (p : 0≤a)
    (t : |(a:ℝ)*log 2+b*log 3|<1/((2:ℝ)^a.toNat+1)) : a=0 ∧ b=0 := by
  have z := Real.log_two_gt_d9
  have g : log 2≤log 3 := log_le_log (by norm_num) (by norm_num)
  have u : b≤0 := by
    by_contra! h
    have w : (1:ℝ)≤b := by exact_mod_cast h
    have j : (0:ℝ)≤a := by exact_mod_cast p
    have v : 1/((2:ℝ)^a.toNat+1)≤1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [one_le_pow₀ (n:=a.toNat) (by norm_num : (1:ℝ)≤2)]
    nlinarith [(abs_lt.mp t).2]
  have e : (2:ℕ)^a.toNat=3^(-b).toNat := by
    apply one (by positivity) (by positivity)
    push_cast
    have w : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg p
    have q : ((-b).toNat:ℝ)= -(b:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0≤ -b)
    rw [log_pow,log_pow,w,q,neg_mul,sub_neg_eq_add];exact t
  have o (n : ℕ) : 3^n%2=1 := by rw [Nat.pow_mod];simp
  have r : a=0 := by
    by_contra! w
    have c := o (-b).toNat
    rw [← e,show a.toNat=a.toNat-1+1 by omega,pow_succ] at c
    omega
  subst a
  have q : (-b).toNat=0 := by
    exact (Nat.pow_right_injective (by decide : 1<3)) (by simpa using e.symm)
  omega

theorem gap {k N : ℕ} {a b : ℤ} (p : Delta k N a b)
    (c : 4*N<2^k) (l : a.natAbs≤2*k) : a=0 ∧ b=0 := by
  have f (u : ℕ) (w : u≤2*k) : 2*(N:ℝ)/2^(3*k)<1/((2:ℝ)^u+1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    have g := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) w
    have e : 4*(N:ℝ)<2^k := by exact_mod_cast c
    have q := mul_lt_mul_of_pos_right e (by positivity : (0:ℝ)<2^(2*k))
    rw [← pow_add,show k+2*k=3*k by omega] at q
    nlinarith [one_le_pow₀ (n:=2*k) (by norm_num : (1:ℝ)≤2)]
  by_cases w : 0≤a
  · exact posCase w (p.2.trans_lt (f _ (by omega)))
  have v := p.2.trans_lt (f (-a).toNat (by omega))
  have z := posCase (by omega : 0≤ -a) (b:=-b) (by push_cast;rw [neg_mul,neg_mul,← neg_add,abs_neg];exact v)
  omega
#print axioms gap
end IslandPortGap

import SieveLimit
import Mathlib.Data.Nat.Log

/-! Deleting m positions from a balanced word, with prescribed numbers of
    ones and zeros removed, has a uniform lower weight for 2*m^2 ≤ n. -/
namespace Q1Top

def lag (i : ℕ) := Nat.clog 2 (3^i)

theorem lower_pow (i : ℕ) : 3^i ≤ 2^lag i :=
  Nat.le_pow_clog (by decide) _

theorem upper_pow (i : ℕ) : 2^lag i < 2*3^i := by
  by_cases h : lag i=0
  · rw [h,pow_zero]; have := Nat.one_le_pow i 3 (by decide); omega
  have a : 2^(lag i-1) < 3^i := Nat.pow_lt_of_lt_clog (by unfold lag at *;omega)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ lag i),pow_succ']
  exact Nat.mul_lt_mul_of_pos_left a (by decide)

theorem lag_strict : StrictMono lag := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by
    rw [pow_succ]; have := upper_pow i; omega)

theorem lag_small (i : ℕ) : lag i ≤ 2*i :=
  Nat.clog_le_of_le_pow (Q2Audit.Regime.three _)

def B (n m i : ℕ) := (2*n-m).choose (n-i)

theorem drop_one {n m i : ℕ} (hm : m < n) (hi : i ≤ m+1) :
    ∃ j ≤ m, (n-m)*B n m j ≤ 2*n*B n (m+1) i := by
  have e : 2*n-(m+1)+1 = 2*n-m := by omega
  cases i with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_⟩
    have t := Nat.choose_mul_succ_eq (2*n-(m+1)) n
    rw [e,show 2*n-m-n=n-m by omega] at t
    unfold B
    rw [Nat.sub_zero,mul_comm (n-m),← t,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ i =>
    refine ⟨i,by omega,?_⟩
    have t := Nat.add_one_mul_choose_eq (2*n-(m+1)) (n-(i+1))
    rw [e, show n-(i+1)+1=n-i by omega] at t
    unfold B
    rw [mul_comm (n-m)]
    exact (Nat.mul_le_mul_left _ (show n-m ≤ n-i by omega)).trans
      (t.symm.le.trans (Nat.mul_le_mul_right _ (by omega)))

theorem balanced {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    ((n:ℝ) - (m:ℝ)^2) * n.centralBinom ≤ (n:ℝ) * 2^m * B n m i := by
  induction m generalizing i with
  | zero =>
    have : i=0 := by omega
    simp [this,B,Nat.centralBinom_eq_two_mul_choose]
  | succ m ih =>
    obtain ⟨j,hj,z⟩ := drop_one (show m<n by omega) hi
    have e : ((n:ℝ)-m)*B n m j ≤ 2*(n:ℝ)*B n (m+1) i := by
      have p := Nat.cast_le (α:=ℝ) |>.mpr z
      push_cast [Nat.cast_sub (by omega : m≤n)] at p
      exact p
    have q : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have r : 0 ≤ (n:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast (show m≤n by omega))
    have v := mul_le_mul_of_nonneg_left (ih (by omega) hj) r
    have u := mul_le_mul_of_nonneg_left e (show 0 ≤ (n:ℝ)*2^m by positivity)
    have w : 0 ≤ ((n:ℝ)*(m+1)+(m:ℝ)^3)*n.centralBinom := by positivity
    apply le_of_mul_le_mul_left _ q
    rw [Nat.cast_succ,pow_succ (2:ℝ) m]
    linarith only [u,v,w]

theorem balanced_half {n m i : ℕ} (hn : 0 < n) (hm : 2*m^2 ≤ n) (hi : i ≤ m) :
    n.centralBinom ≤ 2 * 2^m * B n m i := by
  have q : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 2*(m:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hm
  have r := balanced (n:=n) (m:=m) (i:=i) (by nlinarith) hi
  have v := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n.centralBinom)
  have a : (n.centralBinom:ℝ) ≤ 2 * 2^m * B n m i := by
    apply le_of_mul_le_mul_left _ q
    linarith only [r,v]
  exact_mod_cast a

#print axioms lag_strict
#print axioms balanced_half
end Q1Top

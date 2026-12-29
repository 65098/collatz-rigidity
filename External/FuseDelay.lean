import FuseUniform
import Mathlib.NumberTheory.Multiplicity
namespace FuseDelay
open FuseState Finset Classical
noncomputable section

def delay (h : ℕ) := 3 + padicValNat 2 h

theorem cap (h : ℕ) (c : ℤ) : depth h c ≤ delay h := by
  by_cases u : h=0
  · have e := FuseState.le h c;omega
  have t : (2:ℤ)^depth h c ∣ 3^(h+h)-1 := by
    rw [pow_add,show (3:ℤ)^h*3^h-1 = (3^h-1)*(3^h+1) by ring]
    exact dvd_mul_of_dvd_left (good h c).2 _
  have p : 1 < (3:ℕ)^(h+h) := Nat.one_lt_pow (by omega) (by decide)
  have a : 2^depth h c ∣ (3:ℕ)^(h+h)-1 := by
    rw [←Int.natCast_dvd_natCast,Int.ofNat_sub p.le]
    push_cast
    exact t
  have j := (padicValNat_dvd_iff_le (by omega : (3:ℕ)^(h+h)-1 ≠ 0)).mp a
  have z := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide)
    (by omega : h+h≠0) (show Even (h+h) from ⟨h,rfl⟩)
  rw [show 3+1=2^2 by decide,show 3-1=2 by decide,padicValNat.prime_pow,
    padicValNat.self (by decide),← two_mul,padicValNat.mul (by decide) u,
    padicValNat.self (by decide)] at z
  rw [←two_mul] at j
  unfold delay;omega

theorem factorial (H : ℕ) :
    ∑ i ∈ range (H+1), padicValNat 2 i = padicValNat 2 H.factorial := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_pos _).ne',add_comm]

def fee (i : ℕ) := 2+2*delay i+2*delay (i+2)
def bill (H h : ℕ) := ∑ i ∈ range H, min h (i+1)*fee i

theorem total (H : ℕ) :
    ∑ i ∈ range H, fee i ≤ 22*H := by
  have e : ∑ i ∈ range H, padicValNat 2 i ≤ H :=
    (sum_le_sum_of_subset (range_mono (by omega : H ≤ H+1))).trans
      ((factorial H).le.trans (padicValNat_factorial_le 2 _))
  have q : ∑ i ∈ range H, padicValNat 2 (i+2) ≤ H+1 := by
    have a := (factorial (H+1)).le.trans (padicValNat_factorial_le 2 _)
    rw [show H+1+1=2+H by omega,sum_range_add] at a
    simp_rw [add_comm 2] at a
    omega
  cases H with
  | zero => simp
  | succ H =>
    simp only [fee,delay,sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul,mul_add]
    omega

theorem upper (H h : ℕ) : bill H h ≤ h*(22*H) := by
  apply le_trans _ (Nat.mul_le_mul_left h (total H))
  rw [mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_left ..)

theorem bend {H h : ℕ} (a : h < H) :
    bill H (h+2)+bill H h + fee h = 2*bill H (h+1) := by
  unfold bill
  have e : ∑ i ∈ range H, (if h=i then fee i else 0) = fee h := by simp [a]
  rw [←e,←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases z : h=i
  · subst i
    simp only [if_true,min_eq_right (show h+1≤h+2 by omega),min_eq_left (show h≤h+1 by omega),min_self]
    ring
  rw [if_neg z,add_zero,←add_mul,←mul_assoc]
  congr 1
  omega
end
end FuseDelay

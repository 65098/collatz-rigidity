-- Lean 4.30.0-rc2. Uniform in every admissible scale n ≤ h/2.
import MatchingLabels
import StripLogCost
namespace GuardMatchPower
open ScaleFloor ScaleMatching StripLogCost IslandLadderLog StripClock IslandPortTower
open GuardClockReuse Filter GateTest
noncomputable section

def relative (n m : ℕ) := (m:ℝ)/(2:ℝ)^n

theorem compare {h n : ℕ} (a : Ready h) (v : n≤h/2) (m : ℕ) :
    charge h n m ≤ 4000000000*(weight h:ℝ)*relative n m := by
  let r := (h-n).sqrt
  have f := a.1
  have t : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have u : 1≤r := Nat.sqrt_le_sqrt (by omega : 1≤h-n)
  have e : root h ≤ 2*r := by
    have y : h-n<(r+1)*(r+1) := Nat.lt_succ_sqrt _
    have j : root h*root h≤h := (Nat.sqrt_le _).trans (by unfold depth;omega)
    by_contra! q
    have := Nat.mul_le_mul q q
    have key : h≤2*(h-n) := by omega
    simp only [Nat.succ_eq_add_one] at this
    nlinarith
  have l : (6*step h+2:ℝ)*span h ≤ 2000000000*weight h*(r:ℝ) := by
    exact_mod_cast (StripLogCost.bound a).trans ((Nat.mul_le_mul_left _ e).trans
      (by exact le_of_eq (by ring)) : 1000000000*weight h*root h≤2000000000*weight h*r)
  have rp : (0:ℝ)<r := by exact_mod_cast u
  unfold charge relative
  rw [div_le_iff₀ rp]
  apply (mul_le_mul_of_nonneg_right l (by positivity : 0≤2*(m:ℝ)/2^n)).trans
  exact le_of_eq (by ring)

theorem logBound (t : ℝ) (p : 0<t) (h : ℕ) :
    (weight h:ℝ) ≤ 2*(1+1/(t*Real.log 2))^3*(((h:ℝ)+1)^t)^3 := by
  let q := h.log2+1
  have b : 0<Real.log 2 := Real.log_pos (by norm_num)
  have a : (2:ℝ)^h.log2≤(h:ℝ)+1 := by
    by_cases e : h=0
    · subst h;norm_num [Nat.log2]
    exact_mod_cast (Nat.log2_self_le e).trans (Nat.le_succ h)
  have d := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at d
  have z := Real.log_le_sub_one_of_pos (by positivity : 0<((h:ℝ)+1)^t)
  rw [Real.log_rpow (by positivity)] at z
  have one : (1:ℝ)≤((h:ℝ)+1)^t := Real.one_le_rpow (by simp) p.le
  have r : (q:ℝ) ≤ (1+1/(t*Real.log 2))*((h:ℝ)+1)^t := by
    unfold q;push_cast
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    have l : (h.log2:ℝ)≤((h:ℝ)+1)^t/(t*Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left d p.le]
    linarith
  have g : weight h ≤ 2*q^3 := by
    have y : q.sqrt+1≤2*q := by have := Nat.sqrt_le_self q; unfold q at *;omega
    exact (Nat.mul_le_mul_left (q^2) y).trans (by exact le_of_eq (by ring))
  apply (show (weight h:ℝ) ≤ 2*(q:ℝ)^3 by exact_mod_cast g).trans
  rw [mul_assoc 2 (_^3) (_^3),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 3) (by norm_num)

def fee (A p : ℝ) (h : ℕ) := 4000000000*(weight h:ℝ)*(A/((h:ℝ)+1)^p)

theorem paid {A p : ℝ} (a : 0≤A) (v : 1<p) : Summable (fee A p) := by
  let t := (p-1)/6
  have g : 0<t := by unfold t;linarith
  let q := p-3*t
  have f : 1<q := by unfold q t;linarith
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^q) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr f)
  apply Summable.of_nonneg_of_le (fun i => by unfold fee;positivity) _
    (s.mul_left (4000000000*(2*(1+1/(t*Real.log 2))^3)*A))
  intro h
  unfold fee
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (logBound t g h)
    (by norm_num : (0:ℝ)≤4000000000)) (by positivity : 0≤A/((h:ℝ)+1)^p)).trans
  have y : ((h:ℝ)+1)^p=(((h:ℝ)+1)^t)^3*((h:ℝ)+1)^q := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    congr 1;unfold q;push_cast;ring
  rw [y];exact le_of_eq (by field_simp)
#print axioms compare
#print axioms paid
end
end GuardMatchPower

-- Lean 4.30.0-rc2. Uniform price over all contraction depths.
import IslandLadder
namespace IslandLadderMass
open IslandRestart IslandRestartMass IslandLadder GuardClockTail GuardRunStack
open Classical PrimitiveRoots WordCover Real
noncomputable section

def event (k : ℕ) (x : ℕ) := breach (6*k) x (6*k)

theorem repeatTail {k H : ℕ} (l : 6*k≤H) :
    F H (event k) ≤ 2*exp (-((6*k:ℕ):ℝ)/32768) := by
  have q (n : ℕ) : (tally (event k) (n*2^(6*k)):ℝ)*exp ((6*k:ℕ)/32768:ℝ) ≤
      2*(n:ℝ)*2^(6*k) := by
    induction n with
    | zero => simp [tally,OddCharge.bill]
    | succ n ih =>
      have t := GuardClockTail.count (6*k) (n*2^(6*k))
      rw [GuardArmWalk.asSum] at t ih
      rw [Nat.succ_mul,GuardArmWalk.asSum,Finset.sum_range_add,add_mul,Nat.cast_succ]
      unfold event at *
      linarith
  have w := q (2^(H-6*k))
  rw [← pow_add,Nat.sub_add_cancel l,Nat.cast_pow,Nat.cast_ofNat,mul_assoc 2,
    ← pow_add,Nat.sub_add_cancel l] at w
  unfold F
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact w

theorem pull {d h k : ℕ} (l : d+6*k≤h) (v : 6*h≤2^(6*k)) :
    F (h+1) (Lost d (6*h) (event k)) ≤ loss h*(2*exp (-((6*k:ℕ):ℝ)/32768)) := by
  let H := h+1-d
  have z : 6*h≤2^H := v.trans (Nat.pow_le_pow_right (by decide) (by unfold H;omega))
  have b : 2^(H+d)+6*h*2^d≤2^d*2^(H+1) := by
    rw [pow_add,pow_succ,mul_comm (2^d),mul_assoc (2^H) 2, mul_comm 2 (2^d),← mul_assoc (2^H)]
    have := Nat.mul_le_mul_right (2^d) z;omega
  have a := IslandRestart.count d (6*h) _ _ (event k) b
  have c : tally (Lost d (6*h) (event k)) (2^(H+d)) ≤ (6*h+1)^2*2^d*tally (event k) (2^(H+1)) := by
    apply a.trans
    rw [pow_two,mul_assoc (6*h+1) (6*h+1),Nat.add_mul (6*h) 1 (2^d),one_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos d;omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left (repeatTail (H:=H+1) (k:=k)
    (by unfold H;omega)) (by unfold loss;positivity : 0≤loss h))
  rw [show h+1=H+d by unfold H;omega]
  unfold F loss
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity : 0<(2:ℝ)^(H+d)).le)
  push_cast
  rw [pow_add (2:ℝ),pow_succ (2:ℝ) H]
  exact le_of_eq (by field_simp)

theorem allDepth {k h : ℕ} (v : 6*h≤2^(6*k)) :
    F (h+1) (Fail k h) ≤ (h+1:ℝ)*(loss h*(2*exp (-((6*k:ℕ):ℝ)/32768))) := by
  let P (d x : ℕ) := d+6*k≤h ∧ Lost d (6*h) (event k) x
  let N := 2^(h+1)
  have r (d : ℕ) : F (h+1) (P d)≤loss h*(2*exp (-((6*k:ℕ):ℝ)/32768)) := by
    by_cases p : d+6*k≤h
    · simpa only [P,p,true_and] using pull p v
    unfold F
    rw [GuardArmWalk.asSum]
    simp [P,p,bit]
    unfold loss;positivity
  apply le_trans (b:=∑ d ∈ Finset.range (h+1), F (h+1) (P d))
  · unfold F
    simp_rw [GuardArmWalk.asSum]
    rw [← Finset.sum_div,Finset.sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    by_cases f : Fail k h x
    · rw [bit,if_pos f]
      obtain ⟨d,u,w⟩ := f
      have a : P d x := ⟨u,w⟩
      apply le_trans _ (Finset.single_le_sum (f:=fun j => (bit (P j x):ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : d<h+1)))
      simp [bit,a]
    rw [bit,if_neg f,Nat.cast_zero]
    positivity
  simpa using Finset.sum_le_card_nsmul (Finset.range (h+1)) (fun d => F (h+1) (P d))
    _ (fun d _ => r d)

def exceptional (h : ℕ) := Fail (h/2048) h

set_option maxRecDepth 16384 in
theorem paid : Summable (rate exceptional) := by
  have z := (Real.summable_pow_mul_exp_neg_nat_mul 3
    (by norm_num : (0:ℝ)<1/33554432)).mul_left 800
  apply (summable_nat_add_iff 6144).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    ((summable_nat_add_iff 6144).mpr z)
  intro i
  let h := i+6144
  let k := h/2048
  have u : 3≤k := by unfold k h;omega
  have f (j : ℕ) (q : 3≤j) : 12288*(j+1)≤2^(6*j) := by
    induction j,q using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [Nat.mul_succ 6 j,pow_add];omega
  have g : 3≤k → 6*h≤2^(6*k) := by
    intro j
    have := f k j
    exact le_trans (by unfold k;omega : 6*h≤12288*(k+1)) this
  by_cases p : 3≤k
  · have c := allDepth (k:=k) (h:=h) (g p)
    have w : rate exceptional h=2*F (h+1) (Fail k h) := by
      unfold rate exceptional F
      rw [pow_succ' 2 h,pow_succ' (2:ℝ) h]
      unfold k
      field_simp
    rw [w]
    apply le_trans (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤2))
    have a : (1:ℝ)≤h := by exact_mod_cast (by unfold h;omega : 1≤h)
    have b : (h:ℝ)≤1024*((6*k:ℕ):ℝ) := by
      exact_mod_cast (by unfold k h;omega : h≤1024*(6*k))
    have e : exp (-((6*k:ℕ):ℝ)/32768)≤exp (-(1/33554432:ℝ)*h) :=
      exp_le_exp.mpr (by linarith)
    have y : loss h≤100*(h:ℝ)^2 := by
      unfold loss
      have := pow_le_pow_left₀ (by positivity : 0≤6*(h:ℝ)+1) (by linarith : 6*(h:ℝ)+1≤7*h) 2
      nlinarith
    change _ ≤ 800*((h:ℝ)^3*exp (-(1/33554432:ℝ)*h))
    apply le_trans (b:=2*(2*h*(100*(h:ℝ)^2*(2*exp (-(1/33554432:ℝ)*h)))))
    · have : 0≤loss h := by unfold loss;positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : (h:ℝ)+1≤2*h)
        (mul_le_mul y (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤2))
          (mul_nonneg (by norm_num) (exp_pos _).le) (by positivity))
          (mul_nonneg this (mul_nonneg (by norm_num) (exp_pos _).le)) (by positivity)) (by norm_num)
    exact le_of_eq (by ring)
  unfold k h at p;omega
#print axioms paid
end
end IslandLadderMass

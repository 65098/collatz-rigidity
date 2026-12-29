-- Lean 4.30.0-rc2. Logarithmic step size; all levels charged back to one shell.
import IslandLadderMass
namespace IslandLadderLog
open IslandLadder IslandLadderMass IslandRestart IslandRestartMass
open PrimitiveRoots GuardRunStack CrossScale Clock24 Real
noncomputable section

def step (h : ℕ) := 32768*(h.log2+1)
def badAt (h : ℕ) := Fail (step h) h
theorem cap (h : ℕ) : 6*h≤2^(6*step h) := by
  have a := Nat.lt_log2_self (n:=h)
  have b := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3+(h.log2+1)≤6*step h by unfold step;omega)
  rw [pow_add] at b
  omega

theorem decay (h : ℕ) :
    exp (-((6*step h:ℕ):ℝ)/32768)≤1/((h:ℝ)+1)^6 := by
  have a : (h:ℝ)+1≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h))
  have b : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have c := pow_le_pow_left₀ (by positivity) (a.trans
    (pow_le_pow_left₀ (by norm_num) b _)) 6
  rw [← pow_mul,← Real.exp_nat_mul] at c
  rw [neg_div,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply c.trans
  apply exp_le_exp.mpr
  unfold step
  push_cast
  linarith

theorem paid : Summable (rate badAt) := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(3:ℕ))).mul_left 392
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    ((summable_nat_add_iff 1).mpr a)
  intro h
  have w : rate badAt h=2*F (h+1) (Fail (step h) h) := by
    unfold rate badAt F
    rw [pow_succ' 2 h,pow_succ' (2:ℝ) h];field_simp
  rw [w]
  apply le_trans (mul_le_mul_of_nonneg_left (allDepth (cap h)) (by norm_num : (0:ℝ)≤2))
  have y : loss h≤98*((h:ℝ)+1)^2 := by
    unfold loss
    have := pow_le_pow_left₀ (by positivity : 0≤6*(h:ℝ)+1)
      (by linarith : 6*(h:ℝ)+1≤7*(h+1:ℝ)) 2
    nlinarith
  apply le_trans (b:=2*(((h:ℝ)+1)*(98*((h:ℝ)+1)^2*(2*(1/((h:ℝ)+1)^6)))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul y
      (mul_le_mul_of_nonneg_left (decay h) (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)) (by positivity)) (by norm_num)
  push_cast
  exact le_of_eq (by field_simp;ring)

theorem descend {h k x : ℕ} (p : 0<k) (u : x≤2^(h+1)) (g : ¬Fail k h x) :
    ∃ t≤6*h, run x t≤2^(7*k)+6*h := by
  by_cases l : h<6*k
  · exact ⟨0,by omega,by rw [run];exact u.trans ((Nat.pow_le_pow_right
      (by decide) (by omega : h+1≤7*k)).trans (by omega))⟩
  let n := h/k-6
  have v : 6≤h/k := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have f : n*k+6*k≤h := by
    rw [← add_mul,show n+6=h/k by unfold n;omega];exact Nat.div_mul_le_self _ _
  have r : h+1≤n*k+7*k := by
    have b := Nat.mod_add_div h k
    rw [mul_comm k] at b
    have e := Nat.mod_lt h p
    rw [← add_mul,show n+7=h/k+1 by unfold n;omega,Nat.succ_mul];omega
  obtain ⟨t,e,w,_⟩ := ladder g n f
  refine ⟨t,by omega,?_⟩
  have a := out e
  have b := u.trans (Nat.pow_le_pow_right (by decide) r)
  rw [pow_add] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n*k))
  rw [mul_add,mul_comm _ (6*h)]
  have := Nat.mul_le_mul_right (2^(n*k)) (by omega : t≤6*h)
  omega
#print axioms paid
#print axioms descend
end
end IslandLadderLog

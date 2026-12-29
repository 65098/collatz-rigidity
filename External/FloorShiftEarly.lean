import FloorShift
import TimedShift

/-! Before an aligned coupling time every input is at least 32, so even
labels with a finite exceptional set below 32 can be tested. -/
namespace FloorShift
open Finset FuseTime FuseWarm Q3ShellCount CrossScale TimedShift
noncomputable section
variable {s h T H R c t x : ℕ} {f : ℕ → ℝ} {P : ℕ → Prop}

theorem transport (v : ∀ x ≥ 32, P x ↔ P (CrossScale.T x))
    (a : 32*2^t ≤ x) : P x ↔ P (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have q := early a (Nat.le_succ t)
    rw [run.eq_2]
    exact (ih (by rw [pow_succ] at a; omega)).trans (v _ q)

theorem offset [DecidablePred P] (v : ∀ x ≥ 32, P x ↔ P (CrossScale.T x))
    (a : t+5≤h) (c : ℕ) (w : ∀ j, |f j| ≤ 1) :
    (∑ b ∈ (box h).filter P, f b) ≤ (∑ b ∈ (box h).filter P, f (b+c)) +
      (errors t (2^h) 1 (2^h) c:ℝ) + 2*c := by
  let F (j : ℕ) := if P (2^h+j) then f (2^h+j) else 0
  have g (j : ℕ) : |F j| ≤ 1 := by unfold F; split; exact w _; norm_num
  have d (j : ℕ) : F (j+c) ≤
      (if P (2^h+j) then f (2^h+j+c) else 0) +
      (different t (2^h+j) (2^h+j+c):ℝ) := by
    have l : 32*2^t ≤ 2^h := by
      have e := Nat.pow_le_pow_right (by decide : 0<2) a
      rw [pow_add,mul_comm] at e
      exact e
    simp only [F,←Nat.add_assoc,different]
    by_cases e : run (2^h+j) t = run (2^h+j+c) t
    · have u := transport v (by omega : 32*2^t ≤ 2^h+j)
      have q := transport v (by omega : 32*2^t ≤ 2^h+j+c)
      simp [u,q,e]
    have y := abs_le.mp (w (2^h+j+c))
    rw [if_neg e]
    split_ifs <;> push_cast <;> linarith only [y.1,y.2]
  have y := sum_le_sum (s:=range (2^h)) (fun j _ => d j)
  rw [sum_add_distrib] at y
  simp only [sum_filter,box,sum_Ico_eq_sum_range,
    show 2^(h+1)-2^h=2^h by rw [pow_succ]; omega,errors,one_mul,Nat.cast_sum]
  exact (drift (2^h) c F g).trans (add_le_add y le_rfl)

theorem aligned (u : Ready T) (p : 0 < H) (l : c≤2^(R*R)) (a : clock H R≤h) :
    (errors (clock H R) (2^h) 1 (2^h) c:ℝ) ≤ price T R/H * 2^h := by
  have y := full (by decide : 1%2=1) (2^h) c (clock H R) (2^(h-clock H R))
  push_cast at y
  rw [←pow_add,Nat.sub_add_cancel a,←pow_add,Nat.sub_add_cancel a] at y
  apply y.trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact wide u p (Nat.zero_le R) l

theorem invariant [DecidablePred P] (v : ∀ x ≥ 32, P x ↔ P (CrossScale.T x))
    (u : Ready T) (p : 0 < H) (l : s≤R*R) (a : clock H R+5≤h) :
    deviation ((box h).filter P) h s ≤ price T R/H + 2*2^s/2^h := by
  have b : s≤h := by unfold clock at a; omega
  rw [←mul_div_cancel_right₀ (price T R/H) (by positivity : (2:ℝ)^h ≠ 0),←add_div]
  apply estimate b
  intro c hc g w
  apply (offset v a c w).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  apply add_le_add
  · exact aligned u p (hc.le.trans (Nat.pow_le_pow_right (by decide : 0<2) l)) (by omega)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.le) (by norm_num)

#print axioms invariant
end
end FloorShift

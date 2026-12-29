-- Lean 4.30-rc2. Joint signed deviations for the three arms.
import GuardRunTriple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
namespace GuardArmWalk
open CrossScale Clock24 Real
noncomputable section

def od (t d h : ℕ) : ℝ := odds (2*t+d) (h+1)
def D (s : ℝ) (t h : ℕ) : ℝ :=
  od t 0 h-od t 1 h+s*(od t 2 h-od t 1 h)+(1+s)
def inc (s : ℝ) (t h : ℕ) := D s t (h+1)-D s t h
def V (s : ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => 0
  | h+1 => V s t h+(inc s t h)^2
def W (s a : ℝ) (t h : ℕ) := exp (a*D s t h-a^2*V s t h/2)

theorem zero (s : ℝ) (t : ℕ) : D s t 0=0 := by
  unfold D od
  have u (d : ℕ) : odds (2*t+d) 1=d%2 := by simp [odds,run]
  rw [u,u,u];norm_num;ring

theorem lift (s : ℝ) (t h n : ℕ) :
    D s (t+2^h*n) h=D s t h := by
  have p (d : ℕ) : od (t+2^h*n) d h=od t d h := by
    unfold od
    rw [show 2*(t+2^h*n)+d=2*t+d+2^(h+1)*n by ring]
    exact_mod_cast (DeepFork.shadow _ _ _).1
  unfold D;rw [p,p,p]

theorem varLift (s : ℝ) (t h n : ℕ) :
    V s (t+2^h*n) h=V s t h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    have e : t+2^(h+1)*n=t+2^h*(2*n) := by ring
    rw [V,V,inc,inc,lift,e,lift,ih]

theorem flip (s : ℝ) (t h : ℕ) :
    inc s (t+2^h) h= -inc s t h := by
  have p (d : ℕ) :
      od (t+2^h) d (h+1)+od t d (h+1)=2*od t d h+1 := by
    have g := DeepFork.shadow (2*t+d) 1 (h+1)
    have v : 3^(odds (2*t+d) (h+1))%2=1 := by
      rw [Nat.pow_mod];simp
    unfold od
    rw [show 2*(t+2^h)+d=2*t+d+2^(h+1)*1 by ring, odds,odds.eq_2 (2*t+d) (h+1),g.1,g.2]
    exact_mod_cast (by omega : odds (2*t+d) (h+1)+
      (run (2*t+d) (h+1)+3^odds (2*t+d) (h+1)*1)%2+
      (odds (2*t+d) (h+1)+run (2*t+d) (h+1)%2)=2*odds (2*t+d) (h+1)+1)
  have z := lift s t h 1
  rw [mul_one] at z
  rw [inc,inc,z]
  unfold D
  rw [eq_sub_of_add_eq (p 0),eq_sub_of_add_eq (p 1),eq_sub_of_add_eq (p 2)]
  ring

theorem pair (s a : ℝ) (t h : ℕ) :
    W s a t (h+1)+W s a (t+2^h) (h+1) ≤ 2*W s a t h := by
  have p (x : ℕ) : W s a x (h+1)=W s a x h*exp (a*inc s x h)*exp (-((a*inc s x h)^2/2)) := by
    unfold W;rw [V,← exp_add,← exp_add];congr 1;unfold inc;ring
  have z : W s a (t+2^h) h=W s a t h := by
    unfold W;simpa using congrArg₂ (fun x y => exp (a*x-a^2*y/2)) (lift s t h 1) (varLift s t h 1)
  rw [p,p (t+2^h),z,flip,mul_neg,neg_sq,exp_neg ((a*inc s t h)^2/2)]
  have g := Real.cosh_le_exp_half_sq (a*inc s t h)
  rw [Real.cosh_eq] at g
  have q := mul_le_mul_of_nonneg_left g (show 0≤W s a t h by unfold W; positivity)
  rw [mul_pow] at q
  field_simp
  linarith

#print axioms pair
end
end GuardArmWalk

namespace GuardArmWalk
open PrimitiveRoots WordCover Real Classical
noncomputable section

theorem total (s a : ℝ) (h : ℕ) :
    (∑ t ∈ Finset.range (2^h), W s a t h) ≤ (2:ℝ)^h := by
  induction h with
  | zero => simp [W,zero,V]
  | succ h ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum (fun t _ => show
      W s a t (h+1)+W s a (2^h+t) (h+1)≤ 2*W s a t h by
        rw [Nat.add_comm (2^h) t];exact pair _ _ _ _))
    rw [← Finset.mul_sum,pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem full (s a : ℝ) (h : ℕ) :
    (∑ t ∈ Finset.range (2*2^h), W s a t h) ≤ 2*(2:ℝ)^h := by
  rw [two_mul,Finset.sum_range_add,two_mul]
  apply add_le_add (total _ _ _)
  apply le_trans _ (total s a h)
  apply Finset.sum_le_sum
  intro t _
  have g : W s a (t+2^h) h=W s a t h := by
    unfold W;simpa using congrArg₂ (fun x y => exp (a*x-a^2*y/2)) (lift s t h 1) (varLift s t h 1)
  rw [Nat.add_comm (2^h) t,g]

theorem asSum (P : ℕ → Prop) (N : ℕ) :
    (tally P N:ℝ)=∑ t ∈ Finset.range N, (bit (P t):ℝ) := by
  unfold tally
  induction N with
  | zero => simp [OddCharge.bill]
  | succ n ih => rw [OddCharge.bill,Finset.sum_range_succ,Nat.cast_add,ih]

def OK (s a : ℝ) (h t : ℕ) :=
  a*D s t h-a^2*V s t h/2 ≤ 2*log (h+1:ℝ)

theorem exceptional (s a : ℝ) (h : ℕ) :
    (tally (fun t => ¬OK s a h t) (2*2^h):ℝ)*(h+1:ℝ)^2 ≤ 2*2^h := by
  rw [asSum,Finset.sum_mul]
  apply le_trans _ (full s a h)
  apply Finset.sum_le_sum
  intro t _
  by_cases g : OK s a h t
  · simp [bit,g];unfold W;positivity
  have l : (h+1:ℝ)^2 < W s a t h := by
    unfold OK at g
    have u := Real.exp_lt_exp.mpr (lt_of_not_ge g)
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),← sq] at u
    exact u
  simpa [bit,g] using l.le

open GuardRunStack
theorem transfer (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P))
    (s : ℝ) (a : ℕ → ℝ) :
    ¬Summable (rate (fun h t => P h t ∧ OK s (a h) h t)) := by
  intro g
  apply d
  have f := Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))
  have u := ((summable_nat_add_iff 1).mpr f).mul_left 2
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ (u.add g)
  intro h
  have v := GuardRunPack.split (P h) (fun t => ¬OK s (a h) h t) (2*2^h)
  simp only [not_not] at v
  unfold rate
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr v : (_:ℝ)≤_) (by positivity))
  rw [Nat.cast_add,add_div]
  apply add_le_add _ le_rfl
  change _ ≤ (2:ℝ)*(1/((↑(h+1:ℕ):ℝ)^2))
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  exact exceptional _ _ _

#print axioms transfer
end
end GuardArmWalk

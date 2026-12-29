-- Lean 4.30.0-rc2. Uniform future prefix deviations, using GuardClockTail.pair.
import IslandPortRatioDirectMenu
import GuardClockTail
namespace IslandPortRatioFutureTail
open Finset Classical GuardClockTail Real Clock24 CrossScale
noncomputable section
theorem weight (a : ℝ) (t B : ℕ) (e : t≤B) :
    (∑ z∈range (2^B),GuardClockTail.val a z t)≤(2:ℝ)^B := by
  induction B generalizing t with
  | zero => simp [show t=0 by omega,GuardClockTail.val,dev,odds]
  | succ B ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ']
    by_cases g : t=B+1
    · subst t
      apply le_trans (sum_le_sum (fun i _ => show GuardClockTail.val a i (B+1)+GuardClockTail.val a (2^B+i) (B+1) ≤
          2*GuardClockTail.val a i B by rw [add_comm (2^B)];exact pair a i B))
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _ le_rfl) (by norm_num)
    have l : t≤B := by omega
    have w (i : ℕ) : GuardClockTail.val a (2^B+i) t=GuardClockTail.val a i t := by
      unfold GuardClockTail.val dev
      rw [show 2^B+i=i+2^t*2^(B-t) by rw [←pow_add,Nat.add_sub_of_le l,add_comm],
        (DeepFork.shadow ..).1]
    simp only [w,←two_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ l) (by norm_num)
def radius (t L : ℕ) := Real.sqrt (2*(t:ℝ)*Real.log L)
def bad (B t L : ℕ) := (range (2^B)).filter fun z => radius t L < |dev z t|
theorem cost (B t L : ℕ) (e : t≤B) (p : 1≤L) :
    (bad B t L).card*L≤2*2^B := by
  by_cases g : t=0
  · simp [bad,g,dev,odds,radius]
  let a := radius t L/t
  have l : 1≤(L:ℝ) := by exact_mod_cast p
  have t0 : 0<(t:ℝ) := by positivity
  have r : (radius t L)^2=2*(t:ℝ)*Real.log L :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg l))
  have m : 0≤a := by unfold a radius;positivity
  have eq : a*radius t L-t*a^2/2=Real.log L := by
    unfold a;field_simp;linarith only [r]
  have f (z) (Z : z∈bad B t L) : (L:ℝ)≤GuardClockTail.val a z t+GuardClockTail.val (-a) z t := by
    have h := mul_le_mul_of_nonneg_left (mem_filter.mp Z).2.le m
    unfold GuardClockTail.val
    rw [←Real.exp_log (by linarith : (0:ℝ)<L)]
    rcases le_total 0 (dev z t) with u|u
    · rw [abs_of_nonneg u] at h
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    rw [abs_of_nonpos u] at h
    exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by linarith))
  have c := sum_le_sum f
  have b := c.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold GuardClockTail.val; positivity))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at b
  have u := b.trans (add_le_add (weight a t B e) (weight (-a) t B e))
  rw [←two_mul] at u
  exact_mod_cast u
#print axioms cost
end
end IslandPortRatioFutureTail

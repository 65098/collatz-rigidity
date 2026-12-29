-- Lean 4.30.0-rc2. A cubic barrier for the conditional probability of a missing synchronous certificate.
import StripBurn
namespace StripCubic
open ActiveWalk
noncomputable section

theorem jump {s : S} (h : 0<s.1) :
    level (L s)+level (R s)=2*level s ∧
    (level (L s))^3+(level (R s))^3 ≤ 2*(level s)^3+6*level s := by
  rcases s with ⟨_|j,c⟩
  · simp at h
  simp only [level,L,R,Nat.succ_ne_zero,if_false]
  split <;> simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> ring_nf <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem barrier (n : ℕ) (s : S) (z : ℝ) (a : 0≤z) :
    3*(z^2-(n:ℝ))*level s-(level s)^3 ≤ 2*z^3*tree live n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : s=dead
    · subst s;simp [level,dead,tree,live]
    rw [tree,live,if_neg h,Nat.cast_zero]
    have b : 0≤level s := Nat.cast_nonneg _
    linarith only [mul_nonneg (sq_nonneg (level s-z)) (show 0≤level s+2*z by linarith)]
  | succ n ih =>
    by_cases h : 0<s.1
    · obtain ⟨l,k⟩ := jump h
      have u := congrArg (fun y : ℝ => 3*(z^2-n)*y) l
      dsimp only at u
      rw [tree,mean,Nat.cast_succ]
      linarith only [ih (L s),ih (R s),u,k]
    have b : level s=0 := by simp [level,show s.1=0 by omega]
    rw [b,mul_zero,zero_pow (by decide : 3≠0),sub_zero]
    exact mul_nonneg (by positivity) (nonneg livePos _ _)

theorem floorBound (n : ℕ) (s : S) :
    level s ≤ Real.sqrt ((level s)^2+3*n)*tree live n s := by
  by_cases b : 0<level s
  · let z := Real.sqrt ((level s)^2+3*n)
    have w : z^2 = (level s)^2+3*n := Real.sq_sqrt (by positivity)
    have v := barrier n s z (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_left _ (show 0<2*z^2 by rw [w];positivity)
    change 2*z^2*level s ≤ 2*z^2*(z*tree live n s)
    linarith only [v,congrArg (fun t : ℝ => t*level s) w]
  exact (le_of_not_gt b).trans (mul_nonneg (Real.sqrt_nonneg _) (nonneg livePos _ _))

#print axioms barrier
#print axioms floorBound
end
end StripCubic

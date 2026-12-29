-- Lean 4.30.0-rc2. Exact single-table phases; only the pivot requires finer bins.
import IslandPortRatioQuietControlGap
namespace IslandPortRatioAbsolute
open IslandPortRatioPalette ForestPoolPairs GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPoolWord GuardLinkJumpSafe GuardLinkQuietDen ForestGateFamily
noncomputable section
variable {n : ℕ} {P : Pair n}
theorem small {s t : Slot} {u v q d e b : ℤ}
    (l : ratio s t u v) (V : 0<v)
    (A : s.A*q=s.M*s.Y+e) (B : t.A*q=t.M*t.Y+b)
    (f : 2*|e|<s.A*d) (g : 2*|b|<t.M) (p : t.A*d≤t.M) :
    |v*t.Y-u*s.Y|<v := by
  unfold ratio at l
  have E : s.A*t.M*(v*t.Y-u*s.Y)=v*(t.A*e-s.A*b) := by
    linear_combination v*t.A*A-v*s.A*B+s.Y*l
  have X : |t.A*e-s.A*b|<s.A*t.M := by
    have w := abs_sub (t.A*e) (s.A*b)
    rw [abs_mul,abs_mul,abs_of_pos t.ha,abs_of_pos s.ha] at w
    linarith only [w,mul_lt_mul_of_pos_left f t.ha,mul_lt_mul_of_pos_left g s.ha,
      mul_le_mul_of_nonneg_left p s.ha.le]
  apply lt_of_mul_lt_mul_left _ (mul_pos s.ha t.hm).le
  nth_rw 1 [←abs_of_pos (mul_pos s.ha t.hm)]
  rw [←abs_mul,E,
    abs_mul,abs_of_pos V,mul_comm _ v]
  exact mul_lt_mul_of_pos_left X V
def err (P : Pair n) (i : Arm n) (x : ℕ) := (rem0 P i.1 i.2 x:ℤ)
def val (P : Pair n) (i j : Arm n) (x : ℕ) :=
  den P i j*(value P j.1 j.2 x:ℤ)-den P j i*value P i.1 i.2 x
theorem test (a0 : 2^128≤n) (p : real P) {x y : ℕ} (s : x∈rows P) (t : y∈rows P)
    (i j : Arm n) (f : 2*|err P i x-err P i y|<(a P i.1 i.2:ℤ)*2^cut n)
    (g : 2*|err P j x-err P j y|<m P j.1 j.2) :
    |val P i j x-val P i j y|<den P i j := by
  have h := small (rat P x y i j) (positive P i j) (q:=diff P x y)
    (identity p s t i.1 i.2) (identity p s t j.1 j.2) f g (GuardLinkWordTight.slope a0 p j.1 j.2)
  unfold val
  rw [sub_sub_sub_comm,←mul_sub,←mul_sub]
  exact h
#print axioms test
end
end IslandPortRatioAbsolute

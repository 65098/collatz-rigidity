-- Lean 4.30.0-rc2. Cross-batch generalization of GuardLinkJumpGrid.test
-- and ForestJumpMixed.multiple. The later rows may come from distinct tables.
import StripPoolHubGrid
import ForestJumpDegree
namespace StripPoolDiv
open GuardLinkJump GuardLinkJumpSafe GuardLinkJumpBox
open ForestPoolPairs IslandPortRatioPoolWord StripTriStamp GuardLinkPoolPhase
open ForestGateFamily StripPoolBlind StripPoolSample Finset Classical
noncomputable section
variable {n O T w d : ℕ} {P Q R : Pair n}
theorem test {x y X Y : ℕ} (a : StripPoolMixed.Rule P Q R x y X Y d) (l : 3*w≤d)
    {i j : Arm n} (h : Box P O T w i) (g : Box P O T w j)
    (b : StripPoolCross.change P Q R x y X Y i.1 i.2) :
    StripPoolCross.change P Q R x y X Y j.1 j.2 ↔
      weight P O T w i*(slot P x y j.1 j.2).Y =
      weight P O T w j*(slot P x y i.1 i.2).Y := by
  apply a _ _ _ _ b _ _ (factor g x y).1 (factor h x y).1 (same h g x y)
  have q : (1:ℤ) ≤ radix n := by exact_mod_cast (show 1≤radix n from Nat.two_pow_pos _)
  exact (min_le_left _ _).trans ((factor g x y).2.1.trans
    ((pow_le_pow_right₀ (by decide) l).trans (le_mul_of_one_le_right (by positivity) q)))

variable {x y X Y : ℕ}
theorem multiple (p : real P) (s : x∈rows P) (t : y∈rows P)
    (a : StripPoolMixed.Rule P Q R x y X Y d) (u : 3*w≤d) {i j l : Arm n}
    (h : Box P O T w i) (g : Box P O T w j) (f : Box P O T w l)
    (b : StripPoolCross.change P Q R x y X Y i.1 i.2) (c : StripPoolCross.change P Q R x y X Y j.1 j.2)
    (e : StripPoolCross.change P Q R x y X Y l.1 l.2) :
    (ForestJumpMixed.fee P i j l:ℤ) ∣ (slot P x y i.1 i.2).Y := by
  have R : 0<radix n := Nat.two_pow_pos _
  have r (z : Arm n) : (radix n:ℤ) ∣ (slot P x y z.1 z.2).Y := by
    have H := congrArg Prod.snd ((info p t z.1).2.trans (info p s z.1).2.symm)
    have q : Nat.ModEq (radix n) (value P z.1 z.2 y) (value P z.1 z.2 x) := by
      rcases z with ⟨v,b0⟩
      cases b0
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  have L := ForestJumpDiv.two R (r i) (r j) ((test a u h g b).mp c)
  have M := ForestJumpDiv.three R (r i) (r l) ((test a u h f b).mp e)
  rw [show (T+w-timeN P i)-(T+w-timeN P j)=timeN P j-timeN P i by unfold Box at *;omega] at L
  rw [show (oddN P i-O)-(oddN P l-O)=oddN P i-oddN P l by unfold Box at *;omega] at M
  unfold ForestJumpMixed.fee
  push_cast
  exact ForestJumpDiv.combine R L M
#print axioms test
#print axioms multiple
end
end StripPoolDiv

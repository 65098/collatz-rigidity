-- Lean 4.30.0-rc2. Real landing slopes control the reciprocal cost.
import GuardLinkFlowCost
namespace GuardLinkFlowSlope
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietDen GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost IslandPortRatioPalette
open GuardDualTable
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
def level (P : Pair n) (i : Arm n) := (row P).h i.1
theorem slope (a : 2^128≤n) (p : real P) (i : Arm n) :
    2^height n*2^timeN P i ≤ 8*(3^oddN P i*2^level P i) ∧
    3^oddN P i*2^level P i ≤ 2^timeN P i*2^height n := by
  have d : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  rcases i with ⟨j,b⟩
  cases b
  · exact ForestCoreSlope.left a d j
  exact ForestCoreSlope.right a d j
theorem factor (P : Pair n) (i j : Arm n) :
    (3^min (oddN P i) (oddN P j)*2^min (timeN P i) (timeN P j))*modulus P i j =
    3^oddN P i*2^timeN P j := by
  rw [formula,mul_mul_mul_comm,←pow_add,←pow_add]
  congr 2 <;> omega
theorem reciprocal (a : 2^128≤n) (p : real P) (i j : Arm n) :
    modulus P j i * 2^level P j ≤ modulus P i j * 2^(level P i+3) := by
  apply Nat.le_of_mul_le_mul_left (c:=3^min (oddN P i) (oddN P j)*2^min (timeN P i) (timeN P j)) _ (by positivity)
  rw [←mul_assoc,←mul_assoc (3^_*2^_) (modulus P i j),factor P i j,
    min_comm (oddN P i),min_comm (timeN P i),factor P j i,pow_add]
  have z := Nat.mul_le_mul (slope a p i).1 (slope a p j).2
  apply Nat.le_of_mul_le_mul_left (c:=2^height n) _ (by positivity)
  linarith only [z]
theorem directed (a : 2^128≤n) (p : real P) (h : flow P i j) :
    level P j ≤ level P i+3+bits n ∧
    modulus P j i ≤ 2^(bits n+3+(level P i-level P j)) := by
  have t := (reciprocal a p i j).trans (Nat.mul_le_mul_right _ (bound h))
  rw [←pow_add] at t
  have u : 0<modulus P j i := by rw [formula];positivity
  have v := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.le_mul_of_pos_left _ u).trans t)
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (level P j))
  rw [←pow_add]
  exact t.trans (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms directed
end
end GuardLinkFlowSlope

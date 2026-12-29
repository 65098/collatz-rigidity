-- Lean 4.30.0-rc2, bridge ForestJumpUniform.
import ForestJumpUniform
import IslandPortRatioSpanCap
namespace IslandPortRatioJumpDiv
open ForestPoolPairs GuardLinkJumpSafe GuardLinkJump ForestJumpRatio StripTriStamp
open IslandPortRatioRelay GuardDualSlope
noncomputable section
variable {n : ℕ} {P : Pair n} {x y : ℕ} {b : Bool}
def align (s t : Slot) := ∃ u v : ℤ,0<u ∧ 0<v ∧ ratio s t u v ∧ v*t.Y=u*s.Y
theorem cross {j l : Col n} (h : align (slot P x y j b) (slot P x y l b)) :
    (3:ℤ)^odd P l b * 2^clock P j b * (slot P x y j b).Y =
    (3:ℤ)^odd P j b * 2^clock P l b * (slot P x y l b).Y := by
  have A (i : Col n) : (slot P x y i b).A=(3:ℤ)^odd P i b := by
    cases b <;> change ((3^_:ℕ):ℤ)=(3:ℤ)^_ <;> push_cast <;> rfl
  have M (i : Col n) : (slot P x y i b).M=(2:ℤ)^clock P i b := by
    cases b <;> change ((2^_:ℕ):ℤ)=(2:ℤ)^_ <;> push_cast <;> rfl
  obtain ⟨u,v,_,V,r,e⟩ := h
  unfold ratio at r
  rw [A,A,M,M] at r
  apply mul_left_cancel₀ V.ne'
  linear_combination (slot P x y j b).Y*r - (3:ℤ)^odd P j b * 2^clock P l b * e

theorem strip {a c : ℕ} {w z : ℤ} (p : 0<w) (h : w^a ∣ w^c*z) :
    w^(a-c) ∣ z := by
  by_cases u : a≤c
  · simp [Nat.sub_eq_zero_of_le u]
  rw [←Nat.add_sub_of_le (le_of_not_ge u),pow_add] at h
  exact (mul_dvd_mul_iff_left (by positivity : w^c≠0)).mp h
theorem divide {j l r : Col n} {g : ℕ}
    (h : align (slot P x y j b) (slot P x y l b))
    (q : align (slot P x y j b) (slot P x y r b))
    (s : (2:ℤ)^g ∣ (slot P x y l b).Y) :
    (2:ℤ)^(clock P l b+g-clock P j b)*3^(odd P j b-odd P r b) ∣ (slot P x y j b).Y := by
  have c : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  apply c.pow.mul_dvd
  · apply strip (by decide : (0:ℤ)<2)
    apply c.pow.dvd_of_dvd_mul_left (y:=(3:ℤ)^odd P l b)
    rw [←mul_assoc,cross h,mul_assoc,pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ s) _
  apply strip (by decide : (0:ℤ)<3)
  apply c.symm.pow.dvd_of_dvd_mul_left (y:=(2:ℤ)^clock P j b)
  rw [←mul_assoc,mul_comm ((2:ℤ)^_),cross q]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
#print axioms divide
end
end IslandPortRatioJumpDiv

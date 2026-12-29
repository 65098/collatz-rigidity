-- Lean 4.30.0-rc2. A large family solving the relaxed integer equations simultaneously.
import GuardLinkFlowCommon
namespace GuardLinkFlowSlack
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open GuardLinkFlowSlope GuardLinkFlowBox IslandPortRatioPalette
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
def mode (P : Pair n) (i : Arm n) (D t : ℕ) (j : Arm n) :=
  radix n*(D/modulus P i j)*modulus P j i*t
theorem identity (P : Pair n) (i j : Arm n) {D : ℕ} (g : modulus P i j ∣ D) (t : ℕ) :
    modulus P i j*mode P i D t j = modulus P j i*(radix n*D*t) := by
  unfold mode
  calc
    _ = modulus P j i*(radix n*(modulus P i j*(D/modulus P i j))*t) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' g]
theorem compatible (P : Pair n) (i j z : Arm n) {D : ℕ} (g : modulus P i j ∣ D)
    (h : modulus P i z ∣ D) (t : ℕ) :
    modulus P j z*mode P i D t z = modulus P z j*mode P i D t j := by
  have raw (j : Arm n) (q : modulus P i j ∣ D) :
      (3^oddN P i*2^timeN P j)*mode P i D t j =
        (3^oddN P j*2^timeN P i)*(radix n*D*t) := by
    rw [←factor P i j,←factor P j i,min_comm (oddN P j),min_comm (timeN P j),
      mul_assoc,mul_assoc _ (modulus P j i),identity P i j q]
  have e : (3^oddN P j*2^timeN P z)*mode P i D t z =
      (3^oddN P z*2^timeN P j)*mode P i D t j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a:=3) (n:=oddN P i) (by decide))
    linear_combination (3^oddN P j)*(raw z h) - (3^oddN P z)*(raw j g)
  rw [←factor P j z,←factor P z j,min_comm (oddN P z),min_comm (timeN P z),
      mul_assoc,mul_assoc _ (modulus P z j)] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

theorem family (a : 2^128≤n) (p : real P) (i : Arm n) (k : ℕ) :
    ∃ F : ℕ → Arm n → ℕ, Function.Injective (fun t => F t i) ∧
    (∀ t j, radix n ∣ F t j) ∧
    (∀ t j, flow P i j → ∀ z, flow P i z →
      modulus P j z*F t z = modulus P z j*F t j) ∧
    ∀ t<2^(height n-k-radius n),∀ j, flow P i j → F t j ≤ 2^(height n-k) := by
  obtain ⟨D,d,b,g⟩ := GuardLinkFlowCommon.common P i
  refine ⟨mode P i D,?_,?_,fun t j h z q => compatible P i j z (g j h) (g z q) t,?_⟩
  · intro x y e
    have r : 0<radix n := Nat.two_pow_pos _
    simp only [mode,formula,Nat.sub_self,pow_zero,mul_one,Nat.div_one] at e
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  · intro t j
    unfold mode
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  intro t T j h
  by_cases s : height n-k<radius n
  · rw [Nat.sub_eq_zero_of_le s.le,pow_zero] at T
    simp [mode,show t=0 by omega]
  have z := reciprocal a p i j
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have e : level P i≤(n+2)^6 := (ok.2 i.1).1.2
  have f : (n+1)^6+1≤level P j := (ok.2 j.1).1.1
  have q : 0<modulus P i j := by rw [formula];positivity
  apply Nat.le_of_mul_le_mul_left _ q
  rw [identity P i j (g j h)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (level P j))
  rw [mul_right_comm]
  apply le_trans (Nat.mul_le_mul z (Nat.mul_le_mul b T.le))
  rw [mul_assoc,←pow_add,←pow_add,mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold radius at *;omega))
#print axioms family
end
end GuardLinkFlowSlack

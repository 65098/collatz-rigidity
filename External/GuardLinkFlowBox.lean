-- Lean 4.30.0-rc2. All vertices reachable from a fixed label lie in a single admissible box.
import GuardLinkFlowSlope
namespace GuardLinkFlowBox
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietDen GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost IslandPortRatioPalette
open GuardDualTable GuardLinkFlowSlope
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
def radius (n : ℕ) := bits n+3+((n+2)^6-(n+1)^6)
theorem scale (a : 2^128≤n) : 3*(2*radius n)≤height n/20000 := by
  have h := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at h
  have r : bits n ≤ n*(2*(n+1)) := Nat.mul_le_mul_right _ (by omega)
  have L : 100000000≤n := by omega
  apply Nat.le_div_iff_mul_le (by decide : 0<20000) |>.mpr
  unfold height
  apply Nat.le_div_iff_mul_le (by decide : 0<10) |>.mpr
  apply le_trans (b:=3*(2*(n*(2*(n+1))+3+((n+2)^6-(n+1)^6)))*20000*10)
  · unfold radius;omega
  clear a h r
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le L
  ring_nf
  omega
theorem both (a : 2^128≤n) (p : real P) (h : flow P i j) :
    modulus P i j ≤ 2^radius n ∧ modulus P j i ≤ 2^radius n := by
  have d : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have e : level P i≤(n+2)^6 := (d.2 i.1).1.2
  have f : (n+1)^6+1≤level P j := (d.2 j.1).1.1
  exact ⟨(bound h).trans (Nat.pow_le_pow_right (by decide) (by unfold radius;omega)),
    (directed a p h).2.trans (Nat.pow_le_pow_right (by decide) (by unfold radius;omega))⟩
theorem box (a : 2^128≤n) (p : real P) (h : flow P i j) :
    Box P (oddN P i-radius n) (timeN P i-radius n) (2*radius n) j := by
  have t {i j : Arm n} (e : modulus P i j≤2^radius n) :
      timeN P j≤timeN P i+radius n ∧ oddN P i≤oddN P j+radius n := by
    rw [formula] at e
    have u : 2^(timeN P j-timeN P i)≤2^radius n :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans e
    have v : 2^(oddN P i-oddN P j)≤2^radius n :=
      (Nat.pow_le_pow_left (by decide : 2≤3) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans e)
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
    omega
  have := t (both a p h).1
  have := t (both a p h).2
  unfold Box;omega
theorem single (a : 2^128≤n) (p : real P) (i : Arm n) :
    ∃ O T w,3*w≤height n/20000 ∧ ∀ j,flow P i j → Box P O T w j :=
  ⟨_,_,_,scale a,fun _ h => box a p h⟩
#print axioms single
end
end GuardLinkFlowBox

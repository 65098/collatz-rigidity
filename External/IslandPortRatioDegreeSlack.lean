-- Lean 4.30.0-rc2. Numerical obstruction for ForestJumpDegree.degree, mixed arms allowed.
import ForestJumpDegree
import IslandPortRatioJumpSlack
namespace IslandPortRatioDegreeSlack
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox ForestJumpMixed StripTriStamp
open IslandPortRatioFinePack IslandPortRatioPalette IslandPortRatioPoolWord StripGateClock
open GuardDualTable
noncomputable section
variable {n d k R L m O T w : ℕ} {P : Pair n} {i j z : Arm n}
theorem feeBound (b : Box P O T w i) (s : Box P O T w j) (t : Box P O T w z) :
    fee P i j z ≤ 2^(gap ((n+2)^6)+2+3*w) := by
  unfold fee radix
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 3≤2^2 by decide) _))
  rw [←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Box at *
  omega
theorem cost (a : 2^128≤n) (p : real P)
    (u : (n+1)^6+L≤(row P).h i.1) (q : 1≤m)
    (h : (d+2-L)*m+R+(k-L)<budget n m) :
    R+35*height n/1000+m*IslandPortRatioFine.step n+(d+2-L)*(m-1)+
      (gap ((n+2)^6)+2+d)≤height n-k := by
  have ok : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have v := (ok.2 i.1).1.2
  obtain ⟨H,B⟩ := IslandPortRatioFine.room a
  unfold bits cut at B
  have hh : height n≤(n+1)^6 := Nat.div_le_self _ _
  have b := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at b
  have N : 100000*n≤height n := by
    unfold height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 100000≤n := by omega
    clear * - l
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have split : (d+2-L)*(m-1)+(d+2-L)=(d+2-L)*m := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel q]
  unfold budget IslandPortRatioFinePack.large at h
  omega
theorem slack (a : 2^128≤n) (p : real P)
    (u : (n+1)^6+L≤(row P).h i.1) (q : 1≤m)
    (h : (d+2-L)*m+R+(k-L)<budget n m) (l : 3*w≤d)
    (b : Box P O T w i) (s : Box P O T w j) (t : Box P O T w z) :
    2^(R+35*height n/1000+m*IslandPortRatioFine.step n+(d+2-L)*(m-1)+(d-3*w))
      ≤ 2^(height n-k)/fee P i j z := by
  apply (Nat.le_div_iff_mul_le (show 0<fee P i j z by unfold fee radix;positivity)).mpr
  apply le_trans (Nat.mul_le_mul_left _ (feeBound b s t))
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := cost a p u q h
  omega
#print axioms slack
end
end IslandPortRatioDegreeSlack

-- Lean 4.30.0-rc2. Two obstructions for the current numerical exponents.
import IslandPortRatioJumpFamily
namespace IslandPortRatioJumpSlack
open ForestGateFamily ForestPoolPairs ForestJumpRatio IslandPortRatioJumpRadius
open StripPreSpan StripGateClock IslandPortRatioRelay IslandPortRatioPalette
open IslandPortRatioFinePack IslandPortRatioPoolWord IslandPortRatioSpanCap GuardDualTable
noncomputable section
variable {n : ℕ} {P : Pair n}
theorem cheap (a : 2^128≤n) {j l r : Col n} {b : Bool}
    (h : clock P l b≤clock P j b+height n/20000/3)
    (q : odd P j b≤odd P r b+height n/20000/3) :
    2^(height n/250)*price P j l r b≤tol n := by
  have u := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at u
  have v : 100000*n≤height n := by
    unfold height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 100000≤n := by omega
    clear a h q u
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  unfold IslandPortRatioJumpRadius.price
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show 3≤2^2 by decide) _)))
  rw [←pow_mul,←pow_add,←pow_add,tol,g]
  apply Nat.pow_le_pow_right (by decide)
  omega
theorem roomLeft (a : 2^128≤n) (p : real P) (l j : Col n) {L k R m : ℕ}
    (u : (n+1)^6+L≤(row P).h l) (z : R+(k-L)<budget n m) :
    2^(R+3*height n/100) ≤ width P l j k/tol n := by
  rw [Nat.le_div_iff_mul_le (show 0<tol n from Nat.two_pow_pos _),tol,←pow_add]
  unfold IslandPortRatioSpanCap.width
  apply le_trans _ (show 2^((row P).h l+(height n-k+1)-(row P).h j)≤
    16*2^((row P).h l+(height n-k+1)-(row P).h j)+2 by omega)
  apply Nat.pow_le_pow_right (by decide)
  have ok : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have v := (ok.2 j).1.2
  obtain ⟨H,B⟩ := IslandPortRatioFine.room a
  unfold bits cut at B
  have hh : height n≤(n+1)^6 := Nat.div_le_self _ _
  unfold budget IslandPortRatioFinePack.large at z
  unfold g
  omega
#print axioms cheap
#print axioms roomLeft
end
end IslandPortRatioJumpSlack

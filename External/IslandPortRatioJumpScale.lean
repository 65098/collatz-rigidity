-- Lean 4.30.0-rc2. At every admissible mixed-arm box, model all pair differences.
import IslandPortRatioJumpModel
namespace IslandPortRatioJumpScale
open GuardLinkJump GuardLinkJumpBox ForestGateFamily ForestPoolPairs IslandPortRatioJumpModel
open IslandPortRatioPoolWord StripTriStamp StripPreSpan IslandPortRatioFinePack
noncomputable section
variable {n d k R L m O T w : ℕ} {P : Pair n}
theorem allPairs (a : 2^128≤n) (p : real P)
    (u : ∀ j,(n+1)^6+L≤(row P).h j) (q : 1≤m)
    (h : (d+2-L)*m+R+(k-L)<budget n m) (l : 3*w≤d)
    {i : Arm n} (b : Box P O T w i)
    {x y : ℤ} (X : x≤2^(R+height n/20)) (Y : 0≤y) (e : y<x) :
    let s := model P O T w i (x-y)
    let v := (center n O T w+1)*(x-y)
    let r := (center n O T w-1)*(x-y)
    up s v r ∧ tight s v r (2^d) (radix n) ∧ (tol n:ℤ)≤s.Y ∧ s.Y≤2^(height n-k) := by
  have A := IslandPortRatioDegreeSlack.cost (i:=i) a p (u i.1) q h
  have H := (IslandPortRatioFine.room a).1
  have j0 := Nat.mul_le_mul_right (IslandPortRatioFine.step n) q
  unfold IslandPortRatioFine.step at j0 A
  have c : 2*height n≤cut n := by unfold cut height;omega
  exact realize (R:=R+height n/20) a p (by omega) (by unfold g;omega) b
    (sub_pos.mpr e) (by omega)
#print axioms allPairs
end
end IslandPortRatioJumpScale

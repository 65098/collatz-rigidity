-- Lean 4.30.0-rc2. Mixed valuation from two other jumping columns.
import IslandPortRatioJumpDiv
namespace IslandPortRatioJumpRadius
open ForestPoolPairs GuardLinkJumpSafe GuardLinkJump ForestJumpRatio StripTriStamp
open IslandPortRatioRelay GuardDualSlope IslandPortRatioJumpDiv IslandPortRatioPalette
open StripGateClock StripGatePixel StripBucketJoint StripPoolSample StripPoolBlind ForestGateFamily GuardLinkPoolPhase StripGateBridge
open IslandPortRatioPoolWord IslandPortRatioFineJoint StripFuzzySpan
noncomputable section
variable {n k : ℕ} {P : Pair n} {x y : ℕ} {b : Bool}
def price (P : Pair n) (j l r : Col n) (b : Bool) :=
  2^(clock P l b+(gap ((n+2)^6)+2)-clock P j b)*3^(odd P j b-odd P r b)
theorem multiple {j l r : Col n} (p : real P) (s : x∈rows P) (t : y∈rows P)
    (h : align (slot P x y j b) (slot P x y l b))
    (q : align (slot P x y j b) (slot P x y r b)) :
    (price P j l r b:ℤ) ∣ (slot P x y j b).Y := by
  unfold price
  push_cast
  apply divide h q
  have H := congrArg Prod.snd ((info p t l).2.trans (info p s l).2.symm)
  have w : Nat.ModEq (radix n) (value P l b y) (value P l b x) := by
    cases b
    · exact congrArg (fun v : Tag => v.2.2.1) H
    exact congrArg (fun v : Tag => v.2.2.2) H
  have a := Nat.modEq_iff_dvd.mp w
  unfold radix at a
  push_cast at a
  exact a

theorem bound {f : ℕ → Sample n} {E W : Finset ℕ}
    {i X Y : ℕ} {j l r : Col n} (e : i∈E) (p : real (F f i))
    (c : Complex f E W k) (u : X∈W) (v : Y∈W) (ne : X≠Y)
    (s : x∈rows (F f i)) (t : y∈rows (F f i))
    (a : word (atRow (F f i) x)=X) (z : word (atRow (F f i) y)=Y)
    (h : align (slot (F f i) x y j b) (slot (F f i) x y l b))
    (q : align (slot (F f i) x y j b) (slot (F f i) x y r b)) :
    price (F f i) j l r b ≤ 2^(height n-k) := by
  have m := multiple p s t h q
  have A := c X u Y v ne i e i e x s y t a z j b
  have D := (c Y v X u ne.symm i e i e y t x s z a j b).2
  have w := (A.1 j b).1
  unfold Apart Around at w
  have U := A.2
  change _ ∣ (out (atRow (F f i) x) j b:ℤ)-out (atRow (F f i) y) j b at m
  have L : (price (F f i) j l r b:ℤ) ≤ |(out (atRow (F f i) x) j b:ℤ)-out (atRow (F f i) y) j b| := Int.le_of_dvd (abs_pos.mpr (show (out (atRow (F f i) x) j b:ℤ)-out (atRow (F f i) y) j b≠0 by omega)) (by rcases abs_choice ((out (atRow (F f i) x) j b:ℤ)-out (atRow (F f i) y) j b) with g|g <;> rw [g] <;> first | exact m | exact dvd_neg.mpr m)
  rw [le_abs] at L
  omega
#print axioms bound
end
end IslandPortRatioJumpRadius

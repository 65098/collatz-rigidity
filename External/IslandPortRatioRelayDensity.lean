-- Lean 4.30.0-rc2. Inverse polynomial density at every sufficiently low gate.
import IslandPortRatioRelayMass
namespace IslandPortRatioRelayDensity
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayFiber IslandPortRatioRelayChain IslandPortRatioDirectPack
open StripFuzzySpan IslandPortRatioGroupPrice IslandPortRatioDirectCost
noncomputable section
variable {n b : ℕ} {V : Finset ℕ} {X Y T : ℕ → ℕ}
def loss (n : ℕ) := 128*steps (height n)^3*((n+1)*2)*bill n
theorem density (a : 2^128≤n) (h : (sizeN n-V.card)*factor n<sizeN n)
    (l : b≤79*height n/100) (p : 0<b)
    (s : ∀ i∈V,X i∈shell n) (d : ∀ i∈V,∀ j∈V,i≠j → ¬Around (X i) (X j) (tol n))
    (r : ∀ i∈V,T i≤5*height n ∧ Landing (2^b) (X i) (Y i) (T i)) :
    2^b < (V.image Y).card*loss n := by
  have k := (StripPoolRates.room a).1
  have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have m := (Nat.mul_le_mul_left _ f).trans_lt h
  have w := gap n
  unfold ForestTernaryCut.bits at w
  rw [pow_add,pow_succ] at w
  have z : 2^(height n-g n)<2*V.card*((n+1)*2)*bill n := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show sizeN n+1≤2*V.card by omega)))
    omega
  have v := IslandPortRatioRelayMass.mass (by unfold g;omega : b+g n≤height n) p s d r
  have e : 2^(height n-g n)*tol n*128=2^b*2*2^(height n+3-b) := by
    unfold tol
    rw [show 128=2^7 by decide,←pow_add,←pow_add,←pow_succ,←pow_add]
    congr 1;unfold g;omega
  have c := Nat.mul_lt_mul_of_pos_right z (by unfold tol;positivity : 0<tol n)
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(height n+3-b))
  unfold loss
  linarith only [e,c,Nat.mul_le_mul_right (((n+1)*2)*bill n) v]
#print axioms density
end
end IslandPortRatioRelayDensity

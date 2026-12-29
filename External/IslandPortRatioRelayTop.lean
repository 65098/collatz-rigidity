-- Lean 4.30.0-rc2. A lower gate that cannot be visited by time B.
import IslandPortRatioRelayDensity
namespace IslandPortRatioRelayTop
open ForestGateFamily StripNearTest Clock24 CrossScale FloorVisits Finset
open IslandPortRatioRelayMask IslandPortRatioRelayDrop IslandPortRatioRelayChain
variable {n z b t : ℕ}
def top (n : ℕ) := 7922*height n/10000
theorem late (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z∈shell n)
    (l : b≤top n) (e : run z t≤2^b) : height n<t := by
  by_contra! h
  have g := IslandPortRatioFutureLate.rate a r h
  have d := (StripPoolRates.room a).1
  have v : 2^(84*(odds z t/53))≤3^odds z t := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c := (Nat.mul_le_mul v (mem_Ioc.mp u).1.le).trans
      ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ e))
  rw [←pow_add,←pow_add] at c
  have m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  unfold top at l;omega
theorem after (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z∈shell n)
    (w : z∉blocked n) (l : b≤top n) (p : stop n≤b) :
    ∃ t,0<t ∧ t≤4*height n ∧ Landing (2^b) (run z (height n)) (run z (height n+t)) t ∧
      clean n b (run z (height n+t)) ∧ run z (height n+t+b)≤2^(4*b/5) := by
  obtain ⟨t,T,L,c,d⟩ := every u w (by unfold top at l;omega : b≤height n) p
  have v := late a r u l L.2.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v.le
  refine ⟨j,by omega,by omega,⟨(shifted ..).symm,L.2.1,?_⟩,c,d⟩
  intro i I
  rw [←shifted];exact L.2.2 _ (by omega)
open IslandPortRatioRelayFiber IslandPortRatioDirectPack StripFuzzySpan IslandPortRatioGroupPrice
open IslandPortRatioDirectCost IslandPortRatioRelayDensity StripPreSpan
variable {V : Finset ℕ} {X Y T : ℕ → ℕ}
theorem density (a : 2^128≤n) (h : (sizeN n-V.card)*factor n<sizeN n)
    (l : b≤top n) (p : 0<b)
    (s : ∀ i∈V,X i∈shell n) (d : ∀ i∈V,∀ j∈V,i≠j → ¬Around (X i) (X j) (tol n))
    (r : ∀ i∈V,T i≤5*height n ∧ Landing (2^b) (X i) (Y i) (T i)) :
    2^b < (V.image Y).card*loss n := by
  unfold top at l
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
#print axioms after
#print axioms density
end IslandPortRatioRelayTop

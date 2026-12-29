import IslandPortRatioRelayResult
import ForestReverseResult

namespace ForestGateSpread
-- Adapted from IslandPortRatioRelayTop.density and IslandPortRatioRelayRead.spread.
open ForestGateFamily StripNearTest Clock24 CrossScale FloorVisits Finset
open IslandPortRatioRelayMask IslandPortRatioRelayDrop IslandPortRatioRelayChain
variable {n b : ℕ}
def cost (n : ℕ) := IslandPortRatioRelayDensity.loss n * Fintype.card (ForestReversePrice.Key n)

open IslandPortRatioRelayFiber IslandPortRatioDirectPack StripFuzzySpan IslandPortRatioGroupPrice
open IslandPortRatioDirectCost IslandPortRatioRelayDensity StripPreSpan
variable {V : Finset ℕ} {X Y T : ℕ → ℕ}
theorem density (a : 2^128≤n) (h : sizeN n < 2*(Fintype.card (ForestReversePrice.Key n)*V.card))
    (l : b≤IslandPortRatioRelayTop.top n) (p : 0<b)
    (s : ∀ i∈V,X i∈shell n) (d : ∀ i∈V,∀ j∈V,i≠j → ¬Around (X i) (X j) (tol n))
    (r : ∀ i∈V,T i≤5*height n ∧ Landing (2^b) (X i) (Y i) (T i)) :
    2^b < (V.image Y).card*cost n := by
  unfold IslandPortRatioRelayTop.top at l
  have k := (StripPoolRates.room a).1
  have w := gap n
  unfold ForestTernaryCut.bits at w
  rw [pow_add,pow_succ] at w
  have z : 2^(height n-g n)<2*(Fintype.card (ForestReversePrice.Key n)*V.card)*((n+1)*2)*bill n := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show sizeN n+1≤2*(Fintype.card (ForestReversePrice.Key n)*V.card) by omega)))
    omega
  have v := IslandPortRatioRelayMass.mass (by unfold g;omega : b+g n≤height n) p s d r
  have e : 2^(height n-g n)*tol n*128=2^b*2*2^(height n+3-b) := by
    unfold tol
    rw [show 128=2^7 by decide,←pow_add,←pow_add,←pow_succ,←pow_add]
    congr 1;unfold g;omega
  have c := Nat.mul_lt_mul_of_pos_right z (by unfold tol;positivity : 0<tol n)
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(height n+3-b))
  unfold cost loss
  linarith only [e,c,Nat.mul_le_mul_right (((n+1)*2)*bill n*Fintype.card (ForestReversePrice.Key n)) v]

open Classical GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid IslandPortRatioRelayRead
variable {D : ℕ → Data n}
def Spread (D : ℕ → Data n) (V : Finset ℕ) :=
  ∀ X : ℕ → ℕ,(∀ i∈V,∃ j c,out (D i) j c=X i) →
    2^(IslandPortRatioRelayTop.top n)<(V.image (fun i => endB n (X i))).card*cost n ∧
    ∀ b,stop n≤b → b≤IslandPortRatioRelayTop.top n →
      2^b<(V.image (fun i => read b (endB n (X i)))).card*cost n
theorem spread (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (s : V⊆range (sizeN n)) (h : sizeN n < 2*(Fintype.card (ForestReversePrice.Key n)*V.card)) : Spread D V := by
  intro X hx
  choose! j c e using hx
  have u i (I : i∈V) := mem_range.mp (s I)
  have sh : ∀ i∈V,X i∈shell n := by
    intro i I;rw [←e i I];exact StripPoolFour.inside a (o.1 i (u i I)).1 _ _
  have d b (p : stop n≤b) (l : b≤IslandPortRatioRelayTop.top n) :
      2^b<(V.image (fun i => read b (endB n (X i)))).card*cost n := by
    have R i (I : i∈V) := r i (u i I) (j i) (c i)
    choose! T H using fun i (I : i∈V) => follow a (z:=X i)
      (by rw [←e i I];exact (R i I).1) (sh i I) (by rw [←e i I];exact (R i I).2) l p
    apply ForestGateSpread.density a h l (by unfold stop at p;omega) sh _
      (T:=T) (fun i I => ⟨(H i I).2.1,(H i I).2.2.1⟩)
    intro i I k K ne
    rw [←e i I,←e k K];exact o.2 i (u i I) k (u k K) ne _ _ _ _
  refine ⟨?_,d⟩
  have v := IslandPortRatioRelayAfter.size a
  have m := d _ (by unfold IslandPortRatioRelayTop.top;omega) (le_refl (IslandPortRatioRelayTop.top n))
  apply lt_of_lt_of_le m
  apply Nat.mul_le_mul_right
  simpa only [image_image,Function.comp_def] using
    (card_image_le (s:=V.image (fun i => endB n (X i))) (f:=read (IslandPortRatioRelayTop.top n)))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateSpread.density, #[`IslandPortRatioRelayMass.mass,`StripPoolRates.room]),
      (`ForestGateSpread.spread, #[`ForestGateSpread.density,`IslandPortRatioRelayRead.follow,
        `IslandPortRatioRelayAfter.size,`StripPoolFour.inside])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateSpread

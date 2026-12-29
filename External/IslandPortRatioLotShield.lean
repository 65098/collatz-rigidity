-- Lean 4.30.0-rc2. A legal history policy with Shield on all selected nonpivot rows.
import StripPoolShieldCap
namespace IslandPortRatioLotShield
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolSample StripPoolPolicy StripPoolOnline ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioFinePack StripPoolShield StripPoolShieldHistory
noncomputable section
variable {n : ℕ}
def policy (n : ℕ) : Policy n := fun Q U =>
  ∀ i∈U,∀ j∈U,i≠j → ∀ l b k c, Shield n
    (out (atRow (peer Q) i) l b) (out (atRow (peer Q) j) k c)
def rule (n : ℕ) : Rule n := fun _ _ => policy n
theorem legal (a : 2^128≤n) : allowed (rule n) := by
  intro _ _ _ Q h
  have p := peerReal h
  let P := peer Q
  have u (y) (Y : y∈words P) : ∃ i∈rows P,word (atRow P i)=y := mem_image.mp Y
  choose! r R e using u
  have big : 2^large n 0 < (words P).card := by
    apply lt_of_lt_of_le _ (supply a p).2
    have d := (StripPoolRates.room a).1
    have g : 97*height n/100=large n 0+3 := by unfold large;omega
    unfold N
    rw [g,pow_add]
    have := Nat.two_pow_pos (large n 0)
    omega
  obtain ⟨W,w,t,_,c⟩ := StripPoolShieldPack.packing a (m:=0) (by decide) p r
    (fun y Y => ⟨R y Y,e y Y⟩) big (Z:=∅) (by simp)
  have b : num n≤W.card := by
    rw [t]
    unfold num
    apply Nat.pow_le_pow_right (by decide)
    have := (StripPoolRates.room a).1
    unfold budget large;omega
  obtain ⟨S,s,z⟩ := le_card_iff_exists_subset_card.mp b
  have inj : Set.InjOn r S := by
    intro i I j J eq
    rw [←e i (w (s I)),←e j (w (s J)),eq]
  refine ⟨S.image r,image_subset_iff.mpr (fun i I => R i (w (s I))),
    (card_image_of_injOn inj).trans z,?_⟩
  intro i I j J ne l b k d
  obtain ⟨x,X,rfl⟩ := mem_image.mp I
  obtain ⟨y,Y,rfl⟩ := mem_image.mp J
  exact c x (s X) y (s Y) (fun u => ne (congrArg r u)) _
    (mem_image.mpr ⟨(l,b),mem_univ _,rfl⟩) _ (mem_image.mpr ⟨(k,d),mem_univ _,rfl⟩)
#print axioms legal
end
end IslandPortRatioLotShield

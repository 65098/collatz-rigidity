-- Lean 4.30.0-rc2. Conditional on an actual real table, regardless of how it arose.
import IslandPortRatioAbsoluteBins
namespace IslandPortRatioAbsoluteRows
open ForestPoolPairs GuardLinkJumpBox GuardLinkPoolPhase IslandPortRatioPoolWord
open IslandPortRatioPalette ForestGateFamily IslandPortRatioAbsolute Finset Classical
open IslandPortRatioAbsoluteBins GuardLinkFan
noncomputable section
variable {n : ℕ} {P : Pair n}
theorem tiny (a : 2^128≤n) : cost n+8*(n+1)+4≤height n/100000 := by
  unfold cost loss
  rw [Nat.le_div_iff_mul_le (by decide : 0<100000),height,
    Nat.le_div_iff_mul_le (by decide : 0<10)]
  have h : 100000000≤n := by omega
  have t := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
  clear a
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf;omega
theorem rowsReal (a : 2^128≤n) (p : real P) (i : Arm n) :
    ∃ U⊆words P,2^(969*height n/1000)<U.card ∧ ∃ r : ℕ → ℕ,
      (∀ x∈U,r x∈rows P ∧ word (atRow P (r x))=x) ∧
      ∀ x∈U,∀ y∈U,∀ j : Arm n,
        |val P i j (r x)-val P i j (r y)|<GuardLinkQuietDen.den P i j := by
  have h : ∀ x∈words P,∃ y∈rows P,word (atRow P y)=x := fun _ X => mem_image.mp X
  choose! r s t using h
  have b : 2^cost n*2^(969*height n/1000)<(words P).card := by
    apply lt_of_lt_of_le _ (supply a p).2
    unfold N
    rw [←pow_add]
    have e := tiny a
    have l := (IslandPortRatioFine.room a).1
    have z := Nat.pow_le_pow_right (by decide : 0<2)
      (show cost n+969*height n/1000+2≤97*height n/100 by omega)
    rw [pow_add] at z
    have := Nat.two_pow_pos (cost n+969*height n/1000)
    omega
  obtain ⟨U,u,w,q⟩ := thin a p i r s b
  exact ⟨U,u,w,r,fun x X => ⟨s x (u X),t x (u X)⟩,q⟩
#print axioms rowsReal
end
end IslandPortRatioAbsoluteRows

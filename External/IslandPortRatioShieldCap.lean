-- Lean 4.30.0-rc2. Ceiling for any one-octave packing of actual suffixes.
import IslandPortRatioShieldFold
namespace IslandPortRatioShieldCap
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripNearTest
open IslandPortRatioShieldFold StripPoolPhase Finset Classical
noncomputable section
variable {n z s v i l m B : ℕ}
theorem step (b : B≤s) (w : v<2*B)
    (h : K n*(2^m*s)≤(K n+1)*(2^l*v)) : m<l+2 := by
  by_contra! d
  have r : 2^l*(4*s)≤2^m*s := by
    rw [←mul_assoc,show 4=2^2 by decide,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) d)
  have p : 0<K n := Nat.two_pow_pos _
  have t := (Nat.mul_le_mul_left _ r).trans h
  rw [mul_left_comm,mul_left_comm (K n+1)] at t
  have u := Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)
  nlinarith [Nat.mul_le_mul_right v (show K n+1≤2*K n by omega),
    Nat.mul_lt_mul_of_pos_left (show v<2*s by omega) p]
theorem cap (a : 2^128≤n) (Z : z∈shell n) (S : Finset ℕ)
    (box : ∀ s∈S,B≤s ∧ s<2*B)
    (h : ∀ s∈S,∃ i l,Slot n z s i l)
    (d : ∀ s∈S,∀ v∈S,s≠v → ¬Close (K n) s v) :
    S.card≤(depth n+M n+1)*2 := by
  choose! i l t using h
  let F := fun s => (i s,l s%2)
  have c : S.card≤((range (depth n+M n+1)) ×ˢ range 2).card := by
    apply card_le_card_of_injOn F
    · intro s X
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound (t s X))),
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    intro s X v Y e
    obtain ⟨r,p⟩ := Prod.mk.inj e
    have u := t v Y
    rw [←r] at u
    have k := IslandPortRatioShieldFold.fold a Z (t s X) u
    have b := step (box s X).1 (box v Y).2 k.1
    have w := step (box v Y).1 (box s X).2 k.2
    rw [show l s=l v by omega] at k
    by_contra ne
    exact d s X v Y ne (StripPoolScale.cancel (Nat.two_pow_pos _) k)
  simpa using c
#print axioms cap
end
end IslandPortRatioShieldCap

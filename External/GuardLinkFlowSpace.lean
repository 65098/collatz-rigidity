-- Lean 4.30.0-rc2. Packing formal integer outputs. No assertion that these are orbits.
import GuardLinkFlowSlack
namespace GuardLinkFlowSpace
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open GuardLinkFlowSlope GuardLinkFlowBox IslandPortRatioPalette GuardLinkFlowSlack
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
def block (n : ℕ) := 2^(height n-(StripPreSpan.g n+4))
theorem size (a : 2^128≤n) :
    98*height n/100≤height n-(StripPreSpan.g n+4)-radius n-StripPreSpan.g n ∧
    StripPreSpan.tol n ≤ block n ∧ radix n ≤ block n ∧
    (2*(n+1)*4+3)*block n<2^(height n-1) := by
  have s := scale a
  have h := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at h
  have l : 1000000*(n+1)≤height n := by
    unfold height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have z : 10000000≤n := by omega
    clear a h s
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le z
    ring_nf
    omega
  unfold block StripPreSpan.tol StripPreSpan.g radix
  refine ⟨by omega,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  have v : 2*(n+1)*4+3<2^(height n/200) :=
    lt_of_lt_of_le (by omega : 2*(n+1)*4+3<height n/200) (Nat.lt_two_pow_self).le
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right v (Nat.two_pow_pos _))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem spaced (a : 2^128≤n) (p : real P) (i : Arm n) :
    ∃ G : ℕ → Arm n → ℕ, (∀ t j,radix n ∣ G t j) ∧
    (∀ t j, flow P i j → ∀ z,flow P i z → modulus P j z*G t z=modulus P z j*G t j) ∧
    (∀ t<2^(98*height n/100),∀ j,flow P i j → G t j≤block n) ∧
    ∀ t u : ℕ,t≠u → ∀ j,flow P i j → G t j+StripPreSpan.tol n≤G u j ∨
      G u j+StripPreSpan.tol n≤G t j := by
  obtain ⟨F,I,d,g,b⟩ := family a p i (StripPreSpan.g n+4+StripPreSpan.g n)
  let L := StripPreSpan.tol n
  have v : 0<L := Nat.two_pow_pos _
  have z := (size a).1
  refine ⟨fun t j => F t j*L,fun t j => dvd_mul_of_dvd_left (d t j) _,?_,?_,?_⟩
  · intro t j h m H
    rw [←mul_assoc,←mul_assoc,g t j h m H]
  · intro t T j H
    have s := Nat.mul_le_mul (b t (T.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) j H)
      (le_refl L)
    apply s.trans
    unfold L StripPreSpan.tol block
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have w := scale a
    have e : 1000≤height n := by
      unfold height
      rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
      exact (by omega : 1000*10≤n+1).trans (Nat.le_self_pow (by decide : 6≠0) _)
    omega
  intro t u T j H
  have ne : F t j ≠ F u j := by
    intro e
    have q := g t i (.refl) j H
    rw [e,g u i (.refl) j H] at q
    exact T (I (Nat.eq_of_mul_eq_mul_left (by rw [formula];positivity) q.symm))
  rcases ne.lt_or_gt with l|l
  · left; simpa [Nat.succ_mul,L] using Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr l)
  right; simpa [Nat.succ_mul,L] using Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr l)
end
#print axioms spaced
end GuardLinkFlowSpace

-- Lean 4.30.0-rc2. Packing formal integer outputs. No assertion that these are orbits.
import GuardLinkFlowSpace
namespace GuardLinkFlowPack
open GuardLinkFlowSpace
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open GuardLinkFlowSlope GuardLinkFlowBox IslandPortRatioPalette GuardLinkFlowSlack
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
def idx (j : Arm n) := 2*j.1.val + if j.2 then 1 else 0
theorem inj : Function.Injective (idx (n:=n)) := by
  rintro ⟨j,b⟩ ⟨z,c⟩ h
  cases b <;> cases c <;> simp [idx] at * <;> first | exact Fin.ext (by omega) | omega

theorem pack (a : 2^128≤n) (p : real P) (i : Arm n) (tags : Arm n → ℕ) :
    ∃ Y : ℕ → Arm n → ℕ,
      (∀ t<2^(98*height n/100),∀ j,flow P i j →
        2^(height n-1)≤Y t j ∧ Y t j<2^height n ∧ Y t j%radix n=tags j%radix n) ∧
      (∀ t u j z,flow P i j → flow P i z →
        modulus P j z*Y t z+modulus P z j*Y u j=modulus P z j*Y t j+modulus P j z*Y u z) ∧
      ∀ t<2^(98*height n/100),∀ u<2^(98*height n/100),∀ j z,flow P i j → flow P i z →
        (t≠u ∨ j≠z) → Y t j+StripPreSpan.tol n≤Y u z ∨ Y u z+StripPreSpan.tol n≤Y t j := by
  obtain ⟨G,d,h,b,s⟩ := spaced a p i
  obtain ⟨_,l,w,e⟩ := GuardLinkFlowSpace.size a
  have pos : 0<radix n := Nat.two_pow_pos _
  have z : 1≤height n := by
    unfold height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    exact (by omega : 1*10≤n+1).trans (Nat.le_self_pow (by decide : 6≠0) _)
  let base := 2^(height n-1)
  have hi : 2^height n=base*2 := by unfold base;rw [←pow_succ,Nat.sub_add_cancel z]
  have div : radix n ∣ base := by
    have r := w.trans (le_trans (Nat.le_mul_of_pos_left _ (by omega)) e.le)
    unfold radix at r ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r)
  have db : radix n ∣ block n := by
    unfold radix block at w ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w)
  let C := fun j : Arm n => base+idx j*4*block n
  let Y := fun t j => C j+G t j+tags j%radix n
  refine ⟨Y,?_,?_,?_⟩
  · intro t T j J
    have v : idx j≤2*(n+1) := by
      have r : j.1.val<n+1 := j.1.isLt
      unfold idx;split <;> omega
    have step := Nat.mul_le_mul_right (block n) (Nat.mul_le_mul_right 4 v)
    rw [add_mul] at e
    change _ < base at e
    have := b t T j J
    have := Nat.mod_lt (tags j) pos
    unfold Y C
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_add (dvd_add div (dvd_mul_of_dvd_right db _)) (d t j))]
    simp
  · intro t u j q J Q
    unfold Y
    linarith only [h t j J q Q,h u j J q Q]
  intro t T u U j q J Q ne
  have sep {j q : Arm n} (t u : ℕ) (T : t<2^(98*height n/100)) (J : flow P i j)
      (l0 : idx j < idx q) : Y t j+StripPreSpan.tol n≤Y u q := by
    have y := Nat.mul_le_mul_right (block n) (by omega : idx j*4+4 ≤ idx q*4)
    rw [add_mul] at y
    have := Nat.mod_lt (tags j) pos
    have := b t T j J
    unfold Y C
    omega
  rcases lt_trichotomy (idx j) (idx q) with v|v|v
  · exact Or.inl (sep t u T J v)
  · obtain rfl := inj v
    have := s t u (ne.resolve_right (by simp)) j J
    unfold Y;omega
  exact Or.inr (sep u t U Q v)
#print axioms pack
end
end GuardLinkFlowPack

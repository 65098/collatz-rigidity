-- Lean 4.30.0-rc2. One simultaneous translation, retaining all requested residues.
import GuardLinkFlowInside
import IslandPortRatioFinePack
namespace GuardLinkFlowTranslate
open GuardLinkFlowInside GuardLinkFlowPack
open GuardLinkFlowSpace
open GuardLinkFlowAvoid
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open IslandPortRatioPalette IslandPortRatioLotMask StripPoolAfter StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n : ℕ} {P : Pair n}
def labels (P : Pair n) (i : Arm n) := univ.filter fun j => flow P i j
theorem translated (a : 2^128≤n) (p : real P) (i : Arm n) (tags : Arm n → ℕ) :
    ∃ Y : ℕ → Arm n → ℕ,
      (∀ t<big n,∀ j∈labels P i,Y t j∈shell n ∧ Y t j<2^height n ∧ Y t j%radix n=tags j%radix n) ∧
      (∀ t u j z,j∈labels P i → z∈labels P i →
        modulus P j z*Y t z+modulus P z j*Y u j=modulus P z j*Y t j+modulus P j z*Y u z) ∧
      (∀ t<big n,∀ j∈labels P i,∀ z∈labels P i,j≠z → Strong n (Y t j) (Y t z)) ∧
      ∀ t<big n,∀ u<big n,∀ j∈labels P i,∀ z∈labels P i,Y t j=Y u z → t=u := by
  obtain ⟨G,d,h,b,s⟩ := spaced a p i
  obtain ⟨_,l,w,e⟩ := GuardLinkFlowSpace.size a
  have pos : 0<radix n := Nat.two_pow_pos _
  have z : 1≤height n := by have := high a;omega
  let base := 2^(height n-1)
  have hi : 2^height n=base*2 := by unfold base;rw [←pow_succ,Nat.sub_add_cancel z]
  have div : radix n ∣ base := by
    have r := w.trans (le_trans (Nat.le_mul_of_pos_left _ (by omega)) e.le)
    unfold radix at r ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r)
  have db : radix n ∣ block n := by
    unfold radix block at w ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w)
  let C := fun (j : Arm n) (o : ℕ) => base+idx j*4*block n+(o+1)*radix n
  let V := fun j t o => C j o+G t j+tags j%radix n
  have inj0 (j t) : Function.Injective (V j t) := by
    intro o v eq
    unfold V C at eq
    have := Nat.eq_of_mul_eq_mul_right pos (show (o+1)*radix n=(v+1)*radix n by omega)
    omega
  have lim (j) (J : j∈labels P i) (t) (T : t<big n) (o) (O : o<choices n) :
      base+idx j*4*block n < V j t o ∧ V j t o ≤ base+idx j*4*block n+3*block n := by
    have : (o+1)*radix n ≤ block n := (Nat.mul_le_mul_right (radix n) O).trans (space a).1
    have := Nat.mod_lt (tags j) pos
    have := b t T j (mem_filter.mp J).2
    have : 0<(o+1)*radix n := Nat.mul_pos (Nat.succ_pos o) pos
    unfold V C;omega
  have bound (j) (J : j∈labels P i) (t) (T : t<big n) (o) (O : o<choices n) :
      V j t o∈shell n ∧ V j t o<2^height n := by
    have v : idx j≤2*(n+1) := by
      have r : j.1.val<n+1 := j.1.isLt
      unfold idx;split <;> omega
    have := Nat.mul_le_mul_right (block n) (Nat.mul_le_mul_right 4 v)
    rw [add_mul] at e
    have := lim j J t T o O
    rw [StripNearTest.shell,mem_Ioc]
    unfold base at *;omega
  obtain ⟨f,F,H⟩ := inside a (labels P i) V inj0 (fun j J t T o O => (bound j J t T o O).1)
  refine ⟨fun t j => V j t (f j),?_,?_,H,?_⟩
  · intro t T j J
    have r := bound j J t T _ (F j J)
    refine ⟨r.1,r.2,?_⟩
    unfold V C
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_add (dvd_add (dvd_add div (dvd_mul_of_dvd_right db _))
      (dvd_mul_left _ _)) (d t j))]
    simp
  · intro t u j q J Q
    unfold V
    linarith only [h t j (mem_filter.mp J).2 q (mem_filter.mp Q).2,
      h u j (mem_filter.mp J).2 q (mem_filter.mp Q).2]
  intro t T u U j J q Q eq
  change V j t (f j)=V q u (f q) at eq
  have p0 := lim j J t T _ (F j J)
  have p1 := lim q Q u U _ (F q Q)
  have sep {j q : Arm n} (v : idx j < idx q) : idx j*4*block n+4*block n ≤ idx q*4*block n := by
    rw [←add_mul];exact Nat.mul_le_mul_right _ (by omega)
  rcases lt_trichotomy (idx j) (idx q) with v|v|v
  · have := sep v;omega
  · obtain rfl := GuardLinkFlowPack.inj v
    by_contra ne
    have := s t u ne j (mem_filter.mp J).2
    have p2 : 0<tol n := Nat.two_pow_pos _
    unfold V at eq;omega
  have := sep v;omega
#print axioms translated
end
end GuardLinkFlowTranslate

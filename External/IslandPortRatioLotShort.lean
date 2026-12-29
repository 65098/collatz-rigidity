-- Lean 4.30.0-rc2. Adapt ForestWindowFloor to the union of protected history rows.
import IslandPortRatioLotSpread
namespace IslandPortRatioLotShort
open GuardDualTable ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolSample StripPoolPolicy StripPoolOnline StripPoolShieldHistory
open IslandPortRatioLotDual StripNearTest StripPreSpan IslandPortRatioLotShield
open FloorVisits Clock24 StripPoolQuadratic StripPoolWindows
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
open StripPoolLong StripPoolLoss GuardLinkTopWindow
theorem cheapOf {n x t z : ℕ} (a : 2^128≤n) (L : Landing (2^height n) x z t)
    (u : 2*odds x t≤pad n) : cheap n x t := by
  let k := GuardLinkTopWindow.K n
  have pos : 0<k := Nat.two_pow_pos _
  have b : (4*k+1)*odds x t≤3*2^height n+1 := by
    rw [←(scales a).1]
    change _≤3*(k*pad n)+1
    nlinarith [Nat.mul_le_mul_left k u,Nat.mul_le_mul_right (odds x t) pos]
  have c : ((↑(4*k:ℕ):ℝ)+1)*odds x t≤3*(2:ℝ)^height n+1 := by exact_mod_cast b
  have h := StripPoolLoss.budget L
  unfold cheap
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<3*(2:ℝ)^height n+1)
  change _*((↑(4*k:ℕ)+1)*toll x t)≤_
  rw [mul_left_comm,mul_one]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans c
theorem short {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
    (a : 2^128≤n) (h : Bundle f S D)
    (X Z T P J F : ℕ → ℕ) (U : Finset ℕ)
    (r : ∀ i∈S,∃ j b,out (D i) j b=Z i)
    (L : ∀ i∈S,Landing (2^height n) (X i) (Z i) (T i))
    (q : ∀ i∈S,2*odds (X i) (T i)≤pad n)
    (d : ∀ i∈S,F i∈U) (w : ∀ v∈U,Aligned n (cell S F v) X T P J) :
    count n*num n≤U.card := by
  rw [←h.1]
  apply card_le_card_of_injOn F d
  intro i I k A e
  by_contra ne
  obtain ⟨j,b,t⟩ := r i I
  obtain ⟨l,c,y⟩ := r k A
  have s := h.2.2 i I k A ne j b l c
  rw [t,y] at s
  have u : i∈cell S F (F k) := mem_filter.mpr ⟨I,e⟩
  have v : k∈cell S F (F k) := mem_filter.mpr ⟨A,rfl⟩
  have m := w _ (d k A) i u k v ne
  exact StripPoolLong.deny s (L i I) (L k A) m.1 (w _ (d k A) k v i u (Ne.symm ne)).1
    (cheapOf a (L i I) (q i I)) (cheapOf a (L k A) (q k A)) m.2
#print axioms cheapOf
#print axioms short
end
end IslandPortRatioLotShort

-- Lean 4.30.0-rc2. A dense set of common-low owners in a rich rectangle.
import IslandPortRatioMiss
import StripRichRect
namespace IslandPortRatioRich
open IslandPortRatioHalve IslandPortRatioBand IslandPortRatioMiss
open GuardDualTable GuardLinkFan GuardLinkSuffix ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ}
variable {P : ℕ → Port n} {z y G t : ℕ}
theorem cancel {D M A B : ℕ} (h : 2^(D-n/4)≤M*2^t)
    (p : M*2^A≤2^D*B) : 2^A≤2^(n/4+t)*B := by
  have e : 2^D≤M*2^(n/4+t) := by
    calc
      _ ≤ 2^(D-n/4+n/4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add]
        exact (Nat.mul_le_mul_right _ h).trans (by rw [pow_add 2 (n/4) t];exact le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos D)
  calc
    _ ≤ M*2^(n/4+t)*2^A := Nat.mul_le_mul_right _ e
    _ = M*2^A*2^(n/4+t) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ p).trans (le_of_eq (by ring))

theorem dense (a : 2^128≤n) (l : F.h k<F.h r) (w : StripRichRect.Box F j r k L R)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (d : R.card≤V.card*2^t) (u : ∀ v∈V, y∈lows (P v))
    (B : Finset (ℕ × ℕ))
    (s : ∀ T⊆V, (∀ b∈B, Band P T b.1 b.2) → Route P T (F.h k) (F.h r) G) :
    ∃ v∈V, 2^G ≤ 2^(n/4+t)*((missed P V B v).card+1) := by
  have h := w.2.2.2.1.trans d
  have p : V.Nonempty := by
    by_contra b
    rw [not_nonempty_iff_eq_empty.mp b,card_empty,zero_mul] at h
    exact (Nat.not_le_of_lt (Nat.two_pow_pos _)) h
  obtain ⟨v,q,e⟩ := many a l g p u B s
  exact ⟨v,q,cancel h e⟩

theorem ceiling (a : 2^128≤n) (l : F.h k<F.h r) (w : StripRichRect.Box F j r k L R)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (d : R.card≤V.card*2^t) (u : ∀ v∈V, y∈lows (P v))
    (s : Route P V (F.h k) (F.h r) G) : G≤n/4+t := by
  have h : ∀ v∈V, ∃ x∈(P v).S, low (P v) x=y := fun v m => mem_image.mp (u v m)
  choose! i o using h
  have p := IslandPortRatioPairPack.bound a l g o (Subset.refl V) s
  have e := cancel (B:=1) (w.2.2.2.1.trans d) (by simpa using p : V.card*2^G≤2^(F.h r-F.h k)*1)
  rw [mul_one] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
#print axioms dense
#print axioms ceiling
end
end IslandPortRatioRich

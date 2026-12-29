-- Lean 4.30.0-rc2. Finite modular test. No infinite trajectory predicates.
import IslandPortRatioMenu
namespace IslandPortRatioSieve
open IslandPortRatioReturn IslandPortRatioMenu IslandPortRatioProduct
open IslandPortRatioReduced CrossScale Clock24 Finset
def codes (L : ℕ) := ((range (2^L)) ×ˢ (range (2^L))).image fun z =>
  (tag z.1 z.2 L,tag z.2 z.1 L)
def fits (k q : ℕ) (u : ℤ × ℤ) : Prop :=
  u.1%2=1 ∧ (2:ℤ)^(k+2) ∣ 3^q*u.1-u.2
instance (k q : ℕ) (u : ℤ × ℤ) : Decidable (fits k q u) := by unfold fits;infer_instance
def allowed (k L : ℕ) := (range (2^k)).filter fun q => ∃ u∈codes L, fits k q u
theorem sub (k L : ℕ) : menu k L ⊆ allowed k L := by
  classical
  intro q h
  obtain ⟨l,z,v,p⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨l,z,v,restrict p⟩
theorem cap (k L : ℕ) : (allowed k L).card≤4^L := by
  have u : ∀ q∈allowed k L, ∃ z∈codes L, fits k q z :=
    fun _ e => (mem_filter.mp e).2
  choose! f g h using u
  apply le_trans _ (show (codes L).card≤4^L from card_image_le.trans_eq (by
    rw [card_product,card_range,← mul_pow];rfl))
  apply card_le_card_of_injOn f g
  intro i a j b e
  have l := mem_range.mp (mem_filter.mp a).1
  have r := mem_range.mp (mem_filter.mp b).1
  have p := h i a
  rw [e] at p
  have v := h j b
  rcases lt_trichotomy i j with t|t|t
  · have := Nat.le_of_dvd (by omega) (unique p.1 p.2 v.2 t.le);omega
  · exact t
  have := Nat.le_of_dvd (by omega) (unique v.1 v.2 p.2 t.le);omega

theorem reduced {x t L k R q : ℕ} (a : 0 < L) (c : run x t%2=1)
    (s : odds (x+1) t=odds x t+q ∨ odds x t=odds (x+1) t+q) (l : q<2^k)
    (p : (2:ℤ)^(k+2) ∣ diff x t)
    (u : (2:ℤ)^R ∣ diff x (t+L)) (w : k+2≤L+R) : q∈allowed k L := by
  have d {i j : ℕ} (h : (2:ℤ)^i ∣ diff x j) :
      (2:ℤ)^i ∣ (U x (x+1) j:ℤ)-U (x+1) x j := by
    rw [← factorize];exact dvd_mul_of_dvd_right h _
  apply sub
  rcases s with s|s
  · exact hit a c s l (d p) (d u) w
  have b := (IslandPortRatioOrder.parity
    (dvd_trans (dvd_pow_self _ (by omega : k+2≠0)) p)).symm.trans c
  apply hit a b s l (R:=R) _ _ w
  · rw [← neg_sub];exact dvd_neg.mpr (d p)
  rw [← neg_sub];exact dvd_neg.mpr (d u)
#print axioms cap
#print axioms reduced
end IslandPortRatioSieve

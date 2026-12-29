-- Lean 4.30.0-rc2. Quantify the missing exponent even with all Shield suffix slots.
import IslandPortRatioShieldWord
namespace IslandPortRatioShieldLimit
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripNearTest
open IslandPortRatioShieldFold StripPoolPhase Finset Classical
open IslandPortRatioAbsoluteHit StripPoolShieldCap IslandPortRatioShieldWord
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
noncomputable section
variable {n B : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
theorem unionCap (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (b : E.Nonempty)
    (S : Finset ℕ) (box : ∀ s∈S,B≤s ∧ s<2*B)
    (h : ∀ s∈S,∃ x∈W,∃ z,Realized f r E x z ∧ Seen n {s} z)
    (d : ∀ s∈S,∀ v∈S,s≠v → ¬Close (K n) s v) :
    S.card≤W.card*2^(6*height n/10000) := by
  let T := fun x => S.filter fun s => ∃ z,Realized f r E x z ∧ Seen n {s} z
  have c (x) (X : x∈W) : (T x).card≤2^(6*height n/10000) := by
    have t : T x⊆S := filter_subset _ _
    exact (IslandPortRatioShieldWord.word a p g b X (T x) (fun s H => box s (t H))
      (fun _ H => (mem_filter.mp H).2) (fun s A v D => d s (t A) v (t D))).trans (small a)
  have u : S⊆W.biUnion T := by
    intro s H
    obtain ⟨x,X,e⟩ := h s H
    exact mem_biUnion.mpr ⟨x,X,mem_filter.mpr ⟨H,e⟩⟩
  exact ((card_le_card u).trans card_biUnion_le).trans ((sum_le_sum c).trans (by simp))
theorem gap (a : 2^128≤n) {w : ℕ} (s : w≤2^(87*height n/100+1)) :
    2^(124*height n/1000)*(w*2^(6*height n/10000))<K n := by
  have := (StripPoolRates.room a).1
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s))
  rw [←pow_add,←pow_add]
  unfold K GuardLinkTopWindow.K StripPreSpan.g
  exact Nat.pow_lt_pow_right (by decide) (by omega)
#print axioms unionCap
#print axioms gap
end
end IslandPortRatioShieldLimit

import Proofs.FirstThreshold

namespace FirstBudget
open OddCharge TripleAverage

theorem common (z C : Nat → Nat) (n : Nat)
    (h : ∀ i<n, Persistent (z i) (C i)) :
    ∃ L, ∀ d≥L, ∀ i<n, 2^d*2^d < C i*Mass (z i) d d := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨L,p⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨K,q⟩ := h n (by omega)
    refine ⟨max L K,?_⟩
    intro d hd i hi
    by_cases e : i=n
    · subst i; exact q d (by omega)
    · exact p d (by omega) i (by omega)

/-- Each value can have its own denominator and threshold. Rounding
down also gives a valid statement when the common scale D is zero. -/
theorem weights (z C : Nat → Nat) (n D : Nat)
    (distinct : ∀ i<n, ∀ j<n, z i=z j → i=j)
    (h : ∀ i<n, Persistent (z i) (C i)) :
    bill (fun i => D / C i) n ≤ D := by
  obtain ⟨d,g⟩ := common z C n h
  have upper := Nat.mul_le_mul_left D (total z n d d distinct)
  rw [Nat.mul_comm D (2^d*2^d)] at upper
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d*2^d from Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  apply Nat.le_trans _ upper
  rw [← scale,← scale]
  apply HubVariance.mono
  intro i hi
  have p := Nat.mul_le_mul_right (D / C i) (Nat.le_of_lt (g d (Nat.le_refl _) i hi))
  rw [Nat.mul_comm (C i),Nat.mul_assoc (Mass _ _ _),Nat.mul_comm (C i) (D / C i),Nat.mul_comm (Mass _ _ _)] at p
  exact Nat.le_trans p (Nat.mul_le_mul_right _ (Nat.div_mul_le_self D (C i)))

end FirstBudget

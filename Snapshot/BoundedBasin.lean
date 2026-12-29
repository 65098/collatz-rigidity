import Std

namespace BoundedBasin

def run (T : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => T (run T x n)

theorem append (T : Nat → Nat) (x i j : Nat) :
    run T x (i+j) = run T (run T x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

theorem commonBound (T : Nat → Nat)
    (bounded : ∀ x, ∃ H, ∀ i, run T x i ≤ H) (B : Nat) :
    ∃ H, ∀ x ≤ B, ∀ i, run T x i ≤ H := by
  induction B with
  | zero =>
    obtain ⟨H,h⟩ := bounded 0
    exact ⟨H, by intro x hx; have : x = 0 := by omega
                 subst x; exact h⟩
  | succ B ih =>
    obtain ⟨H,h⟩ := ih
    obtain ⟨K,k⟩ := bounded (B+1)
    refine ⟨max H K, ?_⟩
    intro x hx i
    by_cases e : x ≤ B
    · exact Nat.le_trans (h x e i) (Nat.le_max_left _ _)
    · have : x = B+1 := by omega
      subst x
      exact Nat.le_trans (k i) (Nat.le_max_right _ _)

-- A visit to a large target precludes ANY earlier visit to the low interval.
theorem avoidBefore (T : Nat → Nat)
    (bounded : ∀ x, ∃ H, ∀ i, run T x i ≤ H) (B : Nat) :
    ∃ H, ∀ x t, H < run T x t → ∀ i ≤ t, B < run T x i := by
  obtain ⟨H,h⟩ := commonBound T bounded B
  refine ⟨H, ?_⟩
  intro x t ht i hi
  apply Nat.lt_of_not_ge
  intro e
  have g := h (run T x i) (by omega) (t-i)
  rw [← append, Nat.add_sub_of_le hi] at g
  omega
#print axioms avoidBefore
end BoundedBasin

namespace BoundedBasin
-- For x with T^k x = a, the numerator and denominator encode a weight ≤ 1/x.
theorem smallTerm (T : Nat → Nat)
    (bounded : ∀ x, ∃ H, ∀ i, run T x i ≤ H) (B : Nat) :
    ∃ H, ∀ x k p d : Nat, H < run T x k → 0 < d → p*x ≤ d → p*B < d := by
  obtain ⟨H,h⟩ := commonBound T bounded B
  refine ⟨H, ?_⟩
  intro x k p d ht hd hp
  by_cases e : x ≤ B
  · exact False.elim (Nat.not_lt_of_ge (h x e k) ht)
  by_cases z : p = 0
  · subst p; simpa using hd
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hp
#print axioms smallTerm
end BoundedBasin

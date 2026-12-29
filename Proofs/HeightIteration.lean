import PeakRatio

namespace CollatzResearch
-- All counts use the same denominator. The floor and the uniform error
-- remain in the bound, even after arbitrarily many height doublings.
theorem heightIteration (miss temp : Nat → Nat) (floor err : Nat)
    (fit : ∀ i, miss i ≤ floor + temp i + err ∧ floor + temp i ≤ miss i + err)
    (ratio : ∀ i, 4 * temp (i+1) ≤ 3 * temp i ∧ temp i ≤ 3 * temp (i+1) + err)
    (t : Nat) :
    4^t * (miss t - (floor + 7*err)) ≤ 3^t * (miss 0 - (floor + 7*err)) := by
  induction t with
  | zero => simp
  | succ i ih =>
    have h := (PeakRatio.transfer _ _ _ _ _ _ (ratio i).1 (ratio i).2
      (fit i).1 (fit i).2 (fit (i+1)).1 (fit (i+1)).2).1
    have one : 4 * (miss (i+1) - (floor + 7*err)) ≤
        3 * (miss i - (floor + 7*err)) := by omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ one)
    rw [Nat.mul_left_comm, Nat.mul_comm (3^i), Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 ih
end CollatzResearch

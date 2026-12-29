import PairDelay

namespace RectMass
open PairDelay PrimitiveRoots WordCover OddCharge TripleAverage Classical

/-- A relation containing a rectangle has at least the mass of the rectangle. -/
theorem lower (N M : Nat) (P Q : Nat → Prop) (F : Nat → Nat → Prop)
    (h : ∀ i<N, ∀ j<M, P i → Q j → F i j) :
    tally P N * tally Q M ≤ pairs N M F := by
  unfold tally pairs
  rw [Nat.mul_comm, ← scale]
  apply HubVariance.mono
  intro i hi
  rw [Nat.mul_comm, ← scale]
  apply HubVariance.mono
  intro j hj
  by_cases p : P i
  · by_cases q : Q j
    · simp [bit, p, q, h i hi j hj p q]
    · simp [bit, q]
  · simp [bit, p]

theorem strict (N M A B : Nat) (P Q : Nat → Prop) (F : Nat → Nat → Prop)
    (h : ∀ i<N, ∀ j<M, P i → Q j → F i j)
    (p : N < A*tally P N) (q : M < B*tally Q M) :
    N*M < (A*B)*pairs N M F := by
  have e := Nat.mul_lt_mul_of_lt_of_lt p q
  rw [show A*tally P N*(B*tally Q M) = A*B*(tally P N*tally Q M) by ac_rfl] at e
  exact Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left _ (lower N M P Q F h))

end RectMass

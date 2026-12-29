import TwinCapacity

namespace TwinWeights
open TwinCapacity CrossScale Clock24 FloorRoot PrimitiveRoots OddCharge WordCover Classical

/-- All lower bounds use the same sample and predicate. The denominators
may depend on the selected point of the pool. -/
theorem weights {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (L N : Nat) (F : Nat → Nat) (P : Nat → Prop) (C : Nat → Nat) (D : Nat)
    (pos : 0<N)
    (h : ∀ x<L, Pool a x → N ≤ C x*tally (fun i => P i ∧ Hits x (F i)) N) :
    bill (fun x => bit (Pool a x)*(D/C x)) L ≤ D := by
  have cap (Q : Nat → Prop) (n : Nat) : tally Q n ≤ n := by
    unfold tally
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill]
      have u : bit (Q n) ≤ 1 := by unfold bit; split <;> omega
      exact Nat.add_le_add ih u
  have b := Nat.mul_le_mul_right D (Nat.le_trans (budget m p e L N F P) (cap _ _))
  rw [Nat.mul_comm _ D] at b
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans _ b
  rw [← TripleAverage.scale,← TripleAverage.scale]
  apply HubVariance.mono
  intro x hx
  by_cases r : Pool a x
  · simp only [r, true_and, show bit True = 1 by simp [bit], Nat.one_mul]
    have u := Nat.mul_le_mul_left (D/C x) (h x hx r)
    rw [Nat.mul_comm _ N,← Nat.mul_assoc] at u
    exact Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.div_mul_le_self D (C x)))
  · simp [bit,r]

end TwinWeights

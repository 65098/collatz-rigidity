import FanDeadline

namespace FanOnset
open SpineFan PrimitiveRoots WordCover Classical

theorem room {r : Nat} (base : 100≤r) : 11200*r≤2^r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le base
  clear base
  induction n with
  | zero => decide
  | succ n ih => rw [← Nat.add_assoc,Nat.pow_succ]; omega

/-- A lower bound for every shell starting at L must pay for the
moving high threshold if it already applies at N = 2^(2^r). -/
theorem onset {a r B C L : Nat} (P : Nat → Prop) (p : 0<a) (base : 100≤r)
    (eq : B=2^(5040*r)-1) (high : ∀ x, P x → HighMinimum a B x)
    (lower : ∀ N≥L, N≤C*tally (fun i => P (N+i)) N) :
    2^(2^r)<L ∨ 2^(3*r)≤C := by
  by_cases l : 2^(2^r)<L
  · exact .inl l
  right
  subst B
  let N := 2^(2^r)
  have low := lower N (Nat.le_of_not_gt l)
  have upper : 2^(3*r)*tally (fun i => P (N+i)) N ≤ N := by
    apply Nat.le_trans _ (FanDeadline.moving p base (room base) (Nat.le_refl _))
    apply Nat.mul_le_mul_left
    unfold tally
    apply HubVariance.mono
    intro i _
    by_cases s : P (N+i)
    · have u := SpineFan.high (high _ s)
      change bit (P (N+i)) ≤ bit (High a (2^(5040*r)-1) (N+i))
      simp [bit,s,u]
    · simp [bit,s]
  have pos : 0<tally (fun i => P (N+i)) N := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.mul_zero] at low
    exact Nat.not_le_of_gt (show 0<N from Nat.pow_pos (by decide)) low
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans upper low) pos

end FanOnset

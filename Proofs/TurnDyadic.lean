import OrbitPower

namespace TurnDyadic

/-- Round the square of the path length down to a dyadic scale.
The lower bound on q absorbs the additive boundary allowance. -/
theorem scale {q c : Nat} (l : 2880*c<q) (big : 2<q) (pos : 0<c) :
    let N := 2^((q*q).log2)
    2≤N ∧ q≤N ∧ 4*N<q*(5*q) ∧
      (∀ B : Nat, N ≤ 120*c*(B+1)*(6*q) → 4*N ≤ (5760*c*B)^2) := by
  let N := 2^((q*q).log2)
  have qp : 0<q := Nat.lt_trans (Nat.mul_pos (by decide : 0<2880) pos) l
  have sq := Nat.mul_pos qp qp
  have low : N≤q*q := Nat.log2_self_le (Nat.ne_of_gt sq)
  have high : q*q<2*N := by
    unfold N
    rw [← Nat.pow_succ']
    exact Nat.lt_log2_self
  have u := Nat.mul_lt_mul_of_pos_right big qp
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.mul_left_comm q 5];omega
  intro B h
  have cut : q<1440*c*(B+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    apply Nat.lt_of_lt_of_le high
    apply Nat.le_trans (Nat.mul_le_mul_left 2 h)
    apply Nat.le_of_eq
    rw [show 1440=2*120*6 by decide]
    ac_rfl
  have b : 0<B := by
    by_cases e : B=0
    · rw [e,Nat.zero_add,Nat.mul_one] at cut
      omega
    omega
  have v := Nat.mul_le_mul_left (1440*c) (show B+1≤2*B by omega)
  have w : 2*q≤5760*c*B := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt cut) v))
    apply Nat.le_of_eq
    rw [show 5760=2*1440*2 by decide]
    ac_rfl
  have z := Nat.pow_le_pow_left w 2
  rw [Nat.mul_pow,Nat.pow_two q] at z
  exact Nat.le_trans (Nat.mul_le_mul_left 4 low) z

end TurnDyadic

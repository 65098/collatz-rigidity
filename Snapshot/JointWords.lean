import Std
namespace JointWords

-- Y,Z denote 2^t y,2^t z. U,V denote the odd powers of 3.
theorem eliminate {U V x A B Y Z : Nat}
    (l : Y = U*x + A) (r : Z = V*(x+1) + B) :
    U*Z + V*A = V*Y + U*V + U*B := by
  rw [l,r]
  simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.mul_comm V U]
  ac_rfl

theorem recover_right {U V x A B Y Z : Nat} (p : 0 < U)
    (l : Y = U*x + A) (j : U*Z + V*A = V*Y + U*V + U*B) :
    Z = V*(x+1) + B := by
  have h := eliminate (V := V) (B := B) l rfl
  exact Nat.eq_of_mul_eq_mul_left p (Nat.add_right_cancel (j.trans h.symm))

theorem recover_left {U V x A B Y Z : Nat} (p : 0 < V)
    (r : Z = V*(x+1) + B) (j : U*Z + V*A = V*Y + U*V + U*B) :
    Y = U*x + A := by
  have h := eliminate (U := U) (A := A) rfl r
  exact Nat.eq_of_mul_eq_mul_left p (Nat.add_right_cancel
    (Nat.add_right_cancel (j.symm.trans h)))

theorem gap {D V x A B Y Z : Nat}
    (l : Y = D*V*x + A) (r : Z = V*(x+1) + B) :
    Y + D*V + D*B = D*Z + A := by
  rw [l,r]
  simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  ac_rfl

theorem gap_mod {D V x A B Y Z : Nat}
    (l : Y = D*V*x + A) (r : Z = V*(x+1) + B) :
    Y % D = A % D := by
  have h := congrArg (fun n => n % D) (gap l r)
  simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at h
  exact h

#print axioms eliminate
#print axioms recover_right
#print axioms recover_left
#print axioms gap
#print axioms gap_mod
end JointWords

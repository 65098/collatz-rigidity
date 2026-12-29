import Std
namespace PhaseTransfer
def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2
def run (x : Nat) : Nat → Nat
 | 0 => x
 | n+1 => T (run x n)

def count (x : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => count x n + (run x n)%2

def floorSeen (x : Nat) : Nat → Nat
 | 0 => x
 | n+1 => min (floorSeen x n) (run x (n+1))

-- Counts and minima for whole parametric cylinders.
theorem firstY (v : Nat) :
    run (384*v+55) 5 = 324*v+47 ∧ count (384*v+55) 5 = 3 ∧
    floorSeen (384*v+55) 5 = 324*v+47 := by
  have h0 : run (384*v+55) 0 = 384*v+55 := rfl
  have h1 : run (384*v+55) 1 = 576*v+83 := by
    change T (run (384*v+55) 0) = _
    rw [h0]
    unfold T
    split <;> omega
  have h2 : run (384*v+55) 2 = 864*v+125 := by
    change T (run (384*v+55) 1) = _
    rw [h1]
    unfold T
    split <;> omega
  have h3 : run (384*v+55) 3 = 1296*v+188 := by
    change T (run (384*v+55) 2) = _
    rw [h2]
    unfold T
    split <;> omega
  have h4 : run (384*v+55) 4 = 648*v+94 := by
    change T (run (384*v+55) 3) = _
    rw [h3]
    unfold T
    split <;> omega
  have h5 : run (384*v+55) 5 = 324*v+47 := by
    change T (run (384*v+55) 4) = _
    rw [h4]
    unfold T
    split <;> omega
  simp only [count, floorSeen, h0, h1, h2, h3, h4, h5]
  exact ⟨trivial, by omega, by omega⟩

theorem firstX (v : Nat) :
    run (1152*v+165) 5 = 324*v+47 ∧ count (1152*v+165) 5 = 2 ∧
    floorSeen (1152*v+165) 5 = 216*v+31 := by
  have h0 : run (1152*v+165) 0 = 1152*v+165 := rfl
  have h1 : run (1152*v+165) 1 = 1728*v+248 := by
    change T (run (1152*v+165) 0) = _
    rw [h0]
    unfold T
    split <;> omega
  have h2 : run (1152*v+165) 2 = 864*v+124 := by
    change T (run (1152*v+165) 1) = _
    rw [h1]
    unfold T
    split <;> omega
  have h3 : run (1152*v+165) 3 = 432*v+62 := by
    change T (run (1152*v+165) 2) = _
    rw [h2]
    unfold T
    split <;> omega
  have h4 : run (1152*v+165) 4 = 216*v+31 := by
    change T (run (1152*v+165) 3) = _
    rw [h3]
    unfold T
    split <;> omega
  have h5 : run (1152*v+165) 5 = 324*v+47 := by
    change T (run (1152*v+165) 4) = _
    rw [h4]
    unfold T
    split <;> omega
  simp only [count, floorSeen, h0, h1, h2, h3, h4, h5]
  exact ⟨trivial, by omega, by omega⟩

theorem unitY (v : Nat) :
    run (6144*v+65) 9 = 972*v+11 ∧ count (6144*v+65) 9 = 4 ∧
    floorSeen (6144*v+65) 9 = 648*v+7 := by
  have h0 : run (6144*v+65) 0 = 6144*v+65 := rfl
  have h1 : run (6144*v+65) 1 = 9216*v+98 := by
    change T (run (6144*v+65) 0) = _
    rw [h0]
    unfold T
    split <;> omega
  have h2 : run (6144*v+65) 2 = 4608*v+49 := by
    change T (run (6144*v+65) 1) = _
    rw [h1]
    unfold T
    split <;> omega
  have h3 : run (6144*v+65) 3 = 6912*v+74 := by
    change T (run (6144*v+65) 2) = _
    rw [h2]
    unfold T
    split <;> omega
  have h4 : run (6144*v+65) 4 = 3456*v+37 := by
    change T (run (6144*v+65) 3) = _
    rw [h3]
    unfold T
    split <;> omega
  have h5 : run (6144*v+65) 5 = 5184*v+56 := by
    change T (run (6144*v+65) 4) = _
    rw [h4]
    unfold T
    split <;> omega
  have h6 : run (6144*v+65) 6 = 2592*v+28 := by
    change T (run (6144*v+65) 5) = _
    rw [h5]
    unfold T
    split <;> omega
  have h7 : run (6144*v+65) 7 = 1296*v+14 := by
    change T (run (6144*v+65) 6) = _
    rw [h6]
    unfold T
    split <;> omega
  have h8 : run (6144*v+65) 8 = 648*v+7 := by
    change T (run (6144*v+65) 7) = _
    rw [h7]
    unfold T
    split <;> omega
  have h9 : run (6144*v+65) 9 = 972*v+11 := by
    change T (run (6144*v+65) 8) = _
    rw [h8]
    unfold T
    split <;> omega
  simp only [count, floorSeen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact ⟨trivial, by omega, by omega⟩

theorem unitX (v : Nat) :
    run (9216*v+101) 8 = 972*v+11 ∧ count (9216*v+101) 8 = 3 ∧
    floorSeen (9216*v+101) 8 = 972*v+11 := by
  have h0 : run (9216*v+101) 0 = 9216*v+101 := rfl
  have h1 : run (9216*v+101) 1 = 13824*v+152 := by
    change T (run (9216*v+101) 0) = _
    rw [h0]
    unfold T
    split <;> omega
  have h2 : run (9216*v+101) 2 = 6912*v+76 := by
    change T (run (9216*v+101) 1) = _
    rw [h1]
    unfold T
    split <;> omega
  have h3 : run (9216*v+101) 3 = 3456*v+38 := by
    change T (run (9216*v+101) 2) = _
    rw [h2]
    unfold T
    split <;> omega
  have h4 : run (9216*v+101) 4 = 1728*v+19 := by
    change T (run (9216*v+101) 3) = _
    rw [h3]
    unfold T
    split <;> omega
  have h5 : run (9216*v+101) 5 = 2592*v+29 := by
    change T (run (9216*v+101) 4) = _
    rw [h4]
    unfold T
    split <;> omega
  have h6 : run (9216*v+101) 6 = 3888*v+44 := by
    change T (run (9216*v+101) 5) = _
    rw [h5]
    unfold T
    split <;> omega
  have h7 : run (9216*v+101) 7 = 1944*v+22 := by
    change T (run (9216*v+101) 6) = _
    rw [h6]
    unfold T
    split <;> omega
  have h8 : run (9216*v+101) 8 = 972*v+11 := by
    change T (run (9216*v+101) 7) = _
    rw [h7]
    unfold T
    split <;> omega
  simp only [count, floorSeen, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  exact ⟨trivial, by omega, by omega⟩

theorem aligned (v : Nat) :
    3^2*(1152*v+165) = 3^3*(384*v+55) ∧
    2*(9216*v+101) = 3*(6144*v+65)+7 ∧
    (9216*v+101)%6 = 5 ∧ (6144*v+65)%6 = 5 ∧
    (648*v+7)%12 = 7 ∧ (972*v+11)%12 = 11 := by omega

-- After appending a suffix, the normalized equality is equivalent to the old one.
theorem suffix {P C x a D z Q F : Nat} (q : 0<Q)
    (tail : D*z=Q*a+F) :
    P*(D*z) = Q*C*x+P*F ↔ P*a=C*x := by
  rw [tail, Nat.mul_add, Nat.add_right_cancel_iff, Nat.mul_left_comm P Q, Nat.mul_assoc Q C]
  exact ⟨Nat.eq_of_mul_eq_mul_left q, congrArg (Q * ·)⟩

#print axioms firstY
#print axioms firstX
#print axioms unitY
#print axioms unitX
#print axioms aligned
#print axioms suffix
end PhaseTransfer


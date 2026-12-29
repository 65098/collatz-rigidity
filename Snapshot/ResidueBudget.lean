import Std

namespace ResidueBudget
-- Weights multiplied by 8. The argument is a residue modulo 3.
def w (r : Nat) : Nat := if r = 0 then 35 else if r = 1 then 24 else 8

-- The two ordinary children of 3q have residues r and 2r+2 mod 3.
-- Multiply the outgoing estimate by 32 to clear its denominators.
theorem parentZero (q : Nat) :
    24 * w (q % 3) + 3 * w ((2*q+2) % 3) + 32*8 ≤ 32 * w 0 := by
  have e : (2*q+2) % 3 = (2*(q%3)+2) % 3 := by omega
  rw [e]
  have h : ∀ r : Fin 3, 24 * w r.val + 3 * w ((2*r.val+2)%3) + 32*8 ≤ 32*w 0 := by decide
  exact h ⟨q%3, by omega⟩

theorem parentOne (q : Nat) :
    12 * w ((8*q+3)%3) + 32*8 ≤ 32*w 1 := by
  unfold w
  split <;> simp_all <;> split <;> decide

-- For the extra child 2m, its parent is always a root.
theorem rootCost (m : Nat) :
    2*w (m%3) + w ((2*m)%3) ≤ 105 := by
  have h (r : Nat) : w r ≤ 35 := by unfold w; split; decide; split <;> decide
  have a := h (m%3)
  have b := h ((2*m)%3)
  omega

#print axioms parentZero
#print axioms parentOne
#print axioms rootCost
end ResidueBudget

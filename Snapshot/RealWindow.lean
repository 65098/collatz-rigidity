import Clock24
namespace RealWindow
open CrossScale Clock24

-- A scaled bound for b/3^s - y/2^d, valid even at an even cut.
theorem offset (y d : Nat) : ∃ a : Nat,
    2^d * run y d = 3^(odds y d) * y + a ∧
    2^(odds y d) * (a + 2^d) ≤ 3^(odds y d) * 2^d := by
  induction d with
  | zero => exact ⟨0,by simp [run,odds],by simp [odds]⟩
  | succ d ih =>
    obtain ⟨a,h,g⟩ := ih
    rw [run,odds,Nat.pow_succ 2 d, Nat.mul_assoc (2^d) 2]
    by_cases p : run y d % 2 = 0
    · have e : 2*T (run y d)=run y d := by unfold T;rw [if_pos p];omega
      rw [e,p,Nat.add_zero]
      refine ⟨a,h,?_⟩
      have j := Nat.mul_le_mul_right 2 g
      rw [Nat.mul_assoc, Nat.mul_assoc (3^_) _ 2] at j
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) j
    · have e : 2*T (run y d)=3*run y d+1 := by unfold T;rw [if_neg p];omega
      have o : run y d % 2 = 1 := by omega
      rw [o,Nat.pow_succ 3,Nat.pow_succ 2 (odds y d),e]
      refine ⟨3*a+2^d,?_,?_⟩
      · rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^d) 3,h,
            Nat.mul_add, Nat.mul_comm (3^_) 3,Nat.mul_assoc 3 (3^_) y,Nat.add_assoc]
      · rw [show 3*a+2^d+2^d*2=(a+2^d)*3 by omega]
        have j := Nat.mul_le_mul_right (2*3) g
        apply Nat.le_trans _ (Nat.le_trans j _)
        · exact Nat.le_of_eq (by ac_rfl)
        · exact Nat.le_of_eq (by ac_rfl)
#print axioms offset
end RealWindow

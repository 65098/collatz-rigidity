-- Lean 4.19 / 4.30.0-rc2. Root 7 is a transient point in the ordinary basin.
import PortTable
namespace PortControl
open LastOdd PortTable CrossScale Clock24 PrimitiveRoots GateTest StableEntry
theorem small {v : Nat} (h : v=1 ∨ v=2 ∨ v=4 ∨ v=5 ∨ v=8) (j : Nat) :
    run v j=1 ∨ run v j=2 ∨ run v j=4 ∨ run v j=5 ∨ run v j=8 := by
  induction j with
  | zero => exact h
  | succ j ih => rw [run];rcases ih with e|e|e|e|e <;> rw [e] <;> decide

theorem control :
    Converges 7 ∧ MinimalUnit 7 ∧ Free 7 ∧ 7%4=3 ∧
    Port 7 5 149 ∧ Port 7 3 37 ∧ ¬Guard 7 7 := by
  have done : run 7 11=1 := by decide
  refine ⟨⟨11,done⟩,⟨by decide,?_⟩,?_,by decide,?_,?_,?_⟩
  · intro y i u e
    apply Nat.le_of_not_lt
    intro l
    have := small (v:=y) (by omega) i
    omega
  · intro j l e
    have repeatHit (n : Nat) : run 7 (n*j)=7 := by
      induction n with
      | zero => simp [run]
      | succ n ih => rw [Nat.succ_mul,shifted,ih,e]
    have f := repeatHit 11
    have g : run 1 (11*j-11)=7 := by rw [← done,← shifted,Nat.add_sub_of_le (by omega),f]
    have := small (v:=1) (by omega) (11*j-11)
    omega
  · unfold Port;decide
  · unfold Port;decide
  · intro g
    have := g 11 1 0 (by decide) done.symm
    omega
#print axioms control
end PortControl

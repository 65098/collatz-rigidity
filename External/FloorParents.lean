import CapSix

/-! Advancing an inverse exponent by six preserves both the target
and the nonzero residue modulo three. -/
namespace FloorParents
open Finset CrossScale

def parent (y z : ℕ) : Prop :=
  y<z ∧ z%2=1 ∧ z%3≠0 ∧ ∃ a : ℕ, 1≤a ∧ T z=2^a*y

variable {x y z a : ℕ}

theorem advance (o : x%2=1) (d : x%3≠0) (e : T x=2^a*y) :
    parent y (64*x+21) := by
  have m := (Nat.le_mul_of_pos_left y (Nat.two_pow_pos a)).trans_eq e.symm
  have t : 2*T x=3*x+1 := by unfold T; split <;> omega
  refine ⟨by omega, by omega, by omega, a+6, by omega, ?_⟩
  rw [pow_add,mul_comm (2^a),mul_assoc,←e]
  norm_num
  unfold T at *
  split_ifs <;> omega

theorem seed (o : y%2=1) (d : y%3≠0) : ∃ z, parent y z := by
  obtain ⟨i,⟨l,_,_,p,q,_,e,_⟩,_⟩ := CapSix.avoid o (by omega) 0
  refine ⟨_,advance (a:=i-1) p (by omega) ?_⟩
  have f : 2*(2^(i-1)*y) = 3*CapSix.root y i+1 := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel l,e]
  unfold T
  split <;> omega

theorem unbounded (o : y%2=1) (d : y%3≠0) (N : ℕ) :
    ∃ z, parent y z ∧ N<z := by
  induction N with
  | zero =>
    obtain ⟨z,v⟩ := seed o d
    exact ⟨z,v,(Nat.zero_le _).trans_lt v.1⟩
  | succ N ih =>
    obtain ⟨z,⟨_,p,q,a,_,e⟩,w⟩ := ih
    exact ⟨_,advance p q e,by omega⟩

theorem avoid (o : y%2=1) (d : y%3≠0) (A : Finset ℕ) :
    ∃ z, parent y z ∧ z∉A := by
  obtain ⟨z,g,h⟩ := unbounded o d (A.sup id)
  exact ⟨z,g,fun hz => h.not_ge (le_sup (f:=id) hz)⟩

theorem many (o : y%2=1) (d : y%3≠0) (N : ℕ) :
    ∃ A : Finset ℕ, N≤A.card ∧ ∀ z ∈ A, parent y z := by
  induction N with
  | zero => exact ⟨∅,by simp⟩
  | succ N ih =>
    obtain ⟨A,w,p⟩ := ih
    obtain ⟨z,v,t⟩ := avoid o d A
    refine ⟨insert z A,by rw [card_insert_of_notMem t];omega,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact v
    exact p _ e

#print axioms advance
#print axioms unbounded
#print axioms avoid
#print axioms many
end FloorParents

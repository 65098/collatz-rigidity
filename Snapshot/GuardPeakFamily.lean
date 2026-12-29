-- Lean 4.19 / 4.30-rc2. GuardPeakClock + GuardSwitch.
import GuardPeakClock
namespace GuardPeakClock
open StableEntry Clock24 CrossScale

theorem family {a y r j d : Nat} (p : 2≤r) (u : y%3≠0) (g : Guard a a)
    (eq : 3^r*(y+1)=2^j*a+1) (sync : run y d=run (2^j*a) d) :
    2*a<odds y j ∨ r≤odds y j := by
  have low (i : Nat) : a≤run y i := by
    have base : Guard a (2^j*a) := (GuardFront.same ⟨j,PrimitiveRoots.halve _ _⟩).mpr g
    by_cases h : i≤d
    · exact base d _ (d-i) (GateTest.unit y i u) (by rw [← shifted,Nat.add_sub_of_le h,sync])
    exact base (d+(i-d)) _ 0 (GateTest.unit y i u)
      (by rw [run,shifted,← sync,← shifted,Nat.add_sub_of_le (by omega)])
  by_cases s : odds y j<r
  · exact .inl (missing p eq (fun i _ => low i) s)
  exact .inr (by omega)

theorem larger {a z r j d : Nat} (p : 0<r)
    (eq : z+1=3^r*(2^j*a+1)) (sync : run z d=run (2^j*a) d) : j<d := by
  apply Nat.lt_of_not_ge
  intro le
  have h : run z j=a := by
    rw [← Nat.add_sub_of_le le,shifted,sync,← shifted,Nat.add_sub_of_le le,PrimitiveRoots.halve]
  have w (i : Nat) : z≤2^i*run z i := by
    induction i with
    | zero => simp [run]
    | succ i ih =>
      rw [run,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (by unfold T;split <;> omega))
  have b := w j
  rw [h] at b
  have t := Nat.mul_le_mul_right (2^j*a+1) (Nat.pow_le_pow_right (by decide : 0<3) p)
  rw [← eq] at t
  omega

theorem lower {a j r q d : Nat} (o : 0<q) (p : 2≤r) (g : Guard a a)
    (eq : 2^j*a+1=3^(r+1)*q)
    (sync : run (3*q-1) d=run (2^j*a) d) :
    j<d ∨ (2*a<odds (3*q-1) d ∧ odds (3*q-1) d<r ∧ odds (3*q-1) d<d) := by
  by_cases h : j<d
  · exact .inl h
  right
  apply early p (by omega) g _ sync (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤3*q),eq,Nat.pow_succ,Nat.mul_assoc]
#print axioms family
#print axioms larger
#print axioms lower
end GuardPeakClock

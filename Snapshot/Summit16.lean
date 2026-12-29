-- Lean 4.19 / 4.30.0-rc2. Only dependency RiseClock.
import RiseClock
namespace Summit16
open CrossScale Clock24
def idx (k : Nat) := 1885+16384*k
def peak (n : Nat) := 3^n-1
theorem residue (k : Nat) : 3^(idx k)%2^16=51347 := by
  unfold idx
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,
      show 3^16384%2^16=1 by decide +kernel]

set_option maxRecDepth 8192 in
theorem rows : RiseClock.Row 2 16 51347 ∧ RiseClock.Row 4 16 51347 := by decide +kernel

theorem meet (k : Nat) :
    run (peak (idx k)) 16=run (peak (idx k+2)) 16 ∧
    run (peak (idx k)) 16=run (peak (idx k+4)) 16 := by
  unfold peak
  rw [Nat.pow_add,Nat.pow_add 3 (idx k) 4,Nat.mul_comm (3^(idx k)) (3^2),
    Nat.mul_comm (3^(idx k)) (3^4)]
  exact ⟨(RiseClock.extend rows.1 (residue k)).symm,(RiseClock.extend rows.2 (residue k)).symm⟩

theorem sync (k : Nat) :
    let n := 1885+16384*k
    run (3^n-1) 16=run (3^(n+2)-1) 16 ∧
    run (3^(n+2)-1) 16=run (3^(n+4)-1) 16 :=
  ⟨(meet k).1,(meet k).1.symm.trans (meet k).2⟩
#print axioms sync
end Summit16

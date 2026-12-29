-- Lean 4.19 and 4.30.0-rc2. Only RiseClock.
import RiseClock
namespace Summit20
open CrossScale Clock24
def idx (k : Nat) := 182977+262144*k
theorem residue (k : Nat) : 3^(idx k)%2^20=474371 := by
  unfold idx
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,
      show 3^262144%2^20=1 by decide +kernel]

set_option maxRecDepth 8192 in
theorem rows : RiseClock.Row 2 20 474371 ∧ RiseClock.Row 4 20 474371 ∧
    RiseClock.Row 6 20 474371 := by decide +kernel

theorem sync (k : Nat) :
    let n := idx k
    run (3^n-1) 20=run (3^(n+2)-1) 20 ∧
    run (3^n-1) 20=run (3^(n+4)-1) 20 ∧
    run (3^n-1) 20=run (3^(n+6)-1) 20 := by
  dsimp only
  rw [Nat.pow_add,Nat.pow_add 3 (idx k) 4,Nat.pow_add 3 (idx k) 6,
    Nat.mul_comm (3^(idx k)) (3^2),Nat.mul_comm (3^(idx k)) (3^4),Nat.mul_comm (3^(idx k)) (3^6)]
  exact ⟨(RiseClock.extend rows.1 (residue k)).symm,(RiseClock.extend rows.2.1 (residue k)).symm,
    (RiseClock.extend rows.2.2 (residue k)).symm⟩
#print axioms sync
end Summit20

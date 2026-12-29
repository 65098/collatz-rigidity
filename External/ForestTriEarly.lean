import ForestTriLock
import ForestTriPrefixLock
import ForestTriTwinHit

namespace ForestTriEarly
open ForestGateFamily ForestOddTight FloorVisits CrossScale Clock24

theorem price (d:ℕ) : 2^d*d<3^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : 2≤d
    · have a := Nat.mul_le_mul_left (2^d) h
      rw [pow_succ 2,pow_succ 3 (d+1)]
      linarith
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> decide

theorem early {n s d q j v m z:ℕ} {X f:ℕ→ℕ} (D:d≤height n/50) (J:height n/50<j)
    (C:ForestTriShared.change X q j (s+d) v) (A:ForestTriTwinHit.alt f q j v)
    (L:Landing (2^gate n) (run (X q) s) (f q+z) d) (R:Landing (2^gate n) (run (X v) s) (f v+z) d)
    (P:odds (run (X q) s) d=m) (Q:odds (run (X v) s) d=m) :
    ∃ i<s,0<odds (X q) i ∧ odds (run (X q) i) (s+d-i)=j ∧
      run (X v) i%2^(s-i)≠run (X q) i%2^(s-i) := by
  obtain ⟨i,I,O,E,N⟩ := ForestTriBefore.before D J C
  refine ⟨i,I,O,E,?_⟩
  intro eq
  have md : m≤d := P ▸ ForestGateFiber.oddCount (run (X q) s) d
  have G : 2^d*m<3^j := (Nat.mul_le_mul_left _ md).trans_lt
    ((price d).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have B := (show Nat.ModEq (3^j) (f v) (f q) from A.1).add_right z
  obtain ⟨w,g⟩ := ForestTriPrefixLock.prefix I E P eq.symm
  exact N (g (ForestTriLock.lock L R P Q B.symm w G)).symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriEarly.price, #[`Nat.mul_le_mul_left]),
      (`ForestTriEarly.early, #[`ForestTriBefore.before,`ForestTriEarly.price,
        `ForestTriPrefixLock.prefix,`ForestTriLock.lock])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriEarly

import ForestPathDrop

namespace ForestPathHeight
open Clock24 CrossScale FloorVisits

theorem high {a x y b t u m : ℕ} (L : Landing (2^a) x b u) (R : Landing (2^a) y b u)
    (N : x≠y) (T : t<u) (E : run x t=run y t) (F : ∀ j<t,run x j≠run y j)
    (O : odds (run x t) (u-t)=m) : 3^(m+1)<2^(u-t+1) := by
  have high : 3*2^a<2*run x t := by
    cases t with
    | zero => exact (N E).elim
    | succ j =>
      have A := L.2.2 j (by omega)
      have B := R.2.2 j (by omega)
      have d := F j (Nat.lt_succ_self j)
      rw [run,run] at E
      rw [run]
      unfold CrossScale.T at E ⊢
      split at E <;> split at E <;> split <;> omega
  have c := OddCharge.ordered (run x t) (u-t)
  unfold OddCharge.base OddCharge.top at c
  rw [O,←shifted,Nat.add_sub_of_le T.le,L.1] at c
  apply Nat.lt_of_mul_lt_mul_right (a:=2^a)
  calc
    3^(m+1)*2^a = 3^m*(3*2^a) := by rw [pow_succ,mul_assoc]
    _ < 3^m*(2*run x t) := Nat.mul_lt_mul_of_pos_left high (by positivity)
    _ = 2*(3^m*run x t) := by rw [mul_left_comm]
    _ ≤ 2*(2^(u-t)*2^a) := Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_left _ L.2.1))
    _ = 2^(u-t+1)*2^a := by rw [pow_succ',mul_assoc]

open Lean in
run_cmd do
  let n := `ForestPathHeight.high
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`OddCharge.ordered,``shifted,`CrossScale.run] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPathHeight

import ForestSlotResult

namespace ForestPathDrop
open Clock24 CrossScale

theorem drop {a x b d : ℕ} (L : FloorVisits.Landing (2^a) x b d) (j : ℕ) (J : j<d) :
    3^(odds x d-odds x j)<2^(d-j) := by
  have c := OddCharge.ordered (run x j) (d-j)
  unfold OddCharge.base OddCharge.top at c
  rw [←shifted,Nat.add_sub_of_le J.le,L.1] at c
  have q : odds x d-odds x j=odds (run x j) (d-j) := by
    have h := ChargeLanding.splitOdds x j (d-j)
    rw [Nat.add_sub_of_le J.le] at h
    omega
  rw [q]
  apply Nat.lt_of_mul_lt_mul_right
  exact c.trans_lt (Nat.mul_lt_mul_of_pos_left (L.2.1.trans_lt (L.2.2 j J)) (Nat.two_pow_pos _))

open Lean in
run_cmd do
  let n := `ForestPathDrop.drop
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`OddCharge.ordered,``shifted,`ChargeLanding.splitOdds] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPathDrop

import ForestLotDigits

namespace ForestOddsWeight
open Clock24 CrossScale Finset

theorem weight (B : ℕ) :
    (∑ x∈range (2^B), 4^odds x B * 3^(B-odds x B)) = (7:ℕ)^B := by
  induction B with
  | zero => simp [odds]
  | succ B ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ 7,←ih,sum_mul]
    apply sum_congr rfl
    intro x _
    have w := DeepFork.shadow x 1 B
    simp only [mul_one] at w
    have h := ForestGateFiber.oddCount x B
    obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x B)
    rw [add_comm (2^B) x,odds,odds,w.1,w.2]
    have q : (run x B+3^odds x B)%2 = 1-run x B%2 := by omega
    rw [q]
    have sub : B+1-odds x B=B-odds x B+1 := by omega
    rcases show run x B%2=0 ∨ run x B%2=1 by omega with h0|h1
    · rw [h0,Nat.sub_zero,add_zero,sub,Nat.add_sub_add_right,pow_succ,pow_succ]
      ring
    rw [h1,Nat.sub_self,add_zero,sub,Nat.add_sub_add_right,pow_succ,pow_succ]
    ring

open Lean in
run_cmd do
  let n := `ForestOddsWeight.weight
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`DeepFork.shadow, `ForestGateFiber.oddCount, `Finset.sum_range_add] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddsWeight

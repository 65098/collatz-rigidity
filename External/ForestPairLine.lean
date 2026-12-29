import ForestReturnResult

namespace ForestPairLine
open CrossScale Clock24 FloorVisits

theorem line {a s m z x : ℕ} (L : Landing (2^a) x z s) (e : odds x s=m) :
    3*(2^s*z)≤3*(3^m*x)+2^s*m := by
  have r := GuardPeakClock.loss (a:=2^a) (y:=x) s (fun i t => (L.2.2 i t).le)
  rw [L.1,e] at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
  linarith only [r,Nat.mul_le_mul_left m (Nat.mul_le_mul_left (2^s) L.2.1)]

theorem minimum (x s : ℕ) :
    OddCharge.base x s + 3^odds x s ≤ OddCharge.top x s + 2^odds x s := by
  induction s with
  | zero => simp [OddCharge.base,OddCharge.top,run,odds]
  | succ s ih =>
    rcases OddCharge.update x s with ⟨h,u,v⟩|⟨h,u,v⟩
    · rw [u,v,odds,h,add_zero]
      exact ih
    have c := Nat.pow_le_pow_right (by decide : 0<2) (ForestGateFiber.oddCount x s)
    rw [u,v,odds,h,pow_succ,pow_succ]
    omega

theorem lower {a s m z x : ℕ} (L : Landing (2^a) x z s) (e : odds x s=m) :
    3^m*x+(3^m-2^m) ≤ 2^s*z := by
  have q := minimum x s
  unfold OddCharge.base OddCharge.top at q
  rw [L.1,e] at q
  have p := Nat.pow_le_pow_left (by decide : 2≤3) m
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairLine.line, #[`GuardPeakClock.loss]),
      (`ForestPairLine.minimum, #[`OddCharge.update,`ForestGateFiber.oddCount]),
      (`ForestPairLine.lower, #[`ForestPairLine.minimum,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestPairLine

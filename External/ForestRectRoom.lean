import ForestDeltaResult

namespace ForestRectRoom
open ForestGateFamily

theorem room {n k t e : ℕ} (h : 2^128≤n) (K : k≤height n/3) (T : 53*height n/100≤t)
    (E : e<2^(90*height n/1000000)) : 3^k*(e+2)<2^t := by
  have size := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at size
  let d := k/63+1
  have a : 3^k≤2^(100*d) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (show k≤63*d by unfold d; omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^63≤2^100) _
  have b : e+2≤2^(90*height n/1000000+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (90*height n/1000000)
    omega
  apply (Nat.mul_le_mul a b).trans_lt
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold d;omega)

open Lean in
run_cmd do
  let n := `ForestRectRoom.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`Nat.pow_le_pow_left,`Nat.pow_lt_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRectRoom

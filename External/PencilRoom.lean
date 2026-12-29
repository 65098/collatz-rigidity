import PhaseDensity
import StripLines

namespace PencilRoom
open PhaseDensity StripLines StripClock IslandLadderLog

theorem room {h : ℕ} (l : 2^128≤h) :
    denom h * lossFactor h * span h * 2^(span h+1) * 2^(h/4) ≤ 2^(h/2) := by
  have s := StripSpan.small l
  let m := h/16+1
  have b := StripSpan.cubic (h/16) (by omega)
  have d : denom h ≤ 2^(h/16) := by
    unfold denom PhaseMatching.count
    refine le_trans (Nat.mul_le_mul (show 8*(2*span h+1)≤16*m by unfold m; omega)
      (Nat.pow_le_pow_left (show h+1≤16*m by unfold m; omega) 2)) ?_
    apply le_trans _ b
    change _ ≤ 2^40*m^3
    rw [show 16*m*(16*m)^2=4096*m^3 by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  have e : lossFactor h * span h ≤ 2^(h/16) := by
    unfold lossFactor
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
      (show 2*span h ≤ m by unfold m; omega)
      (show 2*(12*step h+5) ≤ 16*m by unfold m; omega)) (show span h≤m by unfold m; omega)) ?_
    apply le_trans _ b
    change _ ≤ 2^40*m^3
    rw [show m*(16*m)*m=16*m^3 by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [mul_assoc (denom h) (lossFactor h)]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul d e))).trans
  rw [← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `PencilRoom.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`StripSpan.small, `StripSpan.cubic, `PhaseDensity.denom, `StripLines.lossFactor] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end PencilRoom

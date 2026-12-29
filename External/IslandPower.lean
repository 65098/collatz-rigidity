import ActivePower
import GuardArmJoint
import IslandFinite

namespace IslandPower
open GateTest GuardRunStack Filter

/-- The two adjacent gaps are measured after h+1 steps. -/
def threshold (a b h : ℕ) := ActiveWalk.window a b (h+1)

theorem grows {a b : ℕ} (l : 9*b < a) (p : 0 < b) :
    Tendsto (threshold a b) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^(k*a))] with h hh
  have hk : k*a ≤ (h+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero h)).mpr (hh.trans (Nat.le_succ h))
  unfold threshold ActiveWalk.window
  apply le_trans (Nat.lt_two_pow_self (n := k)).le
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (hk.trans (Nat.le_mul_of_pos_left _ p))

theorem deep {a b : ℕ} (l : 9*b < a) (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (GuardArmJoint.Keep (threshold a b) M Z)) :=
  GuardArmRange.transfer _ (IslandJoint.wide bad M Z room (threshold a b)
    (ActiveWalk.shiftedPower l)) GuardArmRange.tilt

/-- One shell works simultaneously for every finite clock depth. -/
theorem peaks {a b : ℕ} (l : 9*b < a) (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (C H : ℕ) :
    ∃ h ≥ H, ∀ d : ℕ, C*2^h < h^2*IslandFinite.count (threshold a b h) h d :=
  IslandFinite.widePeaks bad (threshold a b) (ActiveWalk.shiftedPower l) C H

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandPower.grows, #[`IslandPower.threshold]),
      (`IslandPower.deep, #[`ActiveWalk.shiftedPower, `IslandJoint.wide, `GuardArmRange.transfer]),
      (`IslandPower.peaks, #[`ActiveWalk.shiftedPower, `IslandFinite.widePeaks]),
      (`ActiveWalk.shiftedPower, #[`ActiveWalk.power]),
      (`ActiveWalk.power, #[`ActiveWalk.blocks])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandPower

import LandingRefined

namespace LandingRate
open Real LandingSpan LandingDeviation IslandPortRatioFutureTail PortResidualMask
open IslandPortRatioRelayFiber LandingLinear DensityDescent

theorem levelBound {s : ℕ} (a : 2^40 ≤ s) : level (bits s) ≤ s^19 := by
  have t := clocks a
  have g : steps (bits s) ≤ s^2 := t.trans (by nlinarith)
  have u : bits s+1 ≤ s^2 := le_trans (by unfold steps;omega) g
  unfold level fee
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 u)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left g 3)) u)
      (Nat.pow_le_pow_left u 4))).trans
  convert Nat.mul_le_mul_right (s^18) (show 16 ≤ s by omega) using 1 <;> ring

theorem rate {s : ℕ} (a : 2^40 ≤ s) :
    (span s:ℝ) ≤ 3000 * √((s:ℝ) * log s) := by
  have v : 16 ≤ (s:ℝ) := by exact_mod_cast (by omega : 16 ≤ s)
  have lg : (1:ℝ) / 2 ≤ log s := by
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at r
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ s by linarith)]
  have nz (n : ℕ) : 0 < level n := by unfold level fee steps; positivity
  have p := log_le_log (by exact_mod_cast nz (bits s) : 0 < (level (bits s):ℝ))
    (show (level (bits s):ℝ) ≤ (s:ℝ)^19 by exact_mod_cast levelBound a)
  rw [log_pow] at p
  push_cast at p
  have tc := clocks a
  unfold steps at tc
  have n : (bits s:ℝ) ≤ 3*s := by exact_mod_cast (by omega : bits s ≤ 3*s)
  let w := √((s:ℝ)*log s)
  have l : 0 ≤ log s := by linarith
  have u : w^2 = (s:ℝ)*log s := Real.sq_sqrt (by positivity)
  have o : 1 ≤ w := by
    have j := mul_le_mul v lg (by norm_num) (by positivity)
    have k : 0 ≤ w := Real.sqrt_nonneg _
    nlinarith
  have bound : radius (bits s) (level (bits s)) ≤ 11*w := by
    apply sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    linarith only [u,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) (bits s)),
      mul_le_mul_of_nonneg_right n l, mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) l]
  have m := Nat.ceil_lt_add_one (show 0 ≤ 25*radius (bits s) (level (bits s)) by
    unfold radius; positivity)
  change (span s:ℝ) ≤ 3000*w
  unfold span error
  push_cast
  linarith only [bound,o,m]

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
      (`LandingDeviation.segment, #[`DensityDescent.regular,`PortResidualDrop.drop]),
      (`LandingSpan.bounded, #[`LandingSpan.near,`LandingDeviation.clock]),
      (`LandingConcentration.row, #[`LandingSpan.bounded,`LandingWidth.width]),
      (`LandingConcentration.normalized, #[`LandingConcentration.total,`LandingConcentration.tail]),
      (`LandingRefined.layer, #[`LandingConcentration.normalized,`LandingSupport.control]),
      (`LandingRefined.compare, #[`LandingRefined.sumCost]),
      (`LandingRefined.sufficient, #[`LandingRefined.estimate,`DensityFast.sufficient]),
      (`LandingRate.rate, #[`LandingRate.levelBound,`LandingSpan.span])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end LandingRate

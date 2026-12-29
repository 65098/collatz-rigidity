import ForestPairs
import ActiveSurvival

namespace ForestFraction
open GuardSourceTower ForestPairs Classical
noncomputable section

def heavy (h w a : ℕ) := (DepthPool.pool h).filter fun x => 2^w ≤ a*(hits h w x).card
def heavyFamily (w a h : ℕ) := heavy h w a

theorem count (h w a : ℕ) :
    (heavy h w a).card * 2^w ≤
      a * PrimitiveRoots.tally (SummitResidue.Bad (h+1+w)) (2^(h+1+w)) := by
  apply le_trans _ (Nat.mul_le_mul_left a
    (ForestPairs.count h w (heavy h w a) (Finset.filter_subset _ _)))
  rw [Finset.mul_sum,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x u => (Finset.mem_filter.mp u).2

theorem cap : ∃ C : ℝ, 0≤C ∧ ∀ h w a r : ℕ, 1≤r → h+1+w=r^2 →
    mass (heavyFamily w a) h ≤ C*a/r := by
  obtain ⟨C,p,f⟩ := ActiveWalk.allBad
  refine ⟨C,p,fun h w a r g e => ?_⟩
  have rp : (0:ℝ)<r := by exact_mod_cast g
  rw [le_div_iff₀ rp]
  apply le_trans _ (mul_le_mul_of_nonneg_right (f r g) (Nat.cast_nonneg a))
  unfold mass heavyFamily
  rw [mul_comm _ (r:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [← e,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    pow_add,mul_comm _ (a:ℝ),mul_comm ((2:ℝ)^(h+1)),← mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right (2^(h+1)) (count h w a)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFraction.count, #[`ForestPairs.count, `Finset.sum_le_sum]),
      (`ForestFraction.cap, #[`ForestFraction.count, `ActiveWalk.allBad])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end ForestFraction

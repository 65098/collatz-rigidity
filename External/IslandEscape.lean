import GuardRunIsland
import Proofs.IslandGap
import OrbitBirthPeaks

namespace IslandEscape
open GateTest PrimitiveRoots OrbitBirth GuardRunIsland

noncomputable def activeRate (R : ℕ → ℕ) (m : ℕ) : ℝ :=
  (tally (AdjacentSmall.active (R m) (m+1)) (2^(m+1)) : ℝ) / 2^(m+1)

def safe (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (m t : ℕ) : Prop :=
  (((2^m ≤ t ∧ Island t) ∧ free M Z m (2*t-1)) ∧ free M Z m (2*t)) ∧
    free M Z m (2*t+1)

noncomputable def count (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (R : ℕ → ℕ) (m : ℕ) :=
  tally (fun t => safe M Z m t ∧ IslandGap.Wide (R m) m t) (2*2^m)

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ m, M m≤2^(m/4))
    (R : ℕ → ℕ) (s : Summable (activeRate R)) :
    ¬Summable (fun m : ℕ => (count M Z R m : ℝ)/2^m) := by
  intro hs
  apply GuardRunIsland.deep bad M Z room
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ (hs.add (s.mul_left 2))
  intro m
  have u : (triple M Z m : ℝ) ≤ (count M Z R m : ℝ) +
      (tally (AdjacentSmall.active (R m) (m+1)) (2^(m+1)) : ℝ) := by
    exact_mod_cast IslandGap.split (R m) m (safe M Z m) (fun _ p => p.1.1.1)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  simp only [activeRate,add_div,pow_succ (2:ℝ)]
  field_simp
  linarith

theorem peaks (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ m, M m≤2^(m/4))
    (R : ℕ → ℕ) (s : Summable (activeRate R)) (C H : ℕ) :
    ∃ m≥H, C*2^m < m^2*count M Z R m := by
  have d : ¬Summable (OrbitBirthSeries.rate (fun n => count M Z R n.log2)) := by
    unfold OrbitBirthSeries.rate
    simpa only [Nat.log2_two_pow] using deep bad M Z room R s
  simpa only [Nat.log2_two_pow] using OrbitBirthPeaks.almost d C H

open Lean in
run_cmd do
  let env ← getEnv
  for (n, deps) in #[(`IslandEscape.deep, #[`GuardRunIsland.deep, `IslandGap.split]),
      (`IslandEscape.peaks, #[`IslandEscape.deep, `OrbitBirthPeaks.almost])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do
        throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end IslandEscape

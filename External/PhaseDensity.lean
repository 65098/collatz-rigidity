import GuardMatchPower
import PhaseMatching

namespace PhaseDensity
open GateTest GuardClockSix StripMesh GuardClockBands GuardClockMeshCut
open GuardMatchPower

def denom (h : ℕ) := PhaseMatching.count h*(h+1)^2

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∃ T : Finset ℕ, T⊆zone k ∧
      δ≤costOf T ∧ δ*k.sqrt≤T.card ∧
      (∀ h∈T, 2^128≤h ∧ ∃ S : Finset (ℕ × ℕ), PhaseMatching.Single h S ∧
        2^(h/2)<denom h*S.card) ∧
      ∀ h∈T, ∀ j∈T, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,pos,f⟩ := PhaseMatching.forced bad
  obtain ⟨K,g⟩ := f (GuardMatchPower.fee 1 2) (fun h => by unfold GuardMatchPower.fee; positivity)
    (GuardMatchPower.paid (by norm_num) (by norm_num))
  refine ⟨δ,pos,max K (2^128),fun k a e => ?_⟩
  obtain ⟨T,u,v,w,t,z⟩ := g k (le_of_max_le_left a) e
  refine ⟨T,u,v,w,?_,z⟩
  intro h m
  have j := (Finset.mem_Ico.mp (u m)).1
  have l : 2^128 ≤ h := by omega
  obtain ⟨S,r,d⟩ := t h m
  refine ⟨l,S,r,?_⟩
  have q := d.trans_le (GuardMatchPower.compare (StripSpan.half l).1.1 le_rfl _)
  unfold GuardMatchPower.fee relative at q
  have b := lt_of_mul_lt_mul_left q (by positivity)
  rw [Real.rpow_two, div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at b
  unfold denom
  rw [mul_right_comm]
  exact_mod_cast b

open Lean in
run_cmd do
  let n := `PhaseDensity.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`PhaseMatching.forced, `GuardMatchPower.paid, `GuardMatchPower.compare,
      `StripSpan.half] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end PhaseDensity

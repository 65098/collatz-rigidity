import ScaleMatching

namespace ScaleFloor
open ScaleMatching GuardClockThin GuardClockReuse GuardClockBands GuardClockMeshCut
open IslandLadderLog StripClock StripClockCost GuardRunStack GateTest StripMesh
noncomputable section

def charge (h n m : ℕ) : ℝ :=
  (6*step h+2:ℝ)*(span h:ℝ)*(2*(m:ℝ) / 2^n)/(h-n).sqrt

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      ∀ h∈S, 0<rate keep h ∧ ∀ n, Fits h n →
        ∃ M : Finset (ℕ × ℕ), Matching h n M ∧ b h < charge h n M.card := by
  obtain ⟨δ,p,f⟩ := GuardClockThin.unavoidable bad
  refine ⟨δ,p,fun b l s => ?_⟩
  obtain ⟨K,g⟩ := f b l s
  refine ⟨K,fun k a e => ?_⟩
  obtain ⟨S,u,v,w,t⟩ := g k a e
  refine ⟨S,u,v,w,fun h m => ⟨(t h m).1,fun n q => ?_⟩⟩
  obtain ⟨M,r,c,y⟩ := ScaleMatching.existsMatching q
  refine ⟨M,r,((t h m).2 n q c).trans_le ?_⟩
  unfold expense charge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right y (by positivity)) (by positivity)) (by positivity)

open Lean in
run_cmd do
  let n := `ScaleFloor.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardClockThin.unavoidable, `ScaleMatching.existsMatching,
      `ScaleMatching.Matching, `ScaleFloor.charge] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end
end ScaleFloor

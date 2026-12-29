import GuardClockSix
import ScaleFloor

namespace DisjointMatching
open GuardClockSix GuardClockThin ScaleMatching GuardClockReuse GuardClockMeshCut
open GateTest StripMesh GuardClockBands GuardRunStack StripClockCost ScaleFloor

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      (∀ h∈S, Fits h (h/2) ∧ 0<rate keep h ∧
        ∃ M : Finset (ℕ × ℕ), Matching h (h/2) M ∧ b h < charge h (h/2) M.card) ∧
      ∀ h∈S, ∀ j∈S, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,f⟩ := GuardClockSix.disjoint bad
  refine ⟨δ,p,fun b l s => ?_⟩
  obtain ⟨K,g⟩ := f b l s
  refine ⟨K,fun k a e => ?_⟩
  obtain ⟨S,u,v,w,t,z⟩ := g k a e
  refine ⟨S,u,v,w,?_,z⟩
  intro h m
  obtain ⟨r,i,o⟩ := t h m
  obtain ⟨M,q,c,y⟩ := ScaleMatching.existsMatching r
  refine ⟨r,i,M,q,(o c).trans_le ?_⟩
  unfold expense charge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right y (by positivity)) (by positivity)) (by positivity)

open Lean in
run_cmd do
  let n := `DisjointMatching.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardClockSix.disjoint, `GuardClockSix.Used, `ScaleMatching.existsMatching,
      `ScaleMatching.Matching, `ScaleFloor.charge] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end DisjointMatching

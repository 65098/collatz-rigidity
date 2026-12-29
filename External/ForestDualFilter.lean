import StripGateDual
import ForestDualGate

namespace ForestDualFilter
open StripGateClock StripGatePixel GateTest FloorVisits CrossScale Clock24
open IslandLadderMass IslandPortLowShare GuardRunStack Finset Classical StripGateDual
noncomputable section

def joint (S : ℕ → Finset ℕ) (j : ℕ) := S j ∩ both j

theorem retain {S : ℕ → Finset ℕ} (s : ∀ j, S j ⊆ Good j)
    (v : ¬Summable (scaled S)) : ¬Summable (scaled (joint S)) := by
  intro a
  apply v
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (a.add (paid.mul_left 4))
  intro h
  let U := (range (2*2^h)).filter (exceptional h)
  have b : S h ⊆ joint S h ∪ (U.image Nat.pred) := by
    intro x m
    by_cases e : exceptional h (x+1)
    · have r := room (s h m)
      rw [pow_succ'] at r
      exact mem_union_right _ (mem_image.mpr ⟨x+1,mem_filter.mpr ⟨mem_range.mpr r,e⟩,rfl⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨m,mem_filter.mpr ⟨s h m,e⟩⟩)
  have c : ((S h).card:ℝ) ≤ ((joint S h).card:ℝ)+(U.card:ℝ) := by
    exact_mod_cast (card_le_card b).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have u := cost (fun _ => U) h
  simp only [rate,StripLaw.count]
  rw [← mul_div_assoc]
  apply le_trans _ (add_le_add le_rfl u)
  unfold scaled
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)

end

open Lean in
run_cmd do
  let n := `ForestDualFilter.retain
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandLadderMass.paid, `StripGateDual.room, `StripGateClock.cost] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestDualFilter

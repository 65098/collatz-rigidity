import FinalGoal
import IslandLadderMass
import LadderTail

namespace LadderGoal
open GuardArmStrip GuardRunStack Filter CollatzGoal

def depth (T : ℕ) := (5*T+22)/23

theorem vanishing (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ T in atTop, ∀ L, LadderTail.tailMass T L < ε :=
  LadderTail.vanishing IslandLadderMass.paid ε p

theorem split (T L : ℕ) :
    total T L = mass T L (depth T) + LadderTail.tailMass T L := by
  have u : depth T ≤ T+2 := by unfold depth; omega
  unfold total mass LadderTail.tailMass
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono u) ?_ ?_
  · intro h e
    simp only [Finset.mem_sdiff, Finset.mem_range,depth] at e
    simp [show 5*T ≤ 23*h by omega,rate]
  · intro h e
    simp only [Finset.mem_range,depth] at e
    simp [show ¬5*T ≤ 23*h by omega]

/-- The remaining sum ranges exactly over h with 23*h < 5*T. -/
theorem criterion :
    FinalBound ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, mass T L (depth T) ≤ C := by
  rw [← CollatzGoal.criterion, GuardArmStrip.criterion]
  constructor
  · rintro ⟨C,f⟩
    refine ⟨C,f.mono ?_⟩
    rintro T ⟨L,u⟩
    rw [split] at u
    have z : 0 ≤ LadderTail.tailMass T L := by
      unfold LadderTail.tailMass
      apply Finset.sum_nonneg
      intro h _
      split
      · unfold rate; positivity
      · exact le_rfl
    exact ⟨L,by linarith⟩
  · rintro ⟨C,f⟩
    refine ⟨C+1,(f.and_eventually (vanishing 1 (by norm_num))).mono ?_⟩
    rintro T ⟨⟨L,u⟩,v⟩
    exact ⟨L,by rw [split]; exact add_le_add u (v L).le⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LadderGoal.vanishing, #[`LadderTail.vanishing, `IslandLadderMass.paid]),
      (`LadderGoal.split, #[`Finset.sum_subset_zero_on_sdiff, `LadderGoal.depth]),
      (`LadderGoal.criterion, #[`CollatzGoal.criterion, `GuardArmStrip.criterion,
        `LadderGoal.split, `LadderGoal.vanishing])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end LadderGoal

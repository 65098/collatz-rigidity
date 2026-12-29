import GuardFastLength

namespace ForestQuarter
open IslandPortQuarterPool Filter

def clock (A h : ℕ) := h + A*(widthAt (h+1)+2)+2

theorem cut_mono : Monotone cut := by
  apply monotone_nat_of_le_succ
  intro m
  unfold cut
  apply Nat.sub_le_sub_right
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  let n := 2^m/(2*(m+1))
  have a : n*(2*(m+1))≤2^m := Nat.div_mul_le_self _ _
  rw [pow_succ]
  exact (Nat.mul_le_mul_left n (show 2*(m+1+1)≤2*(m+1)*2 by omega)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a)

theorem monotone (A : ℕ) : Monotone (clock A) := by
  intro h j l
  have m : (h+1).log2 ≤ (j+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero j)).mpr
      ((Nat.log2_self_le (Nat.succ_ne_zero h)).trans (Nat.succ_le_succ l))
  exact Nat.add_le_add_right (Nat.add_le_add l
    (Nat.mul_le_mul_left A (Nat.add_le_add_right (cut_mono (Nat.div_le_div_right m)) _))) _

theorem sufficient (K : ℕ→ℕ→ℕ→ℕ) (A : ℕ) {R : ℝ} (b : 0≤R)
    (v : ForestFast.late K (clock A) R) : CollatzGoal.FinalBound := by
  apply GuardFastWindow.sufficient K (monotone A) b (le_refl 0) v A 0
  apply Eventually.frequently
  exact Eventually.of_forall fun _ h _ _ x e => by
    refine ⟨0,by simp,?_⟩
    simp only [mul_zero,add_zero]
    apply GuardFastLength.short _ (ForestWindowGrid.sub _ _)
    have g := (ForestFast.gap K e).1.1
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left A (by omega)) _) _

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestQuarter.monotone, #[`ForestQuarter.cut_mono, `Nat.le_log2]),
      (`ForestQuarter.sufficient, #[`ForestQuarter.monotone, `GuardFastWindow.sufficient,
        `GuardFastLength.short, `ForestFast.gap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestQuarter

import IslandPortRatioFineResult
namespace ForestQuietBudget
open ForestGateFamily IslandPortRatioPoolWord

theorem budget {n : ℕ} (a : 2^128≤n) :
    height n/20000+1≤cut n ∧
    (height n/20000+2)*4+87*height n/100+0<IslandPortRatioFinePack.budget n 3 ∧
    86*height n/100+8*(n+1)+1≤87*height n/100 := by
  have e : 10000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  unfold IslandPortRatioFinePack.budget IslandPortRatioFinePack.large IslandPortRatioFine.step cut
  unfold height at *
  omega

open Lean in
run_cmd do
  let n := `ForestQuietBudget.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioFinePack.budget,`ForestGateFamily.height,`IslandPortRatioPoolWord.cut] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietBudget

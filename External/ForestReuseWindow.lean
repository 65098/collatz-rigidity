import ForestTriEarlyResult

namespace ForestReuseWindow
open Clock24 CrossScale Finset

theorem window {X : ℕ→ℕ} {q s d j : ℕ} {W : Finset ℕ} (N : W.Nonempty)
    (H : ∀ v∈W,∃ i<s,0<odds (X q) i ∧ odds (run (X q) i) (s+d-i)=j ∧
      ∃ b,i≤b ∧ b<s ∧ run (X v) b%2≠run (X q) b%2) :
    ∃ i<s,0<odds (X q) i ∧ odds (run (X q) i) (s+d-i)=j ∧
      ∀ v∈W,run (X v) i%2^(s-i)≠run (X q) i%2^(s-i) := by
  choose! f F using H
  obtain ⟨w,Y,m⟩ := exists_min_image W f N
  refine ⟨f w,(F w Y).1,(F w Y).2.1,(F w Y).2.2.1,?_⟩
  intro v V e
  obtain ⟨b,l,u,g⟩ := (F v V).2.2.2
  have r := (m v V).trans l
  have t : b-f w<s-f w := by omega
  have a := (ForestMixedPrefix.prefix e _ t.le).2 t
  rw [←shifted,←shifted,Nat.add_sub_of_le r] at a
  exact g a

open Lean in
run_cmd do
  let n := `ForestReuseWindow.window
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.exists_min_image,`ForestMixedPrefix.prefix,``shifted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReuseWindow

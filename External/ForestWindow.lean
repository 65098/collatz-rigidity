import IslandPortLocalMass

namespace ForestWindow
open ForestReturn IslandPortReturn IslandPortThin Classical
open IslandPortLocalMass (early)
noncomputable section

def rest (E : ℕ → Finset ℕ) (T : ℕ → ℕ) (j : ℕ) := early T j \ E j

theorem cutoff {E : ℕ → Finset ℕ} {T : ℕ → ℕ} {h x : ℕ} (p : x∈base h) (w r H : ℕ) :
    volume (rest E T) (h+w) (x+2^(h+1)*r) H ≤
    volume (rest E T) (h+w) (x+2^(h+1)*r) (T h) := by
  let u := fun N => (Finset.range N).filter fun j => h+w≤j
  let f := fun j => ((fiber (rest E T) (h+w) (x+2^(h+1)*r) j).card:ℝ)/2^(j-(h+w))
  have a : ∑ j∈u H, f j = ∑ j∈(u H).filter (fun j => j<T h), f j := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j m
    split
    · rfl
    rename_i b
    have z : fiber (rest E T) (h+w) (x+2^(h+1)*r) j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y t
      obtain ⟨v,e⟩ := Finset.mem_filter.mp t
      obtain ⟨q,n⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp v).1
      have := (Finset.mem_filter.mp m).2
      exact n (Finset.mem_filter.mpr ⟨q,h,by omega,by omega,by rw [IslandPortLocalMass.rem p e]; exact p⟩)
    simp [f,z]
  apply a.le.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j m
    obtain ⟨s,t⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,(Finset.mem_filter.mp s).2⟩
  · intro j _ _; unfold f;positivity

end

open Lean in
run_cmd do
  let n := `ForestWindow.cutoff
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`IslandPortLocalMass.rem, `ForestWindow.rest] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWindow

import ScaleMatching

namespace MatchingClass

/-- A largest nonempty color class inherits the matching and retains
at least a D-th of its edges. -/
theorem extract {h n D : ℕ} {M : Finset (ℕ × ℕ)}
    (m : ScaleMatching.Matching h n M) (p : M.Nonempty) (f : ℕ × ℕ → Fin D) :
    ∃ S : Finset (ℕ × ℕ), S ⊆ M ∧ ScaleMatching.Matching h n S ∧
      M.card ≤ D*S.card ∧ ∃ e ∈ S, ∀ x ∈ S, f x = f e := by
  let F (b : Fin D) := M.filter (fun x => f x = b)
  obtain ⟨b,hb,best⟩ := Finset.exists_max_image (M.image f) (fun i => (F i).card) (p.image f)
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
  have sub : F (f e) ⊆ M := Finset.filter_subset _ _
  refine ⟨F (f e),sub,⟨fun x hx => m.1 x (sub hx),m.2.1.mono sub,m.2.2.mono sub⟩,
    ?_,e,Finset.mem_filter.mpr ⟨he,rfl⟩,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  calc
    M.card = ∑ i ∈ M.image f, (F i).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (fun _ hx => Finset.mem_image_of_mem f hx)
    _ ≤ (M.image f).card • (F (f e)).card := Finset.sum_le_card_nsmul _ _ _ best
    _ ≤ D * (F (f e)).card := by
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (M.image f))

open Lean in
run_cmd do
  let n := `MatchingClass.extract
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`Finset.card_eq_sum_card_fiberwise, `Finset.exists_max_image] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end MatchingClass

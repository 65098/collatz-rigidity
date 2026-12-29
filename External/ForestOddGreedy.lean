import ForestOddFamily

namespace ForestOddGreedy
open Finset

theorem select {S : Finset ℕ} {R : ℕ → ℕ → Prop} [DecidableRel R]
    (sym : ∀ x y,R x y → R y x) (refl : ∀ x,R x x) (M : ℕ)
    (h : ∀ x∈S,(S.filter (R x)).card ≤ M) :
    ∃ V⊆S,S.card≤V.card*M ∧ ∀ x∈V,∀ y∈V,x≠y → ¬R x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,X⟩ := e
      let T := S \ S.filter (R x)
      have sub : T ⊆ S := sdiff_subset
      have out : x∉T := fun I => (mem_sdiff.mp I).2 (mem_filter.mpr ⟨X,refl x⟩)
      have apart (y) (Y : y∈T) : ¬R x y :=
        fun E => (mem_sdiff.mp Y).2 (mem_filter.mpr ⟨sub Y,E⟩)
      have strict : T ⊂ S := ⟨sub,fun s => out (s X)⟩
      obtain ⟨V,v,m,g⟩ := ih T strict (fun y Y =>
        (card_le_card (filter_subset_filter _ sub)).trans (h y (sub Y)))
      refine ⟨insert x V,insert_subset X (v.trans sub),?_,?_⟩
      · rw [card_insert_of_notMem (fun I => out (v I)),Nat.succ_mul]
        exact (card_le_card_sdiff_add_card (s:=S) (t:=S.filter (R x))).trans
          (Nat.add_le_add m (h x X))
      intro i I j J ne
      rcases mem_insert.mp I with rfl|U
      · exact apart j (v ((mem_insert.mp J).resolve_left ne.symm))
      rcases mem_insert.mp J with rfl|W
      · exact fun E => apart i (v U) (sym _ _ E)
      exact g i U j W ne
    rw [not_nonempty_iff_eq_empty.mp e]
    exact ⟨∅,by simp⟩

open Lean in
run_cmd do
  let n := `ForestOddGreedy.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.strongInductionOn,`Finset.card_le_card_sdiff_add_card,`Finset.card_insert_of_notMem] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestOddGreedy

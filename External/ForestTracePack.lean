import IslandPortPostFork

namespace ForestTracePack
open IslandPortPostFork Finset Classical

theorem pack {F : Finset ℕ} {p d R B : ℕ} {A : Finset ℕ → Prop}
    (pick : ∀ Z : Finset ℕ, Z.card≤B → ∃ T ⊆ F, T.card=p ∧ Disjoint T Z ∧ A T)
    (cost : d*(R*p*d*fee d)≤B) :
    ∃ f : ℕ → Finset ℕ, (∀ i<R, f i⊆F ∧ (f i).card=p ∧ A (f i)) ∧
    ∀ i<R, ∀ j<R, i≠j → Disjoint ((f i).biUnion (trace d)) ((f j).biUnion (trace d)) := by
  induction R with
  | zero => exact ⟨fun _ => ∅,by simp⟩
  | succ R ih =>
    obtain ⟨f,g,h⟩ := ih (le_trans (by gcongr; omega) cost)
    let U := (range R).biUnion fun i => (f i).biUnion (trace d)
    have size : U.card ≤ R*p*d := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (p*d) (fun i hi => ?_)).trans_eq
      · rw [smul_eq_mul,card_range,mul_assoc]
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ d (fun _ _ => card_image_le.trans (card_range _).le)).trans_eq
      rw [smul_eq_mul,(g i (mem_range.mp hi)).2.1]
    let Z := F.filter fun x => ¬Disjoint (trace d x) U
    have small : Z.card ≤ B := by
      apply (price F U d).trans
      apply le_trans _ cost
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (size.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ R)))))
    obtain ⟨T,s,c,b,a⟩ := pick Z small
    have sep (i : ℕ) (l : i<R) : Disjoint (T.biUnion (trace d)) ((f i).biUnion (trace d)) := by
      apply disjoint_left.mpr
      intro v hv hv'
      obtain ⟨x,hx,m⟩ := mem_biUnion.mp hv
      exact disjoint_left.mp b hx (mem_filter.mpr ⟨s hx,fun q =>
        disjoint_left.mp q m (mem_biUnion.mpr ⟨i,mem_range.mpr l,hv'⟩)⟩)
    refine ⟨fun i => if i=R then T else f i,?_,?_⟩
    · intro i hi
      by_cases u : i=R
      · simp only [if_pos u]; exact ⟨s,c,a⟩
      simp only [if_neg u]; exact g i (by omega)
    intro i hi j hj ij
    by_cases u : i=R <;> by_cases v : j=R
    · omega
    · simp only [if_pos u,if_neg v]; exact sep j (by omega)
    · simp only [if_neg u,if_pos v]; exact (sep i (by omega)).symm
    simp only [if_neg u,if_neg v]
    exact h i (by omega) j (by omega) ij

open Lean in
run_cmd do
  let n := `ForestTracePack.pack
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortPostFork.price, `Finset.card_biUnion_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestTracePack

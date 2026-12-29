import GuardPeelClock

namespace ForestMultiPath
open GuardPeelClock IslandPortRealMenu GuardPeelSpread GuardMissEnergy GuardMissPair
open Finset CrossScale Classical

theorem select {I : Finset (ℕ × ℕ)} {F : ℕ × ℕ → Finset ℕ} {D r : ℕ}
    (d : 384≤D) (r0 : 0<r) (u : r≤M D) (b : I.card*r≤M D)
    (a : ∀ i∈I, 6*M D^5 < (F i).card) :
    ∃ f : ℕ × ℕ → ℕ, (∀ i∈I, f i∈F i) ∧
      ∀ i∈I, ∀ j∈I, i≠j → Disjoint (path (M D) r (f i)) (path (M D) r (f j)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul] at b
    have l : I.card*r≤M D := ((Nat.lt_add_of_pos_right r0).trans_le b).le
    obtain ⟨f,s,g⟩ := ih l (fun j hj => a j (mem_insert_of_mem hj))
    let Z := I.biUnion (fun j => path (M D) r (f j))
    have c : Z.card≤M D := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ r (fun j _ => card_image_le.trans
        ((card_filter_le ..).trans (card_range _).le))).trans
      rwa [smul_eq_mul]
    obtain ⟨x,h,v⟩ := not_subset.mp (show ¬F i⊆menu D Z from
      fun m => (a i (mem_insert_self ..)).not_ge
        ((card_le_card m).trans (IslandPortFanUnion.menuBound d c)))
    have q : ∀ j∈I, Disjoint (path (M D) r x) (path (M D) r (f j)) := by
      intro j hj
      apply disjoint_left.mpr
      intro z p w
      obtain ⟨k,hk,rfl⟩ := mem_image.mp p
      obtain ⟨k0,k1⟩ := mem_filter.mp hk
      exact v (IslandPortRealMenu.mem ((mem_range.mp k0).trans_le u) k1
        (mem_biUnion.mpr ⟨j,hj,w⟩))
    have old : ∀ j∈I, Function.update f i x j = f j := fun j hj =>
      Function.update_of_ne (show j≠i from fun e => hi (e ▸ hj)) _ _
    refine ⟨Function.update f i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [Function.update_self]
      rw [old j hj]
      exact s j hj
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|mj <;> rcases mem_insert.mp hk with rfl|mk
    · contradiction
    · rw [Function.update_self,old k mk]
      exact q k mk
    · rw [old j mj,Function.update_self]
      exact (q j mj).symm
    rw [old j mj,old k mk]
    exact g j mj k mk ne

open Lean in
run_cmd do
  let n := `ForestMultiPath.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortFanUnion.menuBound, `IslandPortRealMenu.mem] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestMultiPath

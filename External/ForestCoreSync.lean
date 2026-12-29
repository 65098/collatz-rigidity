import GuardDualSync

namespace ForestCoreSync
open GuardDualSync GuardDualTable Finset Classical IslandPortGateDest
variable {n : ℕ}

theorem extract (D : ℕ → Data n) {N : ℕ} (h : ∀ i<N, Ok (D i))
    (q : ∀ i<N, ∀ k<N, i≠k → apart (D i) (D k)) :
    ∃ S⊆range N, Matrix S D ∧ N≤S.card*cost n := by
  let V := fun c => (range N).filter (fun i => key (D i)=c)
  letI : Nonempty (Slot n) := ⟨⟨0,by unfold M;omega⟩⟩
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u {i} (v : i∈V c) := mem_range.mp (mem_filter.mp v).1
  refine ⟨V c,filter_subset _ _,⟨fun i v => h _ (u v),fun i v k w =>
    decode (h _ (u v)) (h _ (u w)) ((mem_filter.mp v).2.trans (mem_filter.mp w).2.symm),
    fun i v k w => q _ (u v) _ (u w)⟩,?_⟩
  have sub : range N ⊆ univ.biUnion V := fun i v =>
    mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rwa [card_range,card_univ,size,smul_eq_mul,mul_comm] at z

theorem matching {S : Finset ℕ} {D : ℕ → Data n} (m : Matrix S D) (j k : Fin (n+1)) :
    Set.InjOn (fun i => (D i).z j) S ∧ Set.InjOn (fun i => (D i).v k) S := by
  constructor
  · intro i u l w e
    by_contra ne
    exact (m.2.2 i u l w ne j j).1 (congrArg (dest n) e)
  intro i u l w e
  by_contra ne
  exact (m.2.2 i u l w ne k k).2.2 e

theorem edges {S : Finset ℕ} {D : ℕ → Data n} (m : Matrix S D) (j k : Fin (n+1)) :
    let E := S.image fun i => ((D i).z j, (D i).v k)
    E.card=S.card ∧ Set.InjOn Prod.fst (E:Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (E:Set (ℕ × ℕ)) := by
  obtain ⟨a,b⟩ := matching m j k
  refine ⟨card_image_of_injOn (fun _ u _ w e => a u w (congrArg Prod.fst e)),?_,?_⟩
  · intro p u q v e
    obtain ⟨i,h,rfl⟩ := mem_image.mp u
    obtain ⟨l,s,rfl⟩ := mem_image.mp v
    rw [a h s e]
  intro p u q v e
  obtain ⟨i,h,rfl⟩ := mem_image.mp u
  obtain ⟨l,s,rfl⟩ := mem_image.mp v
  rw [b h s e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreSync.extract, #[`GuardDualSync.size, `GuardDualSync.decode]),
      (`ForestCoreSync.matching, #[`GuardDualSync.Matrix, `IslandPortGateDest.dest]),
      (`ForestCoreSync.edges, #[`ForestCoreSync.matching, `Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreSync

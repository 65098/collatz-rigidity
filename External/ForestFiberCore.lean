import ForestLotDigits

namespace ForestFiberCore
open Finset Classical

theorem core {ι : Type} [Fintype ι] (V : Finset ℕ) (Y : ι → ℕ → ℕ)
    (B m : ℕ) {r : ℕ} (b : ∀ j,∀ i∈V,Y j i≤B) (p : Fintype.card ι*(B+1)*m+r<V.card) :
    ∃ U⊆V,r<U.card ∧ ∀ j,∀ i∈U,m<(U.filter fun k => Y j k=Y j i).card := by
  let cost := fun S : Finset ℕ => ∑ j, (S.image (Y j)).card
  have start : cost V*m+r < V.card := by
    apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ _) _) p
    calc
      cost V ≤ ∑ _j : ι, (B+1) := by
        apply sum_le_sum
        intro j _
        rw [←card_range (B+1)]
        exact card_le_card (image_subset_iff.mpr fun i h => mem_range.mpr (Nat.lt_succ_of_le (b j i h)))
      _ = _ := by simp
  clear b p
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have enough : r<V.card := by omega
    by_cases done : ∀ j,∀ i∈V,m<(V.filter fun k => Y j k=Y j i).card
    · exact ⟨V,Subset.rfl,enough,done⟩
    push Not at done
    obtain ⟨j,i,I,small⟩ := done
    let A := V.filter fun k => Y j k=Y j i
    let W := V \ A
    have sub : W⊆V := sdiff_subset
    have drop : W ⊂ V := ⟨sub,fun e => (mem_sdiff.mp (e I)).2 (mem_filter.mpr ⟨I,rfl⟩)⟩
    have strict : W.image (Y j) ⊂ V.image (Y j) := by
      refine ⟨image_subset_image sub,?_⟩
      intro t
      obtain ⟨k,h,e⟩ := mem_image.mp (t (mem_image_of_mem _ I))
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨sub h,e⟩)
    have down : cost W < cost V := by
      apply sum_lt_sum
      · exact fun k _ => card_le_card (image_subset_image sub)
      exact ⟨j,mem_univ _,card_lt_card strict⟩
    have next : cost W*m+r<W.card := by
      have z := (Nat.add_le_add_right (Nat.mul_le_mul_right m down) r).trans_lt start
      rw [Nat.succ_mul] at z
      have c : W.card=V.card-A.card := card_sdiff_of_subset (filter_subset ..)
      change A.card≤m at small
      omega
    obtain ⟨U,u,h⟩ := ih W drop next
    exact ⟨U,u.trans sub,h⟩

open Lean in
run_cmd do
  let n := `ForestFiberCore.core
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.strongInductionOn, `Finset.sum_lt_sum, `Finset.card_lt_card, `Finset.card_sdiff_of_subset] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestFiberCore

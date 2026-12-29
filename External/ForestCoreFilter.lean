import StripGateCore
import ForestDualFilter

namespace ForestCoreFilter
open ForestDualFilter StripGateClock StripGateAvoid StripGateCore StripGateBridge
open ForestGateUniversal Finset Classical
noncomputable section

def clean (S : ℕ → Finset ℕ) (j : ℕ) := joint S j \ loss deleted j

theorem retain {S : ℕ → Finset ℕ} (s : ∀ j, S j ⊆ Good j)
    (v : ¬Summable (scaled S)) : ¬Summable (scaled (clean S)) := by
  intro a
  apply ForestDualFilter.retain s v
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _
    (a.add (StripGateAvoid.paid StripGateCore.small))
  intro j
  have sub : joint S j ⊆ clean S j ∪ loss deleted j := by
    intro x m
    by_cases e : x∈loss deleted j
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,e⟩)
  unfold scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sub).trans (card_union_le _ _))) (by positivity)) (by positivity)

theorem inside {S : ℕ → Finset ℕ} {x h n k z v : ℕ} (m : x∈clean S h) (p : InBlock h n)
    (a : 5000≤n) (q : InBlock k n) (l : k<h) (e : bridge n h k x z v) :
    (z,v)∈core n h k := by
  by_contra b
  have d : (z,v)∈deleted n h k := by
    refine mem_sdiff.mpr ⟨?_,b⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (colors e).1),
      mem_range.mpr (Nat.lt_succ_of_le (colors e).2.1)⟩,x,e⟩
  apply (mem_sdiff.mp m).2
  have j : ∃ i, 5000 ≤ i ∧ InBlock h i := ⟨n,a,p⟩
  rw [loss,dif_pos j,ForestGateUniversal.unique j.choose_spec.2 p]
  exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    mem_filter.mpr ⟨e.1,z,v,d,e⟩⟩

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreFilter.retain, #[`ForestDualFilter.retain,`StripGateAvoid.paid,`StripGateCore.small]),
      (`ForestCoreFilter.inside, #[`StripGateBridge.colors,`ForestGateUniversal.unique,
        `StripGateAvoid.loss,`StripGateCore.deleted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreFilter

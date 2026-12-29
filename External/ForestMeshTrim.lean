import ForestShareMesh

namespace ForestMeshTrim
open Filter StripMesh GateTest IslandPortLowShare ForestLiveRate Finset
noncomputable def weight (S : Finset ℕ) (j : ℕ) : ℝ :=
  ((S.card:ℝ)/(livePool j).card)/(1+(j.sqrt:ℝ))

theorem adaptive (bad : ∃ x, 0<x ∧ ¬Converges x) (E : ℕ → ℕ → Finset ℕ)
    (tiny : ∀ δ : ℝ, 0<δ → ∀ᶠ k in atTop, Good k →
      (∑ i ∈ range (width k), weight (E k (k+1+i)) (k+1+i)) < δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ k in atTop, Good k →
      ε ≤ ∑ i ∈ range (width k), weight (kept (k+1+i) \ E k (k+1+i)) (k+1+i) := by
  obtain ⟨c,p,u⟩ := ForestShareMesh.forced bad
  have e : 0<c/2 := by positivity
  refine ⟨c/2,e,?_⟩
  filter_upwards [u,tiny _ e] with k w t
  intro g
  have row (j : ℕ) : ratio j/(1+(j.sqrt:ℝ)) ≤
      weight (kept j \ E k j) j + weight (E k j) j := by
    unfold ratio weight
    rw [← add_div,← add_div,← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    have a : kept j ⊆ (kept j \ E k j) ∪ E k j := by
      intro x hx
      by_cases r : x ∈ E k j
      · exact mem_union_right _ r
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,r⟩)
    exact (card_le_card a).trans (card_union_le _ _)
  have v := (w g).trans (Finset.sum_le_sum
    (s:=range (width k)) (fun i _ => row (k+1+i)))
  rw [Finset.sum_add_distrib] at v
  linarith only [v,t g]

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (E : ℕ → Finset ℕ)
    (paid : Summable (fun j => weight (E j) j)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ k in atTop, Good k →
      ε ≤ ∑ i ∈ range (width k), weight (kept (k+1+i) \ E (k+1+i)) (k+1+i) := by
  apply adaptive bad (fun _ => E)
  intro δ d
  obtain ⟨N,f⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (fun j => weight (E j) j)).eventually (gt_mem_nhds d))
  filter_upwards [eventually_ge_atTop N] with k l
  intro _
  have s := ((summable_nat_add_iff (k+1)).mpr paid).sum_le_tsum
    (range (width k)) (fun _ _ => by unfold weight; positivity)
  simpa only [Nat.add_comm (k+1)] using s.trans_lt (f (k+1) (by omega))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMeshTrim.adaptive, #[`ForestShareMesh.forced, `ForestMeshTrim.weight]),
      (`ForestMeshTrim.forced, #[`ForestMeshTrim.adaptive, `tendsto_sum_nat_add])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMeshTrim

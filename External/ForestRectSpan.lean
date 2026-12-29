import ForestRectStrip
import ForestRectEnergy

namespace ForestRectSpan
open Finset ForestRectStrip ForestRectEnergy

theorem span (t p : ℕ) (h c : ℤ) (N : (boxes (allowed t p) h c).Nonempty) :
    3*((3:ℤ)^p-2^p+|h|+|c|+((boxes (allowed t p) h c).card:ℤ)-1)≤(2:ℤ)^t*p := by
  let S := boxes (allowed t p) h c
  have single (v : ℤ) (V:v∈allowed t p) :
      (3:ℤ)^p-2^p≤v ∧ 3*v≤(2:ℤ)^t*p := by
    obtain ⟨m,l⟩ := mem_filter.mp V
    refine ⟨?_,l⟩
    obtain ⟨x,X,rfl⟩ := mem_image.mp m
    have w := ForestPairLine.minimum x (t-1)
    unfold OddCharge.base OddCharge.top at w
    rw [(mem_filter.mp X).2] at w
    unfold ForestDeltaError.err
    have r : (3:ℤ)^p*x+3^p≤2^(t-1)*(CrossScale.run x (t-1):ℤ)+2^p := by exact_mod_cast w
    omega
  have corners (v) (V:v∈S) := by
    obtain ⟨a,b⟩ := mem_filter.mp V
    obtain ⟨i,j⟩ := mem_filter.mp a
    obtain ⟨k,l⟩ := mem_filter.mp b
    exact And.intro (single _ i) (And.intro (single _ j) (And.intro (single _ k) (single _ l)))
  have A := corners _ (S.min'_mem N)
  have B := corners _ (S.max'_mem N)
  have sub : S ⊆ Icc (S.min' N) (S.max' N) :=
    fun v V => mem_Icc.mpr ⟨min'_le S v V,le_max' S v V⟩
  have L := card_le_card sub
  rw [Int.card_Icc] at L
  have pos : 0<S.card := card_pos.mpr N
  have order := min'_le S _ (max'_mem S N)
  change 3*((3:ℤ)^p-2^p+|h|+|c|+(S.card:ℤ)-1)≤(2:ℤ)^t*p
  rw [abs_eq_max_neg,abs_eq_max_neg, max_def,max_def]
  split_ifs <;> omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectSpan.span, #[`ForestPairLine.minimum,`Int.card_Icc])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectSpan

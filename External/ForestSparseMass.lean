import GuardPeelRank
import ForestLocalMass
namespace ForestSparseMass
open GuardMissEnergy GuardTwinEnergy GuardBloomCost GuardSourceTower GuardMissPeel
open GuardWalkVolume GuardMissBulk ForestMenuResidual Finset Classical
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => ForestCombined.P K A C Z
open GuardPeelRank GuardPeelSpread GuardMissPair

theorem bound : ∃ B : ℝ, 0≤B ∧ ∀ (T : Finset ℕ) (q : ℕ), T.card≤q^2 →
    ∑ j∈T, mass Q j ≤ 8*capital D*(rate D q+B) := by
  obtain ⟨B,b,h⟩ := GuardMissInduced.cap K A C Z D
  refine ⟨B,b,fun T q c => ?_⟩
  let H := T.sup id + 1
  let U := fun i => (Q i).filter (fun _ => i∈T)
  let V : Selection := fun _ _ => ∅
  have v : valid K A C Z H V := by
    intro j _ y _
    simp [V,ForestMenuExtract.Covers]
  have r : 0≤rate D q := by have := GuardWalkRich.pos D; unfold rate; positivity
  have s : ∀ i, U i ⊆ Q i := fun _ => filter_subset _ _
  have g := ForestLocalMass.good K A C Z
  apply le_trans _ (h H V v U (fun i => (s i).trans (ForestCombined.sub K A C Z i)) _ r)
  unfold total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ range H from fun _ m => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) m)))
    (fun _ _ _ => by unfold mass; positivity))
  apply sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,min_le_of_right_le ?_⟩
  by_contra! e
  have l := GuardPeelRank.rank D U V i x (fun j y m => g.1 j y (s j m)) (g.2 i x hx) H q e
  apply l.not_ge
  apply le_trans _ c
  apply card_le_card
  intro j m
  have p : 0<(states U V i x j).card :=
    (Nat.two_pow_pos _).trans_le (mem_filter.mp (mem_filter.mp m).1).2
  obtain ⟨_,f⟩ := card_pos.mp p
  obtain ⟨_,a,_⟩ := mem_image.mp f
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1).2

open Lean in
run_cmd do
  let n := `ForestSparseMass.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardPeelRank.rank, `GuardMissInduced.cap, `ForestLocalMass.good] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestSparseMass

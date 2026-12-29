import IslandPortGapLane
import StripVolume

namespace ForestDelay
open ActiveWalk StripWidths GuardSourceTower IslandPortReturn
open ActiveWalk.Sharp.IslandPortGapTail

noncomputable def cost (D : Budget) (s : S) :=
  14*(50*psi s+(D.B+100)*29*height D s)

theorem row (D : Budget) {x : ℕ} {s : S} (a : front 0 x s) (K U H : ℕ) (p : 1≤U) :
    (U:ℝ)*(∑ j∈(Finset.range H).filter (fun j => U^2≤j),
      ((fiber (StripVolume.low K) 0 x j).card:ℝ)/2^j) ≤ cost D s*((K:ℝ)+1)^2 := by
  let V := (Finset.range H).filter fun j => U^2≤j
  let f := fun j => j-U^2
  have z : Set.InjOn f (V : Set ℕ) := by
    intro j b l c eq
    have := (Finset.mem_filter.mp b).2
    have := (Finset.mem_filter.mp c).2
    unfold f at eq;omega
  have r : V.image f ⊆ Finset.range H := by
    intro n d
    obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp d
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp b).1))
  let G := fun n => tree (flag K) (U^2+n) s
  apply le_trans _ (show _ ≤ cost D s*((K:ℝ)+1)^2 from atSquare D K U p s)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ (Sharp.delay D K H _ s)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=G) r
    (fun n _ _ => nonneg (fun v => by unfold flag;split <;> norm_num) _ _))
  rw [Finset.sum_image z]
  apply Finset.sum_le_sum
  intro j e
  unfold G f
  rw [Nat.add_sub_of_le (Finset.mem_filter.mp e).2]
  simpa only [zero_add] using StripVolume.lowFlag a K j

theorem bound : ∃ C:ℝ, 0≤C ∧ ∀ K U H : ℕ, 1≤U →
    (U:ℝ)*(∑ j∈(Finset.range H).filter (fun j => U^2≤j),
      mass (StripVolume.low K) j) ≤ C*((K:ℝ)+1)^2 := by
  obtain ⟨D⟩ := existsBudget
  have f : front 0 0 (1,2) := Or.inl ⟨rfl,by decide⟩
  have g : front 0 1 (1,-1) := Or.inr ⟨rfl,by decide⟩
  let C := (cost D (1,2)+cost D (1,-1))/2
  refine ⟨max 0 C,le_max_left _ _,fun K U H p => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg _))
  let S := StripVolume.low K
  let V := (Finset.range H).filter fun j => U^2≤j
  let A := fun x => ∑ j∈V, ((fiber S 0 x j).card:ℝ)/2^j
  have b : ∑ j∈V, mass S j ≤ (A 0 + A 1)/2 := by
    unfold A
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have u : S j ⊆ fiber S 0 0 j ∪ fiber S 0 1 j := by
      intro y m
      simp [fiber,m]
      omega
    unfold mass
    rw [← add_div,← Nat.cast_add,div_div,pow_succ]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card u).trans (Finset.card_union_le _ _))) (by positivity)
  apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg U)).trans
  unfold A V S C
  linarith only [row D f K U H p,row D g K U H p]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDelay.row, #[`StripVolume.lowFlag, `ActiveWalk.Sharp.delay, `ActiveWalk.Sharp.IslandPortGapTail.atSquare]),
      (`ForestDelay.bound, #[`ForestDelay.row, `ActiveWalk.existsBudget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDelay

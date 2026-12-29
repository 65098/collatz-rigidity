import ForestRectSpectrum

namespace ForestRectEnergy
open Finset

def pairs (A : Finset ℤ) (h : ℤ) := A.filter fun v=>v+h∈A

def boxes (A:Finset ℤ) (h c : ℤ) := pairs (pairs A h) c

theorem energy (A C:Finset ℤ) (h : ℤ) :
    (∑ c∈C,(boxes A h c).card)≤(pairs A h).card^2 := by
  let B := pairs A h
  have row (v : ℤ) : (C.filter fun c => v+c∈B).card ≤ B.card := by
    apply card_le_card_of_injOn (fun c => v+c)
    · exact fun c I => (mem_filter.mp I).2
    exact fun _ _ _ _ eq => add_left_cancel eq
  change (∑ c∈C, (B.filter fun v => v+c∈B).card) ≤ B.card^2
  simp_rw [card_filter]
  rw [sum_comm,sq,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v _
  simpa only [card_filter] using row v

theorem lose {A:Finset ℤ} {h:ℤ} (N:A.Nonempty) (H:h≠0) :
    (pairs A h).card<A.card := by
  apply card_lt_card
  refine ⟨filter_subset ..,?_⟩
  intro s
  rcases lt_or_gt_of_ne H with l|l
  · have v := min'_le A _ (mem_filter.mp (s (min'_mem A N))).2
    omega
  · have v := le_max' A _ (mem_filter.mp (s (max'_mem A N))).2
    omega

theorem gap {A:Finset ℤ} {h c:ℤ} (H:h≠0) (D:c≠0) (N:(boxes A h c).Nonempty) :
    (boxes A h c).card+2≤A.card := by
  have p : (pairs A h).Nonempty := N.mono (filter_subset ..)
  have a : A.Nonempty := p.mono (filter_subset ..)
  have u := lose p D
  have v := lose a H
  unfold boxes
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectEnergy.energy, #[`Finset.card_le_card_of_injOn,`Finset.sum_comm]),
      (`ForestRectEnergy.lose, #[`Finset.card_lt_card,`Finset.min'_le,`Finset.le_max']),
      (`ForestRectEnergy.gap, #[`ForestRectEnergy.lose])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectEnergy

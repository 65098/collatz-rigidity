import IslandPortRatioFutureJoint

namespace ForestStablePack
open Finset

theorem pack {S : Finset ℕ} {z : ℕ → ℕ} {d w : ℕ}
    (sep : ∀ i∈S,∀ j∈S,i≠j → z i+d<z j ∨ z j+d<z i)
    (near : ∀ i∈S,∀ j∈S,z i≤z j+w) : (S.card-1)*(d+1)≤w := by
  by_cases e : S.Nonempty
  · obtain ⟨m,M,l⟩ := S.exists_min_image z e
    let f := fun i => (z i-z m)/(d+1)
    have lt (i j) (I : i∈S) (a : z i+d<z j) : f i < f j := by
      have b := l i I
      have p : z i-z m+(d+1) ≤ z j-z m := by omega
      have u := Nat.div_le_div_right (c:=d+1) p
      rw [Nat.add_div_right _ (by omega)] at u
      exact u
    have c : S.card ≤ (range (w/(d+1)+1)).card := by
      apply card_le_card_of_injOn f
      · intro i I
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.sub_le_iff_le_add'.mpr (near i I m M))))
      intro i I j J h
      by_contra ne
      rcases sep i I j J ne with a|a
      · exact (lt i j I a).ne h
      exact (lt j i J a).ne h.symm
    rw [card_range] at c
    exact (Nat.le_div_iff_mul_le (by omega : 0<d+1)).mp (Nat.sub_le_iff_le_add.mpr c)
  simp [not_nonempty_iff_eq_empty.mp e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestStablePack.pack, #[`Finset.exists_min_image,`Finset.card_le_card_of_injOn,`Nat.add_div_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestStablePack

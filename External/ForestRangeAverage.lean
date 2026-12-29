import ForestTwinHits

namespace ForestRangeAverage
open Finset ForestTwinHits ForestTwinCells

local instance (x y s l : ℕ) : Decidable (ForestTwinShift.Meet x y s l) := by
  unfold ForestTwinShift.Meet
  infer_instance

theorem average (D k s l a : ℕ) :
    (∑ x∈range (2^s),(hits x (D+x) k s l a).card)=2^a*(cells 0 D s l).card := by
  have col (v : ℕ) :
      (∑ x∈range (2^s),if v%2^s∈cells x (D+x) s l then 1 else 0)=(cells 0 D s l).card := by
    let f := fun x : ℕ => (x+v)%2^s
    have inj : Set.InjOn f (range (2^s)) := by
      intro x X y Y E
      have g : x%2^s=y%2^s := Nat.ModEq.add_right_cancel' v E
      rwa [Nat.mod_eq_of_lt (mem_range.mp X),Nat.mod_eq_of_lt (mem_range.mp Y)] at g
    have perm : (range (2^s)).image f=range (2^s) :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ => mem_range.mpr
        (Nat.mod_lt _ (Nat.two_pow_pos _))) (card_image_of_injOn inj).ge
    have sub : cells 0 D s l⊆range (2^s) := by unfold cells; apply filter_subset
    calc
      _ = ∑ x∈range (2^s),if f x∈cells 0 D s l then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        have e : v%2^s∈cells x (D+x) s l ↔ (x+v)%2^s∈cells 0 D s l := by
          rw [ForestTwinCells.mem,ForestTwinCells.mem,zero_add,add_assoc]
        exact if_congr e rfl rfl
      _ = ∑ x∈(range (2^s)).image f,if x∈cells 0 D s l then 1 else 0 := (sum_image (f:=fun x => if x∈cells 0 D s l then 1 else (0:ℕ)) inj).symm
      _ = _ := by
        rw [perm,←card_filter]
        congr 1
        ext x
        exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  unfold hits; simp only [card_filter]
  rw [sum_comm]
  simp only [col,sum_const,smul_eq_mul,card_range]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangeAverage.average, #[`ForestTwinCells.mem,`Finset.sum_image,`Finset.sum_comm])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangeAverage

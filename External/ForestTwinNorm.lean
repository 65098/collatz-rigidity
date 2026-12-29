import ForestTwinCells

namespace ForestTwinNorm
open ForestTwinCells ForestTwinShift Finset
local instance (x y s l : ℕ) : Decidable (Meet x y s l) := by unfold Meet; infer_instance

theorem translate (x y s l a : ℕ) : (cells (x+a) (y+a) s l).card ≤ (cells x y s l).card := by
  apply card_le_card_of_injOn (fun v => (a+v)%2^s)
  · intro v V
    change (a+v)%2^s∈cells x y s l
    rw [ForestTwinCells.mem,←add_assoc,←add_assoc]
    exact (mem_filter.mp V).2
  intro v V w W E
  have p := mem_range.mp (mem_filter.mp V).1
  have q := mem_range.mp (mem_filter.mp W).1
  have e : Nat.ModEq (2^s) (a+v) (a+w) := E
  have r : v%2^s=w%2^s := Nat.ModEq.add_left_cancel' a e
  rwa [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at r

theorem ordered (a b s l : ℕ) : (cells a (b+a) s l).card=(cells 0 b s l).card := by
  apply le_antisymm (by simpa using translate 0 b s l a)
  let c := 2^s*a-a
  have e : a+c=2^s*a := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have g := translate a (b+a) s l c
  rw [add_assoc,e] at g
  apply le_trans _ g
  apply card_le_card
  intro v V
  obtain ⟨r,p⟩ := mem_filter.mp V
  apply mem_filter.mpr
  refine ⟨r,?_⟩
  rw [zero_add] at p
  rw [add_comm (2^s*a) v,add_right_comm b,ForestTwinShift.shift]
  exact p

theorem norm (x y s l : ℕ) : (cells x y s l).card=(cells 0 (Nat.dist x y) s l).card := by
  rcases le_total x y with h|h
  · have e := ordered x (Nat.dist x y) s l
    rwa [show Nat.dist x y+x=y by unfold Nat.dist; omega] at e
  have e := ordered y (Nat.dist x y) s l
  rw [show Nat.dist x y+y=x by unfold Nat.dist; omega] at e
  have swap : cells x y s l=cells y x s l := by
    ext v
    simp only [cells,mem_filter,Meet]
    constructor
    · rintro ⟨r,a,b,c,d⟩
      exact ⟨r,b,a,c.symm,fun j J => (d j J).symm⟩
    · rintro ⟨r,a,b,c,d⟩
      exact ⟨r,b,a,c.symm,fun j J => (d j J).symm⟩
  rwa [swap]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinNorm.translate, #[`ForestTwinCells.mem,`Finset.card_le_card_of_injOn]),
      (`ForestTwinNorm.ordered, #[`ForestTwinNorm.translate,`ForestTwinShift.shift]),
      (`ForestTwinNorm.norm, #[`ForestTwinNorm.ordered,`ForestTwinCells.cells])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinNorm

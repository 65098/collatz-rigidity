import StripInverse
import IslandPortFresh

namespace ForestImage
open IslandPortDeadline Clock24 CrossScale
variable {H w Q d h x r j : ℕ} {A : Finset ℕ}

theorem injective (p : Group H w Q d h x r j A) (side : ℕ) :
    Set.InjOn (fun y => run (y+side) (h+1+w)) (A : Set ℕ) := by
  intro y a z b e
  let i := h+1+w
  have u : (y+side)%2^i = (z+side)%2^i := Nat.ModEq.add_right side
    (((p.2.2.2 y a).2.1).trans (p.2.2.2 z b).2.1.symm : y ≡ z [MOD 2^i])
  have eq (v : ℕ) : run v i = run (v%2^i) i + 3^odds (v%2^i) i*(v/2^i) := by
    have f := (DeepFork.shadow (v%2^i) (v/2^i) i).2
    rwa [Nat.mod_add_div] at f
  change run (y+side) i = run (z+side) i at e
  rw [eq (y+side),eq (z+side),u] at e
  have t := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)
  have s := Nat.mod_add_div (y+side) (2^i)
  rw [u,t,Nat.mod_add_div] at s
  exact Nat.add_right_cancel s.symm

theorem bound (p : Group H w Q d h x r j A) (side m : ℕ) :
    2^(j-(h+w)) < (A.image (fun y => run (y+side) (h+1+w+m))).card *
      (8*2^((17*m+23)/24)) * (j-(h+w)+1)^2 := by
  let f := fun y => run (y+side) (h+1+w)
  let Y := A.image (fun y => run (y+side) (h+1+w+m))
  have s (z : ℕ) : (A.filter fun y => f y=z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y a u b
    obtain ⟨ay,fy⟩ := Finset.mem_filter.mp a
    obtain ⟨au,fu⟩ := Finset.mem_filter.mp b
    exact injective p side ay au (fy.trans fu.symm)
  have k := StripInverse.capacity s m Y
  rw [one_mul] at k
  apply p.2.2.1.trans_le
  apply Nat.mul_le_mul_right
  apply le_trans _ k
  apply Finset.card_le_card
  intro y a
  exact Finset.mem_filter.mpr ⟨a,Finset.mem_image.mpr ⟨y,a,shifted _ _ _⟩⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestImage.injective, #[`DeepFork.shadow]),
      (`ForestImage.bound, #[`ForestImage.injective, `StripInverse.capacity, `Clock24.shifted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestImage

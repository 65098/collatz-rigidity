import ForestOddRigid

-- Relational refinement of ForestOddOverlap.overlap.

namespace ForestOddGoodOverlap
open Finset

theorem overlap {W : Finset ℕ} (f g : ℕ → ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (G d e k : ℕ)
    (inj : Set.InjOn (fun x => (f x,g x)) W) (hg : ∀ x∈W,g x<G)
    (D : ∀ x∈W,d≤(W.filter fun y=>f y=f x ∧ R x y).card) (x : ℕ) (X : x∈W)
    (E : e≤(W.filter fun y=>g y=g x).card) (big : G*k<e*(d-1)) :
    ∃ z<G,z≠g x ∧ k<(W.filter fun y=>g y=g x ∧ ∃ w∈W,f w=f y ∧ g w=z ∧ R y w).card := by
  let V := W.filter fun y => g y=g x
  let U := (range G).erase (g x)
  let link := fun y z => ∃ w∈W, f w=f y ∧ g w=z ∧ R y w
  have row (y) (Y : y∈V) : d-1 ≤ (U.filter (link y)).card := by
    let A := W.filter fun w => f w=f y ∧ R y w
    have eq : (A.image g).card=A.card := by
      apply card_image_of_injOn
      intro w W' v V' eq
      obtain ⟨a,b⟩ := mem_filter.mp W'
      obtain ⟨c,d'⟩ := mem_filter.mp V'
      exact inj a c (Prod.ext (b.1.trans d'.1.symm) eq)
    apply le_trans _ (card_le_card (show (A.image g).erase (g x) ⊆ U.filter (link y) from by
      intro z Z
      obtain ⟨ne,M⟩ := mem_erase.mp Z
      obtain ⟨w,I,rfl⟩ := mem_image.mp M
      obtain ⟨a,b⟩ := mem_filter.mp I
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_range.mpr (hg w a)⟩,w,a,b.1,rfl,b.2⟩))
    have t := D y (mem_filter.mp Y).1
    change d≤A.card at t
    by_cases hx : g x ∈ A.image g
    · rw [card_erase_of_mem hx,eq]
      exact Nat.sub_le_sub_right t _
    rw [erase_eq_of_notMem hx,eq]
    omega
  by_contra! fail
  apply big.not_ge
  calc
    e*(d-1) ≤ V.card*(d-1) := Nat.mul_le_mul_right _ E
    _ ≤ ∑ y∈V,(U.filter (link y)).card := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum row
    _ = ∑ z∈U,(V.filter fun y => link y z).card := by
      simp_rw [card_filter]
      rw [sum_comm]
    _ ≤ U.card*k := by
      rw [←smul_eq_mul,←sum_const]
      apply sum_le_sum
      intro z Z
      obtain ⟨ne,M⟩ := mem_erase.mp Z
      simpa only [V,link,filter_filter] using fail z (mem_range.mp M) ne
    _ ≤ G*k := Nat.mul_le_mul_right _ (by
      rw [show U=(range G).erase (g x) from rfl,card_erase_of_mem (mem_range.mpr (hg x X)),card_range]
      omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddGoodOverlap.overlap, #[`Finset.card_image_of_injOn,`Finset.sum_comm])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddGoodOverlap

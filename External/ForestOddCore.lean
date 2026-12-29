import ForestOddLinear

namespace ForestOddCore
open Finset

private theorem degree {V W : Finset ℕ} (f g : ℕ → ℕ) (d e : ℕ)
    (w : W⊆V)
    (maximal : ∀ U⊆V, U.card+d*(W.image f).card+e*(W.image g).card ≤
      W.card+d*(U.image f).card+e*(U.image g).card) (x : ℕ) (X : x∈W) :
    d≤(W.filter fun y => f y=f x).card := by
  let B := W.filter fun y => f y=f x
  let U := W \ B
  have sub : U⊆W := sdiff_subset
  have strict : U.image f ⊂ W.image f := by
    refine ⟨image_mono f sub,?_⟩
    intro h
    obtain ⟨y,Y,p⟩ := mem_image.mp (h (mem_image_of_mem f X))
    exact (mem_sdiff.mp Y).2 (mem_filter.mpr ⟨sub Y,p⟩)
  have L := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (card_lt_card strict))
  rw [Nat.mul_succ] at L
  have R := Nat.mul_le_mul_left e (card_le_card (image_mono g sub))
  have M := maximal U (sub.trans w)
  have C : W.card≤U.card+B.card := card_le_card_sdiff_add_card
  change d≤B.card
  omega

theorem core {V : Finset ℕ} (f g : ℕ → ℕ) (F G d e : ℕ)
    (hf : ∀ x∈V,f x<F) (hg : ∀ x∈V,g x<G) (big : 2*(F*d+G*e)<V.card) :
    ∃ W⊆V,V.card<2*W.card ∧ ∀ x∈W,d≤(W.filter fun y=>f y=f x).card ∧
      e≤(W.filter fun y=>g y=g x).card := by
  let score (U : Finset ℕ) : ℤ := (U.card : ℤ) - ↑(d*(U.image f).card) - ↑(e*(U.image g).card)
  obtain ⟨W,I,h⟩ := exists_max_image V.powerset score ⟨V,mem_powerset.mpr (Subset.refl _)⟩
  have w := mem_powerset.mp I
  have maximal (U) (u : U⊆V) : U.card+d*(W.image f).card+e*(W.image g).card ≤
      W.card+d*(U.image f).card+e*(U.image g).card := by
    have m := h U (mem_powerset.mpr u)
    unfold score at m
    omega
  refine ⟨W,w,?_,fun x X => ⟨degree f g d e w maximal x X,degree g f e d w ?_ x X⟩⟩
  · have p : (V.image f).card ≤ F :=
      (card_le_card (image_subset_iff.mpr fun x X => mem_range.mpr (hf x X))).trans (card_range F).le
    have q : (V.image g).card ≤ G :=
      (card_le_card (image_subset_iff.mpr fun x X => mem_range.mpr (hg x X))).trans (card_range G).le
    have m := maximal V (Subset.refl _)
    have l := Nat.mul_le_mul_left d p
    have r := Nat.mul_le_mul_left e q
    rw [mul_comm F,mul_comm G] at big
    omega
  intro U u
  have := maximal U u
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (``degree, #[`Finset.card_lt_card,`Finset.card_le_card_sdiff_add_card]),
      (`ForestOddCore.core, #[``degree,`Finset.exists_max_image])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddCore

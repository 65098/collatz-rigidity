import ForestPoolAvoid
import ForestPoolPack
import ForestPoolSize

namespace ForestPoolFamily
open GuardDualTable GuardDualSlope GuardLinkFan ForestGateFamily Finset Classical Filter GateTest
open StripNearTest StripPreSpan StripFuzzySpan
noncomputable section

structure Sample (n : ℕ) where
  U : Finset ℕ
  S : Finset ℕ
  D : ℕ → Data n
  W : Finset ℕ
variable {n : ℕ}
def valid (P : Sample n) := StripPoolClosed.Closed P.U P.S P.D ∧
    P.U.card≤StripPoolCharge.room n ∧ P.W⊆P.S ∧ P.W.card=N n
def points (P : Sample n) := (P.W ×ˢ (univ : Finset (Fin (n+1) × Bool))).image
  fun x => out (P.D x.1) x.2.1 x.2.2

theorem pick (a : 2^128≤n) (h : ∀ U, StripPoolClosed.Works n U)
    (U : Finset ℕ) (b : U.card≤StripPoolCharge.room n) :
    ∃ P : Sample n, valid P ∧ (points P).card≤N n*((n+1)*2) ∧
      ∀ y∈U,∀ z∈points P, (y∈shell n → z∈shell n → ¬Around y z (tol n)) := by
  obtain ⟨S,D,g⟩ := h (U ∩ shell n)
  have c : (U ∩ shell n).card≤StripPoolCharge.room n := (card_le_card inter_subset_left).trans b
  have r : StripRichClosed.Closed S D := g.1.1
  have m : N n≤S.card := r.1.1.1.1.1.1.1.1.2.2
  obtain ⟨W,s,t⟩ := le_card_iff_exists_subset_card.mp m
  refine ⟨⟨_,S,D,W⟩,⟨g,c,s,t⟩,?_,?_⟩
  · apply card_image_le.trans
    simp [card_product,t]
  intro y u z v
  obtain ⟨⟨i,j,k⟩,p,rfl⟩ := mem_image.mp v
  have q := ForestPoolAvoid.far a g c (s (mem_product.mp p).1) j k
  exact fun e _ => q.2 y (mem_inter.mpr ⟨u,e⟩) e

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ f : ℕ → Sample n, (∀ i<2^(height n/100), valid (f i)) ∧
      ∀ i<2^(height n/100),∀ j<2^(height n/100),i≠j →
        ∀ y∈points (f i),∀ z∈points (f j), ¬Around y z (tol n) := by
  apply ((StripPoolClosed.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨h,a⟩
  obtain ⟨f,p,q⟩ := ForestPoolPack.pack points valid (fun y z => y∈shell n → z∈shell n → ¬Around y z (tol n))
    (fun _ _ f y z e => f z y e.symm) _ _ _ (ForestPoolSize.cost a) (pick a h)
  have sub (i) (u : i<2^(height n/100)) : points (f i) ⊆ shell n := by
    intro z v
    obtain ⟨⟨x,j,k⟩,t,rfl⟩ := mem_image.mp v
    obtain ⟨g,b,s,_⟩ := p i u
    exact (ForestPoolAvoid.far a g b (s (mem_product.mp t).1) j k).1
  exact ⟨f,p,fun i u j v e y t z w => q i u j v e y t z w (sub i u t) (sub j v w)⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestPoolFamily.pick, #[`ForestPoolAvoid.far, `Finset.le_card_iff_exists_subset_card]),
      (`ForestPoolFamily.forced, #[`ForestPoolFamily.pick, `ForestPoolAvoid.far,
        `ForestPoolPack.pack, `ForestPoolSize.cost, `StripPoolClosed.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPoolFamily

import ForestPairResidue

namespace ForestPairCount
open Finset

theorem count {s p z b : ℕ} {W : Finset ℕ}
    (H : ∀ w∈W,∃ R≤b,R%2=1 ∧ (Nat.ModEq (3^p) (2^s*z) (2^s*w+R) ∨
      Nat.ModEq (3^p) (2^s*w) (2^s*z+R))) :
    (W.image fun w=>w%3^p).card ≤ 2*((b+1)/2) := by
  classical
  let V := W.image fun w=>w%3^p
  have pick : ∀ i : ↥V, ∃ w R : ℕ, w%3^p=i.val ∧ R≤b ∧ R%2=1 ∧
      (Nat.ModEq (3^p) (2^s*z) (2^s*w+R) ∨ Nat.ModEq (3^p) (2^s*w) (2^s*z+R)) := by
    intro i
    obtain ⟨w,u,e⟩ := mem_image.mp i.property
    obtain ⟨r,a,c,d⟩ := H w u
    exact ⟨w,r,e,a,c,d⟩
  choose w R E using pick
  let P := fun i => Nat.ModEq (3^p) (2^s*z) (2^s*w i+R i)
  let f : ↥V → Bool × Fin ((b+1)/2) := fun i =>
    (decide (P i), ⟨R i/2,by have := (E i).2.1; have := (E i).2.2.1; omega⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have e : P i ↔ P j := by simpa [f] using congrArg Prod.fst eq
    have g : R i/2=R j/2 := congrArg (fun x => x.2.val) eq
    have r : R i=R j := by have := (E i).2.2.1; have := (E j).2.2.1; omega
    apply Subtype.ext
    rw [←(E i).1,←(E j).1]
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left p |>.pow_right s)
    by_cases a : P i
    · have d := a.symm.trans (e.mp a)
      rw [r] at d
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) d
    · have d := (E i).2.2.2.resolve_left a
      rw [r] at d
      exact d.trans ((E j).2.2.2.resolve_left (mt e.mpr a)).symm
  simpa [V] using Fintype.card_le_of_injective f inj

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairCount.count, #[`Nat.ModEq.cancel_left_of_coprime,`Fintype.card_le_of_injective])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairCount

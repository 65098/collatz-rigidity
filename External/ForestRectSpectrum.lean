import ForestDeltaResult

namespace ForestRectSpectrum
open ForestDeltaError Finset CrossScale Clock24

def spec (t p : ℕ) : Finset ℤ :=
  ((range (2^t)).filter fun x => odds x t=p).image (fun x => err x t p)

theorem hit {x t p : ℕ} (O : odds x t=p) : err x t p∈spec t p := by
  have h := DeepFork.shadow (x%2^t) (x/2^t) t
  rw [Nat.mod_add_div,O] at h
  refine mem_image.mpr ⟨x%2^t,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),h.1.symm⟩,?_⟩
  have eq : (x:ℤ) = ↑(x%2^t)+(2:ℤ)^t*↑(x/2^t) := by exact_mod_cast (Nat.mod_add_div x (2^t)).symm
  unfold err
  rw [h.2,←h.1,eq]
  push_cast
  ring

theorem size (t p : ℕ) : (spec t p).card=t.choose p := by
  unfold spec
  rw [card_image_of_injOn]
  · rw [card_filter]
    simpa only [GuardSourceBinomial.delta,pow_zero,one_mul,zero_add,odds.eq_1,Nat.sub_zero]
      using GuardSourceBinomial.exactCount 0 0 t p
  intro x X y Y e
  change err x t p=err y t p at e
  unfold err at e
  have eq : 2^t*run x t+3^p*y=2^t*run y t+3^p*x := by
    exact_mod_cast (show (2:ℤ)^t*↑(run x t)+3^p*(y:ℤ)=2^t*↑(run y t)+3^p*(x:ℤ) by omega)
  have a := congrArg (fun z => z%2^t) eq
  simp only [Nat.mul_add_mod_self_left] at a
  have d : Nat.ModEq (2^t) y x := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow t p (by decide : Nat.Coprime 2 3)) a
  unfold Nat.ModEq at d
  rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp Y).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp X).1)] at d
  exact d.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectSpectrum.hit, #[`DeepFork.shadow,`Nat.mod_add_div]),
      (`ForestRectSpectrum.size, #[`Finset.card_image_of_injOn,`GuardSourceBinomial.exactCount,
        `Nat.ModEq.cancel_left_of_coprime])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectSpectrum

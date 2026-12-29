import ForestBandLate

namespace ForestBandFirst
open ForestGateFamily FloorVisits CrossScale ForestOddTight

theorem first {n x y u : ℕ} (_h : 2^128≤n)
    (L : Landing (2^gate n) x (run x u) u) (R : Landing (2^gate n) y (run y u) u)
    (E : run x u=run y u) (N : x≠y)
    (F : ∀ t≤u,run x t=run y t → u≤t+height n/50) :
    ∃ t<u, u≤t+height n/50 ∧ run x t=run y t ∧ (∀ s<t,run x s≠run y s) ∧
      3*2^gate n<2*run x t := by
  have ex : ∃ t, run x t=run y t := ⟨u,E⟩
  have m : ∃ t≤u,run x t=run y t ∧ ∀ s<t,run x s≠run y s :=
    ⟨Nat.find ex,Nat.find_min' ex E,Nat.find_spec ex,fun _ l => Nat.find_min ex l⟩
  obtain ⟨t,l,e,p⟩ := m
  cases t with
  | zero => exact (N e).elim
  | succ j =>
    have high : 3*2^gate n<2*run x (j+1) := by
      have a := L.2.2 j l
      have b := R.2.2 j l
      have d := p j (Nat.lt_succ_self j)
      rw [run,run] at e
      rw [run]
      unfold T at e ⊢
      split at e <;> split at e <;> split <;> omega
    have lt : j+1<u := by
      apply lt_of_le_of_ne l
      intro eq
      rw [eq] at high
      have := L.2.1
      omega
    exact ⟨j+1,lt,F _ l e,e,p,high⟩

open Lean in
run_cmd do
  let n := `ForestBandFirst.first
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Nat.find_min',`Nat.find_spec,`Nat.find_min,`CrossScale.run] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestBandFirst

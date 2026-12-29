import ForestMixedResult
namespace ForestMixedWitness
open Clock24 CrossScale

theorem witness {A : Finset ℕ} {X : ℕ → ℕ} {i k : ℕ} (h : ForestRadixResult.Three A X i k) :
    ∃ j∈A,X i%3^k=X j%3^k ∧ X i%3^(k+1)≠X j%3^(k+1) := by
  have low (j d : ℕ) (e : X j%3^(k+1)=X i%3^k+3^k*d) : X i%3^k=X j%3^k := by
    rw [←Nat.mod_mod_of_dvd (X j) (pow_dvd_pow 3 (Nat.le_succ k)),e]
    simp [Nat.add_mul_mod_self_left]
  obtain ⟨j,p,e⟩ := h 0 (by decide)
  obtain ⟨l,q,g⟩ := h 1 (by decide)
  by_cases a : X i%3^(k+1)=X j%3^(k+1)
  · refine ⟨l,q,low l 1 g,?_⟩
    rw [a,e,g,mul_one,mul_zero]
    have : 0<3^k := by positivity
    omega
  exact ⟨j,p,low j 0 e,a⟩

theorem earlier {x y t u : ℕ} (h : odds x t=odds y t) (l : u≤t) (e : run x u=run y u) :
    odds x u=odds y u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds,e] at h
  exact Nat.add_right_cancel h

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedWitness.witness, #[`ForestRadixResult.Three,`Nat.mod_mod_of_dvd]),
      (`ForestMixedWitness.earlier, #[`ChargeLanding.splitOdds,`Nat.add_right_cancel])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMixedWitness

import ForestPrefixCurve
import ForestPrefixMean
import ForestCombined

namespace ForestDepthRate
open GuardSourceTower GuardWalkVolume Finset

theorem scale {j i : ℕ} (p : i≤j/2) :
    1+(j.sqrt:ℝ) ≤ 2*(1+((j-i).sqrt:ℝ)) := by
  have a := Nat.lt_succ_sqrt (j-i)
  have b := Nat.sqrt_le j
  have c : 1+j.sqrt≤2*(1+(j-i).sqrt) := by
    have d : j ≤ 2*(j-i) := by omega
    have e : j.sqrt < 2*(1+(j-i).sqrt) := by
      by_contra! t
      have u := Nat.mul_le_mul t t
      nlinarith
    omega
  exact_mod_cast c

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ,
    mass DepthPool.pool j * (1+(j.sqrt:ℝ)) ≤ C := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨L,b,h⟩ := ForestPrefixMean.bound
  obtain ⟨E,e,f⟩ := ForestPrefixMean.pick
  have pos := GuardWalkRich.pos D
  refine ⟨2*(E+factor D*L),by positivity,fun j => ?_⟩
  obtain ⟨i,l,r⟩ := f (j/2)
  have t := ForestPrefixCurve.bound D (show i≤j by omega)
  have z := scale l
  have q : 1+(j.sqrt:ℝ) ≤ 2*((↑(j/2:ℕ):ℝ)+1) := by
    have a : 1+j.sqrt ≤ 2*(j/2+1) := by have := Nat.sqrt_le_self j; omega
    exact_mod_cast a
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0≤1+(j.sqrt:ℝ))).trans
  rw [add_mul, mul_add 2 E]
  apply add_le_add
  · have a := mul_le_mul_of_nonneg_left q (by unfold mass; positivity : 0≤mass StripLaw.except i)
    linarith only [a,r]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have a := mul_le_mul_of_nonneg_left (h i) pos.le
    have c := mul_le_mul_of_nonneg_right a (by positivity : 0≤1+(j.sqrt:ℝ))
    linarith only [c,mul_le_mul_of_nonneg_left z (by positivity : 0≤factor D*L)]

theorem uniform : ∃ C : ℝ, 0≤C ∧ ∀ (U : ℕ → Finset ℕ), (∀ j, U j ⊆ DepthPool.pool j) →
    ∀ j : ℕ, mass U j ≤ C/(1+(j.sqrt:ℝ)) := by
  obtain ⟨C,c,h⟩ := bound
  refine ⟨C,c,fun U s j => (le_div_iff₀ (by positivity)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (s j))) (by positivity)) (by positivity)).trans (h j)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDepthRate.scale, #[`Nat.sqrt_le, `Nat.lt_succ_sqrt]),
      (`ForestDepthRate.bound, #[`ForestPrefixMean.bound, `ForestPrefixMean.pick, `ForestPrefixCurve.bound, `ForestDepthRate.scale]),
      (`ForestDepthRate.uniform, #[`ForestDepthRate.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDepthRate

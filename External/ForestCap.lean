import ForestFill

namespace ForestCap
open GuardSourceGrid GuardBloomWindow

theorem cap : ∃ C : ℝ, 0≤C ∧ ∀ (h w d H r : ℕ) (S : Finset ℕ),
    S ⊆ rows (clip H) w (d+1) h → h+1≤r^2 → r^2≤h+1+w →
    (r:ℝ)*((S.card:ℝ)/2^(h+1))≤C := by
  obtain ⟨C,p,g⟩ := ActiveWalk.allBad
  refine ⟨C,p,fun h w d H r S sub l u => ?_⟩
  have a : 1≤r := by
    by_contra! b
    rw [show r=0 by omega] at l
    omega
  apply le_trans _ (g r a)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have f := Nat.mul_le_mul_right (2^(h+1)) (ForestFill.fill S sub l u)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel l] at f
  exact_mod_cast f

theorem dense {C : ℝ} {h r : ℕ} {S : Finset ℕ}
    (a : (r:ℝ)*((S.card:ℝ)/2^(h+1))≤C) (b : 2^h<(h+1)^2*S.card) :
    (r:ℝ) ≤ 2*C*((h:ℝ)+1)^2 := by
  have f : (2:ℝ)^h < ((h:ℝ)+1)^2*S.card := by exact_mod_cast b
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),pow_succ] at a
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^h)
  linarith only [mul_le_mul_of_nonneg_left f.le (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right a (sq_nonneg ((h:ℝ)+1))]

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ (h w d H r : ℕ) (S : Finset ℕ),
    S ⊆ rows (clip H) w (d+1) h → h+1≤r^2 → r^2≤h+1+w →
    2^h<(h+1)^2*S.card → (r:ℝ) ≤ 2*C*((h:ℝ)+1)^2 := by
  obtain ⟨C,p,g⟩ := cap
  exact ⟨C,p,fun h w d H r S sub l u => dense (g h w d H r S sub l u)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCap.cap, #[`ActiveWalk.allBad, `ForestFill.fill]),
      (`ForestCap.dense, #[`mul_le_mul_of_nonneg_right]),
      (`ForestCap.bound, #[`ForestCap.cap, `ForestCap.dense])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCap

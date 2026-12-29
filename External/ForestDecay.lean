import ForestHalf
import ForestRate
import ForestMassGrid

namespace ForestDecay
open GuardWalkProb ForestPairs ForestHalf GuardSourceGrid
noncomputable section

def time (C h A : ℕ) := steps (C*A) (size h) (size h)

theorem bound : ∃ C : ℕ, ∀ h x A : ℕ, 2^128≤h → x∈DepthPool.pool h → 1≤A →
    ∀ W≥time C h A, 2*A*(hits h W x).card ≤ 2^W := by
  obtain ⟨C,f⟩ := ForestRate.rate
  refine ⟨C,fun h x A l p a W u => ?_⟩
  let t := time C h A
  have v : (A:ℝ)*StripLaw.portion h x t ≤ 1/2 := f h x A l p a
  unfold StripLaw.portion at v
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2:ℝ),← mul_assoc] at v
  have b : 2*A*(StripHoles.live h t (h+1+t) x).card ≤ 2^t := by exact_mod_cast v
  have z : hits h t x ⊆ StripHoles.live h t (h+1+t) x := StripHoles.sub le_rfl
  have m := (Nat.mul_le_mul_left (2*A) (Finset.card_le_card z)).trans b
  have e := Finset.mem_range.mp (GuardBloomCost.fitsPool h p)
  apply le_trans (Nat.mul_le_mul_left (2*A) (ForestMonotone.bound h x t W u e))
  rw [← mul_assoc]
  have g := Nat.mul_le_mul_right (2^(W-t)) m
  rwa [← pow_add,Nat.add_sub_of_le u] at g
end

open Lean in
run_cmd do
  let n := `ForestDecay.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestRate.rate, `StripHoles.sub, `ForestMonotone.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestDecay

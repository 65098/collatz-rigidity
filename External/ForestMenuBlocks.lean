import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace ForestMenuBlocks
open Finset

def edge (m : ℕ) := 2^(30*m)
def W (m : ℕ) := 2^(5*m)
def B (m : ℕ) := 2^m

theorem params {m : ℕ} (a : 3≤m) :
    96≤W m ∧ (W m*B m)^5=edge m ∧ edge (m+1)≤W m^8 := by
  unfold W B edge
  refine ⟨le_trans (by decide : 96≤2^7) (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · rw [← pow_add,← pow_mul, show (5*m+m)*5=30*m by omega]
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem paid : Summable (fun m : ℕ => ((m:ℝ)+2)/2^m) := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1:ℝ)/2‖<1)
  have b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left 2
  apply (a.add b).congr
  intro m
  simp only [pow_one,div_pow,one_pow]
  ring

private theorem nn (m : ℕ) : 0 ≤ ((m:ℝ)+2)/2^m := by positivity

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ f : ℕ → ℝ, (∀ i, 0≤f i) → (∀ i, f i≤1) →
    (∀ m : ℕ, 3≤m → (∑ j∈Ico (edge m) (edge (m+1)), f j) ≤ ((m:ℝ)+2)/2^m) →
    ∀ H, (∑ j∈range H, f j) ≤ C := by
  refine ⟨(edge 3:ℝ) + ∑' m : ℕ, ((m:ℝ)+2)/2^m,
    add_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => by positivity),fun f p q r H => ?_⟩
  have cap (m : ℕ) (a : 3≤m) : (∑ j∈range (edge m), f j) ≤
      (edge 3:ℝ) + ∑ k∈range m, ((k:ℝ)+2)/2^k := by
    induction m, a using Nat.le_induction with
    | base =>
      apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by positivity)
      simpa using sum_le_sum (s:=range (edge 3)) (fun i _ => q i)
    | succ m l ih =>
      have inc : edge m ≤ edge (m+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_range_add_sum_Ico f inc, sum_range_succ (fun k : ℕ => ((k:ℝ)+2)/2^k),← add_assoc]
      exact add_le_add ih (r m l)
  have u : H ≤ edge (H+3) := by
    unfold edge
    exact (Nat.lt_two_pow_self (n:=H)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply (sum_le_sum_of_subset_of_nonneg (range_mono u) (fun i _ _ => p i)).trans
  exact (cap (H+3) (by omega)).trans (add_le_add (le_refl (edge 3:ℝ))
    (paid.sum_le_tsum (range (H+3)) (fun i _ => nn i)))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMenuBlocks.params, #[`Nat.pow_le_pow_right]),
      (``paid, #[`summable_pow_mul_geometric_of_norm_lt_one]),
      (`ForestMenuBlocks.bound, #[``paid, `Finset.sum_range_add_sum_Ico])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMenuBlocks

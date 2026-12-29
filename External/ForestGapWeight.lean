import ForestLowMass

namespace ForestGapWeight
open GuardBloomCost GuardSourceTower StripVolume Finset Classical

private theorem row {j H : ℕ} (l : j<H) :
    (∑ y∈DepthPool.pool j, (1:ℝ)/2^(j+1)/((StripWidths.gap j y:ℝ)+1)^2) ≤
      ∑ k∈range (H+2), mass (StripVolume.low (2^(k+1))) j / ((2:ℝ)^k)^2 := by
  let w (k : ℕ) (y : ℕ) := if StripWidths.gap j y≤2^(k+1)
    then (1:ℝ)/2^(j+1)/((2:ℝ)^k)^2 else 0
  calc
    _ ≤ ∑ y∈DepthPool.pool j, ∑ k∈range (H+2), w k y := by
      refine sum_le_sum fun y _ => ?_
      let g := StripWidths.gap j y
      let k := (g+1).log2
      have b : g≤j+1 := by
        unfold g StripWidths.gap AdjacentSmall.gap
        have := Competition.oddsBound y (j+1)
        have := Competition.oddsBound (y+1) (j+1)
        omega
      have a : 2^k ≤ g+1 := Nat.log2_self_le (by omega)
      have t : g+1 < 2^(k+1) := Nat.lt_log2_self
      have e : k∈range (H+2) := mem_range.mpr (by have := Nat.lt_two_pow_self (n:=k); omega)
      apply le_trans _ (single_le_sum (f:=fun i => w i y)
        (fun i _ => by dsimp only [w]; split <;> positivity) e)
      dsimp only [w]
      rw [if_pos (show StripWidths.gap j y≤2^(k+1) from Nat.le_of_succ_le t.le)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast a) 2)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      unfold w mass StripVolume.low
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring

private theorem blocks {C : ℝ} (p : 0≤C)
    (cap : ∀ K H : ℕ, total (StripVolume.low K) H ≤ C*((K:ℝ)+1)) (H k : ℕ) :
    total (StripVolume.low (2^(k+1))) H / ((2:ℝ)^k)^2 ≤ 3*C*(1/2:ℝ)^k := by
  apply (div_le_div_of_nonneg_right (cap _ _) (by positivity)).trans
  push_cast
  rw [pow_succ,div_pow,one_pow,div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)) p
  field_simp
  linarith

theorem paid : Summable (fun j => ∑ y∈DepthPool.pool j,
    (1:ℝ)/2^(j+1)/((StripWidths.gap j y:ℝ)+1)^2) := by
  obtain ⟨C,p,cap⟩ := ForestLowMass.cap
  have s := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left (3*C)
  apply summable_of_sum_range_le (c:=∑' k : ℕ, 3*C*(1/2:ℝ)^k)
    (fun j => sum_nonneg fun _ _ => by positivity)
  intro H
  apply (sum_le_sum (s:=range H) fun j l => row (mem_range.mp l)).trans
  rw [sum_comm]
  apply le_trans _ (s.sum_le_tsum (range (H+2)) (fun _ _ => by positivity))
  refine sum_le_sum fun k _ => ?_
  rw [← sum_div]
  exact blocks p cap H k

open Lean in
run_cmd do
  let n := `ForestGapWeight.paid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`ForestLowMass.cap, `Finset.sum_comm, `summable_geometric_of_lt_one] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestGapWeight

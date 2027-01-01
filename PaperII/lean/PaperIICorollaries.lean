import WideInverseTree

/-! Strict bounds for the exponent and the mean size of a product fibre. -/
namespace PaperII
open Curvature RankAudit Q2Audit Assembly Real Filter Topology

theorem exponent_bounds : 2/3 < exponent ∧ exponent < 1 := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  unfold exponent
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num)).mul_left (log 2 / 3)
    have b := (summable_nat_add_iff (f:=term) 1).mpr sumTerm
    have le (n : ℕ) : log 2/3 * (1/3:ℝ)^n ≤ term (n+1) := by
      have w : log 2 ≤ weight (n+1) := by
        simpa [weight,one_add_one_eq_two] using increasing (show 1 ≤ n+1 by omega)
      unfold term
      rw [pow_succ]
      convert mul_le_mul_of_nonneg_right w (show 0 ≤ (1/3:ℝ)^n*(1/3) by positivity) using 1
      ring
    have lt : log 2/3 * (1/3:ℝ)^1 < term (1+1) := by
      have p := log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)
      norm_num [term,weight]
      linarith
    have q := geom.summable.tsum_lt_tsum (i:=1) le lt b
    rw [geom.tsum_eq] at q
    rw [sumTerm.tsum_eq_zero_add,show term 0 = 0 by simp [term,weight]]
    norm_num at q
    linarith
  · have lt : 0 < limitingCost 0 := by
      have p := log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
      rw [log_pow] at p
      norm_num [limitingCost,Curvature.loss,Curvature.slope,weight] at p ⊢
      linarith
    have q := series.summable.tsum_pos
      (fun i => mul_nonneg (by positivity) (concave i)) 0 lt
    rw [series.tsum_eq] at q
    linarith

/-- The number of subsets divided by the number of distinct products. -/
noncomputable def meanFibre (T : Finset ℕ) : ℝ :=
  2^T.card / (ActualSet.products T).card

noncomputable def fibreExponent (T : Finset ℕ) : ℝ :=
  log (meanFibre T) / log 2 / T.card

theorem fibreIdentity {T : Finset ℕ} (h : T.card ≠ 0) :
    fibreExponent T = 1 - bits T / T.card := by
  have p : 0 < log 2 := log_pos (by norm_num)
  rw [fibreExponent,meanFibre,log_div (by positivity) (prodPos T).ne',log_pow,bits]
  field_simp

theorem fibreError (w : Window) :
    w.err (fun y => fibreExponent (w.rows y) - (1-exponent)) = deviation w := by
  unfold deviation Window.err
  congr 1
  funext y
  unfold Window.n
  by_cases z : (w.rows y).card = 0
  · simp [z]
  dsimp only
  rw [fibreIdentity z,sub_sub_sub_cancel_left,abs_sub_comm]

variable {Y b : ℕ → ℕ}

theorem fibre_limit (h : Tall Y b) (w : Wide b) :
    Tendsto (fun d => (highWindow Y b d).err (fun y =>
      fibreExponent ((highWindow Y b d).rows y) - (1-exponent))) atTop (𝓝 0) := by
  simp only [fibreError]
  exact (wide_inverse_tree h w).1.2.2.2.1

theorem fibre_probability (h : Tall Y b) (w : Wide b) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun d => (highWindow Y b d).tail (fun y =>
      fibreExponent ((highWindow Y b d).rows y) - (1-exponent)) ε) atTop (𝓝 0) :=
  to_probability _ _ (fibre_limit h w) ε he

#print axioms exponent_bounds
#print axioms fibre_limit
#print axioms fibre_probability
end PaperII

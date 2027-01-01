import Entropy
noncomputable section
namespace Assembly
open RankAudit Q2Audit Filter Topology Curvature Real Finset
def exponent := (4/3 * ∑' i, term i)/log 2
def deviation (w : Window) := w.err (fun y => bits (w.rows y)/w.n y - exponent)

theorem scale (w : Window) (r : ℝ) (f : ℕ → ℝ) :
    w.cost (fun y => r * f y) = r*w.cost f := by
  rw [Window.cost,Window.cost,← mul_sum,mul_div_assoc]

theorem estimate (w : Window) (P H : ℕ) (g : w.Good P) (p : 3 ≤ P)
    (o : ∀ y ∈ w.targets, OnlyOdd (w.rows y)) {e : ℝ} (he : 0 < e) :
    deviation w ≤ 3*w.smoothCost P + 8*w.breakCost + 3*H*w.holeCost +
      (3*(1/3:ℝ)^H+e/log 2+|approx H-exponent|) + fudge H e*w.zeroCost := by
  have eq : w.cost w.n = 1 := div_self g.1.ne'
  let c := 3*(1/3:ℝ)^H+e/log 2+|approx H-exponent|
  have ec : c = c*w.cost w.n := by rw [eq,mul_one]
  change _ ≤ _ + c + _
  rw [ec,← Window.cost_one,Window.smoothCost,Window.breakCost,Window.holeCost]
  simp only [← scale,← Window.cost_add]
  apply Window.cost_mono
  intro y hy
  have a := entropyBound (g.2 y hy).1 (o y hy) p (g.2 y hy).2 H he
  rw [mul_one]
  by_cases z : w.n y = 0
  · rw [z,zero_mul,mul_zero]
    have fp : 0 ≤ fudge H e := div_nonneg (log_nonneg (by simp; positivity)) (log_pos (by norm_num)).le
    positivity
  conv_lhs => lhs; rw [← abs_of_nonneg (w.n_nonneg y)]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ z]
  have r := abs_add_le (bits (w.rows y) - w.n y * approx H) (w.n y*(approx H-exponent))
  rw [abs_mul,abs_of_nonneg (w.n_nonneg y),show bits (w.rows y) - w.n y * approx H +
    w.n y*(approx H-exponent) = bits (w.rows y)-w.n y*exponent by ring] at r
  apply r.trans
  unfold c Window.n
  linarith

theorem actual_bits {Y b : ℕ → ℕ} (h : Tall Y b)
    (br : Tendsto (fun d => (highWindow Y b d).breakCost) atTop (𝓝 0))
    (ho : Tendsto (fun d => (highWindow Y b d).holeCost) atTop (𝓝 0)) :
    Tendsto (fun d => deviation (highWindow Y b d)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun d => hr.trans_le (Window.err_nonneg _ _)
  intro r hr
  let e := r/3 * log 2
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have ep : 0 < e := by unfold e; positivity
  have pa : Tendsto approx atTop (𝓝 exponent) := profile
  have pp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  obtain ⟨H,hh,ha⟩ := ((pp.eventually (gt_mem_nhds (show (0:ℝ)<r/9 by positivity))).and
    ((Metric.tendsto_nhds.mp pa) (r/3) (by positivity))).exists
  rw [Real.dist_eq] at ha
  let c := 3*(1/3:ℝ)^H+e/log 2+|approx H-exponent|
  have cr : c < r := by
    unfold c e
    rw [mul_div_cancel_right₀ _ lp.ne']
    linarith
  have u := (((((h.smooth.const_mul 3).add (br.const_mul 8)).add
    (ho.const_mul (3*(H:ℝ)))).add_const c).add (h.zeros.const_mul (fudge H e)))
  simp only [mul_zero,zero_add,add_zero] at u
  filter_upwards [h.good,u.eventually (gt_mem_nhds cr)] with d gd bd
  exact lt_of_le_of_lt (estimate _ _ H gd (cut_ge d).le
    (fun _ _ _ hx => (Clock.mem_tree.mp hx).2.1) ep) bd
#print axioms actual_bits

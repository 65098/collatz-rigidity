import RightTilt
namespace RightEntropy
open Finset Real
noncomputable section
def p := log 2 / log 3
def tilt := p/(1-p)
def alpha := -(p*log p+(1-p)*log (1-p))/log 2
def scale := exp (p*log tilt)
def rate := (1+tilt)/scale

theorem param : 1/2 < p ∧ p < 2/3 := by
  have a := log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  have b := log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3<3^2)
  rw [log_pow] at a
  rw [log_pow,log_pow] at b
  norm_num at a b
  rw [p,lt_div_iff₀ (log_pos (by norm_num)),div_lt_iff₀ (log_pos (by norm_num))]
  constructor <;> linarith

theorem tilted : 1 < tilt ∧ tilt < 2 := by
  have a := param
  have q : 0 < 1-p := by linarith
  rw [tilt,lt_div_iff₀ q,div_lt_iff₀ q]
  constructor <;> linarith

theorem scale_pos : 0 < scale := exp_pos _
theorem rate_large : 3/2 ≤ rate := by
  have a := param
  have b := tilted
  have t : 0 < tilt := by linarith
  have e : scale ≤ tilt := (exp_le_exp.mpr (mul_le_of_le_one_left (log_pos b.1).le
    (show p ≤ 1 by linarith))).trans_eq (exp_log t)
  rw [rate,le_div_iff₀ scale_pos]
  linarith

theorem entropy : rate = (2:ℝ)^alpha := by
  have a := param
  have b := tilted
  have u : 0<p := by linarith
  have v : 0<1-p := by linarith
  have z : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have pr : 0 < rate := div_pos (by linarith) scale_pos
  conv => lhs; rw [←exp_log pr]
  apply congrArg exp
  rw [rate,log_div (by linarith) scale_pos.ne',scale,log_exp,
    show 1+tilt=1/(1-p) by unfold tilt;field_simp;ring,
    log_div one_ne_zero v.ne',log_one,tilt,log_div u.ne' v.ne',alpha]
  field_simp
  ring

theorem threshold {h j : ℕ} (l : 2^h ≤ (3:ℕ)^j) : scale^h ≤ tilt^j := by
  have a := log_le_log (by positivity : (0:ℝ)<2^h) (show (2:ℝ)^h ≤ 3^j by exact_mod_cast l)
  rw [log_pow,log_pow] at a
  have b : (h:ℝ)*p ≤ j := by
    rw [p,←mul_div_assoc,div_le_iff₀ (log_pos (by norm_num))]
    exact a
  have t := tilted.1
  have q := exp_le_exp.mpr (mul_le_mul_of_nonneg_right b (log_pos t).le)
  rw [mul_assoc,exp_nat_mul,exp_nat_mul,exp_log (by linarith : 0<tilt)] at q
  exact q
#print axioms entropy

def cost := (1+tilt)^2 / (1-tilt⁻¹)
theorem inv_lt : tilt⁻¹ < 1 := inv_lt_one_of_one_lt₀ tilted.1
theorem cost_pos : 0 < cost := div_pos (pow_pos (by linarith [tilted.1]) _) (sub_pos.mpr inv_lt)
theorem rpos : 0 < rate := by linarith [rate_large]

theorem bill {h j : ℕ} (a : 2^h ≤ (3:ℕ)^j) (b : j≤h+1) :
    (∑ k ∈ Ico j (h+2), ((h+1).choose k:ℝ)) * √((h:ℝ)+2) ≤ cost*rate^h := by
  have t : 0<tilt := by linarith [tilted.1]
  have y := scale_pos
  have r := rpos
  have g (n : ℕ) : (∑ i ∈ range n, (tilt⁻¹)^i) ≤ 1/(1-tilt⁻¹) := by
    rw [le_div_iff₀ (sub_pos.mpr inv_lt),mul_one_sub]
    have v := geom_sum_mul (tilt⁻¹) n
    rw [mul_sub,mul_one] at v
    linarith only [v,pow_nonneg (inv_nonneg.mpr t.le) n]
  rw [sum_Ico_eq_sum_range,sum_mul]
  calc
    _ ≤ ∑ i ∈ range (h+2-j), ((1+tilt)^2 * rate^h) * (tilt⁻¹)^i := by
      apply sum_le_sum
      intro i hi
      have h1 := mem_range.mp hi
      have f := RightTilt.atom tilted.1 (show j+i ≤ h+1 by omega)
      push_cast at f
      rw [show (h:ℝ)+1+1=h+2 by ring,pow_add tilt] at f
      rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),rate,div_pow,
        ←mul_div_assoc,le_div_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_left (threshold a) (by positivity))
      rw [show (1+tilt)^2*(1+tilt)^h=(1+tilt)^(h+1+1) by
        rw [←pow_add,show 2+h=h+1+1 by omega]]
      exact le_trans (le_of_eq (by ring)) f
    _ ≤ _ := by
      rw [←mul_sum,cost]
      apply le_trans (mul_le_mul_of_nonneg_left (g _) (by positivity))
      exact le_of_eq (by ring)

#print axioms bill
end
end RightEntropy

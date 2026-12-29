import HistoryEnergy

/-! Finite relative losses for component weights in the same normalization.
The component comparison is an explicit hypothesis throughout. -/
namespace PlasmaRatio
open Finset Real

theorem point {b d E : ℝ} (hd : 0 < d)
    (lo : exp (-E) * d ≤ b) (hi : b ≤ d) :
    0 ≤ (d-b)/d ∧ (d-b)/d ≤ log (d/b) ∧ log (d/b) ≤ E := by
  have hb := lt_of_lt_of_le (mul_pos (exp_pos (-E)) hd) lo
  have h := div_pos hb hd
  have comp := log_le_sub_one_of_pos h
  have bound := Real.log_le_log (exp_pos (-E)) ((le_div_iff₀ hd).mpr lo)
  rw [Real.log_exp] at bound
  rw [show d/b = (b/d)⁻¹ by rw [inv_div],Real.log_inv,sub_div,div_self hd.ne']
  exact ⟨by linarith only [(div_le_one hd).mpr hi],by linarith only [comp],
    by linarith only [bound]⟩

theorem finite {ι : Type*} (G : Finset ι) (b d E : ι → ℝ)
    (hd : ∀ i ∈ G, 0 < d i)
    (lo : ∀ i ∈ G, exp (-E i) * d i ≤ b i)
    (hi : ∀ i ∈ G, b i ≤ d i) :
    0 ≤ (∑ i ∈ G, (d i - b i)/d i) ∧
    (∑ i ∈ G, (d i - b i)/d i) ≤ (∑ i ∈ G, log (d i / b i)) ∧
    (∑ i ∈ G, log (d i / b i)) ≤ ∑ i ∈ G, E i := by
  have p (i) (h : i ∈ G) := point (hd i h) (lo i h) (hi i h)
  exact ⟨sum_nonneg fun i h => (p i h).1, sum_le_sum fun i h => (p i h).2.1,
    sum_le_sum fun i h => (p i h).2.2⟩

#print axioms point
#print axioms finite
end PlasmaRatio

-- Lean 4.30.0-rc2. Uniform control even for a shared dictionary exponential in total fresh bits.
import IslandPortMultiRead
namespace IslandPortMenuFee
open IslandPortMultiAnchor IslandPortMultiRead StripAnchor Real Filter Classical
noncomputable section
def bits (W : ℕ) := W/65536

theorem eventuallySmall : ∀ᶠ W : ℕ in atTop,
    (2:ℝ)^bits W * price W * ((W:ℝ)^8+2)^5 ≤ 1 := by
  have s : Summable (fun W : ℕ => 33048*((W:ℝ)^42*exp (-(W:ℝ)*(1/65536)))) := by
    simpa only [neg_mul,mul_neg,mul_comm] using
      (Real.summable_pow_mul_exp_neg_nat_mul 42 (by norm_num : (0:ℝ)<1/65536)).mul_left 33048
  filter_upwards [s.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 1] with W h l
  have a : (1:ℝ)≤W := by exact_mod_cast l
  have u : (2:ℝ)^bits W ≤ exp (W/65536:ℝ) := by
    apply (pow_le_pow_left₀ (by norm_num) (show (2:ℝ)≤exp 1 by
      linarith [Real.add_one_le_exp (1:ℝ)]) (bits W)).trans
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self W 65536
  have v : ((W:ℝ)+1)^2≤(2*W:ℝ)^2 := by gcongr;linarith
  have z : ((W:ℝ)^8+2)^5≤(3*(W:ℝ)^8)^5 := by
    gcongr;linarith [one_le_pow₀ a (n:=8)]
  apply le_trans _ h.le
  unfold price
  apply le_trans (b:=exp (W/65536:ℝ)*(34*(2*W:ℝ)^2/exp (W/32768:ℝ))*(3*(W:ℝ)^8)^5)
  · gcongr
  rw [← mul_div_assoc, mul_comm (exp _),mul_div_assoc,← exp_sub,
    show (W:ℝ)/65536-W/32768= -(W:ℝ)*(1/65536) by ring]
  exact le_of_eq (by ring)

def FitsBook (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → Table) :=
  ∀ j W d, (C j W d).card≤2^(bits W*d) ∧ ∀ c∈C j W d, Fits (Z j W d c)

variable {C : ℕ → ℕ → ℕ → Finset ℕ} {Z : ℕ → ℕ → ℕ → ℕ → Table}

def captureP (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → Table) (j W d y : ℕ) :=
  ∃ c∈C j W d, ∃ U ⊆ Finset.range (j+2),
    U.card=d ∧ reads (Z j W d c) W U y
def captured (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → Table) (j W d : ℕ) :=
  (Finset.range (2^(j+1))).filter (captureP C Z j W d)

theorem one (p : FitsBook C Z) {j W d : ℕ} (l : 96≤W) (e : j≤W^8) (b : 1≤d)
    (s : (2:ℝ)^bits W * price W * ((W:ℝ)^8+2)^5 ≤ 1) :
    ((captured C Z j W d).card:ℝ)/2^(j+1) ≤ 1/((j:ℝ)+2)^4 := by
  have a : (0:ℝ)≤price W := by unfold price;positivity
  have c : ((C j W d).card:ℝ) ≤ ((2:ℝ)^bits W)^d := by
    rw [← pow_mul];exact_mod_cast (p j W d).1
  have u : (((j+2).choose d:ℕ):ℝ) ≤ ((j:ℝ)+2)^d := by exact_mod_cast Nat.choose_le_pow (j+2) d
  have r : (2:ℝ)^bits W*((j:ℝ)+2)*price W ≤ 1/((j:ℝ)+2)^4 := by
    rw [le_div_iff₀ (by positivity),show (2:ℝ)^bits W*((j:ℝ)+2)*price W*((j:ℝ)+2)^4 =
      (2:ℝ)^bits W*price W*((j:ℝ)+2)^5 by ring]
    apply le_trans _ s
    have : (j:ℝ)≤(W:ℝ)^8 := by exact_mod_cast e
    gcongr
  have t := shared (N:=j+1) (C j W d) (Z j W d) (p j W d).2 l
    (A:=captured C Z j W d) (Finset.filter_subset _ _) d (fun _ v => (Finset.mem_filter.mp v).2)
  apply t.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul c u (by positivity) (by positivity)) (pow_nonneg a d)).trans
  rw [← mul_pow,← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) r d).trans
  exact pow_le_of_le_one (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])) (by positivity)) (by omega)
#print axioms eventuallySmall
#print axioms one
end
end IslandPortMenuFee

import ShellRankLimit

/-! A summable bound at the critical discrete scales. The trajectory,
finite set of rows and chosen clocks may all vary between scales. -/
namespace ShellRankSeries
open Finset Filter Topology UnitEntry CrossScale ShellInput ShellRankLimit
open ShellSharp (rate rate_pos)
noncomputable section
variable {x k L : ℕ} {I : Finset ℕ}

theorem countRows (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (w : ∀ i ∈ I, ∃ j, 1/(2:ℝ)^L ≤ f x i j) :
    (I.card:ℝ) ≤ count L + 2^L * cost L := by
  have u := ShellSum.nonneg
  have v := NearMix.base_pos.trans_le NearMix.le_C
  have r := rate_pos
  by_cases t : count L < I.card
  · obtain ⟨i,y,_,q⟩ := ShellRank.rank l o g t
    obtain ⟨j,e⟩ := w i y
    have d := (div_le_div_iff₀ (by positivity) (sub_pos.mpr t)).mp (e.trans (q j))
    linarith only [d]
  exact (le_of_not_gt t).trans (le_add_of_nonneg_right (by unfold cost; positivity))

def c₃ := (44:ℝ)*21^3
def c₆ := 4*NearMix.C*20^3*55*21^3*ShellSum.D

def envelope (k : ℕ) := c₃*((k:ℝ)^3*beta^k) + c₆*((k:ℝ)^6*beta^k)

theorem simplify (k : ℕ) :
    (count (20*k) + 2^(20*k)*cost (20*k))/((2:ℝ)^19)^k =
      (44*(20*(k:ℝ)+1)^3 + 4*NearMix.C*(20*k)^3*55*(20*k+1)^3*ShellSum.D)*beta^k := by
  have eq : beta = rate^20 / 2^19 := by rw [beta,div_pow,←mul_div_assoc,←pow_succ']
  rw [count,cost,eq,div_pow (rate^20),←pow_mul,div_pow rate]
  push_cast
  field_simp
  ring

theorem dominate (a : 4≤k) :
    (count (20*k) + 2^(20*k)*cost (20*k))/((2:ℝ)^19)^k ≤ envelope k := by
  have u := ShellSum.nonneg
  have v := NearMix.base_pos.trans_le NearMix.le_C
  have r := rate_pos
  have p : 0≤beta := by unfold beta;positivity
  have t : (4:ℝ)≤k := by exact_mod_cast a
  rw [simplify]
  apply le_trans (b:=(44*(21*(k:ℝ))^3 + 4*NearMix.C*(20*k)^3*55*(21*k)^3*ShellSum.D)*beta^k)
  · gcongr <;> linarith
  unfold envelope c₃ c₆
  exact le_of_eq (by ring)

theorem series : Summable envelope := by
  have r := rate_pos
  have q : ‖beta‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold beta;positivity : 0≤beta)]
    exact beta_lt
  exact ((summable_pow_mul_geometric_of_norm_lt_one 3 q).mul_left c₃).add
    ((summable_pow_mul_geometric_of_norm_lt_one 6 q).mul_left c₆)

theorem point (a : 4≤k) (o : x%2=1) (g : Function.Injective (run x))
    (w : ∀ i ∈ I, ∃ j, 1/((2:ℝ)^20)^k ≤ f x i j) :
    (I.card:ℝ)/((2:ℝ)^19)^k ≤ envelope k := by
  simp only [←pow_mul] at w
  exact (div_le_div_of_nonneg_right (countRows (by omega : 64≤20*k) o g w)
    (by positivity)).trans (dominate a)

theorem summable (x : ℕ → ℕ) (I : ℕ → Finset ℕ)
    (o : ∀ k ≥ 4, x k%2=1) (g : ∀ k ≥ 4, Function.Injective (run (x k)))
    (w : ∀ k ≥ 4, ∀ i ∈ I k, ∃ j, 1/((2:ℝ)^20)^k ≤ f (x k) i j) :
    Summable (fun k => ((I k).card:ℝ)/((2:ℝ)^19)^k) := by
  apply Summable.of_norm_bounded_eventually_nat series
  filter_upwards [eventually_ge_atTop 4] with k l
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact point l (o k l) (g k l) (w k l)

theorem uniform (x : ℕ → ℕ) (I : ℕ → Finset ℕ)
    (o : ∀ k ≥ 4, x k%2=1) (g : ∀ k ≥ 4, Function.Injective (run (x k)))
    (w : ∀ k ≥ 4, ∀ i ∈ I k, ∃ j, 1/((2:ℝ)^20)^k ≤ f (x k) i j) :
    (∑' k : ℕ, ((I (k+4)).card:ℝ)/((2:ℝ)^19)^(k+4)) ≤ ∑' k : ℕ, envelope (k+4) := by
  apply ((summable_nat_add_iff 4).mpr (summable x I o g w)).tsum_le_tsum _
    ((summable_nat_add_iff 4).mpr series)
  intro k
  exact point (by omega) (o _ (by omega)) (g _ (by omega)) (w _ (by omega))

#print axioms countRows
#print axioms series
#print axioms point
#print axioms summable
#print axioms uniform
end
end ShellRankSeries

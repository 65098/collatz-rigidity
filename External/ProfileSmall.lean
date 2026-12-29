import StreamMix
import PeriodResidue

/-! Arbitrary finite lists, with no restriction on the height of their elements.
The estimate applies to all naturals since the mass at zero vanishes. -/
namespace ProfileSmall
open Finset Filter Topology StreamEdge SyracuseBalance
variable {A : Finset ℕ} {k x : ℕ}

theorem positive (x : ℕ) : 0 ≤ mass x := div_nonneg (pos ..) (by positivity)

theorem point (x : ℕ) : mass x ≤ 9*(3/16:ℝ)^(band x) := by
  by_cases h : x=0
  · simp [h,mass]; positivity
  have p : (2:ℝ)^(4*band x) ≤ x := by
    exact_mod_cast (StreamMix.bounds (Nat.pos_of_ne_zero h) rfl).1
  apply (div_le_div_of_nonneg_left (pos ..) (by positivity) p).trans
  apply (div_le_div_of_nonneg_right (ceiling ..) (by positivity)).trans
  rw [depth,pow_add,pow_mul,div_pow]
  norm_num
  exact le_of_eq (by ring)

theorem row (a : ∀ x ∈ A, band x=k) : ∑ x ∈ A, mass x ≤ 32 := by
  have l : 3^(k+2) ≤ 2^(4*k+4) := by
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (k+2)).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g (x) (m : x ∈ A) : x ≤ 2^(4*k+4) := by
    by_cases p : x=0
    · simp [p]
    exact (StreamMix.bounds (Nat.pos_of_ne_zero p) (a x m)).2.le
  have z := SyracuseSmooth.repeatBound l g (P (k+2)) (fun _ => ENNReal.toReal_nonneg)
  rw [PeriodResidue.probability,mul_one,mul_sum] at z
  have b (x) (m : x ∈ A) : mass x ≤ rho (k+2) x / (2:ℝ)^(4*k) := by
    by_cases p : x=0
    · rw [p,mass,Nat.cast_zero,div_zero]
      exact div_nonneg (pos ..) (by positivity)
    rw [mass,depth,a x m]
    apply div_le_div_of_nonneg_left (pos ..) (by positivity)
    exact_mod_cast (StreamMix.bounds (Nat.pos_of_ne_zero p) (a x m)).1
  apply (sum_le_sum b).trans
  rw [←sum_div,div_le_iff₀ (by positivity)]
  apply z.trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem bound (s : A.card ≤ 2^k) : ∑ x ∈ A, mass x ≤ 32*(k:ℝ)+9 := by
  rw [←sum_filter_add_sum_filter_not A (fun x => band x < k)]
  apply add_le_add
  · let V := A.filter (fun x => band x < k)
    have g : Set.MapsTo band V (range k) :=
      fun _ m => mem_range.mpr (mem_filter.mp m).2
    rw [←sum_fiberwise_of_maps_to g]
    apply le_trans (b:=∑ _ ∈ range k, (32:ℝ))
    · exact sum_le_sum fun _ _ => row fun _ m => (mem_filter.mp m).2
    simp [mul_comm]
  let W := A.filter (fun x => ¬band x < k)
  have u : (W.card:ℝ) ≤ 2^k := by
    exact_mod_cast (card_le_card (show W ⊆ A from filter_subset ..)).trans s
  apply le_trans (b:=∑ _x ∈ W, 9*(1/2:ℝ)^k)
  · apply sum_le_sum
    intro x m
    have h := (mem_filter.mp m).2
    apply (point x).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/16)
      (by norm_num) (le_of_not_gt h)).trans
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem logarithmic {m : ℕ} (s : A.card ≤ m) :
    ∑ x ∈ A, mass x ≤ (32/Real.log 2)*Real.log (2+(m:ℝ))+41 := by
  have t : (2:ℝ)^(2+m).log2 ≤ 2+(m:ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : 2+m≠0)
  have r := Real.log_le_log (by positivity) t
  rw [Real.log_pow] at r
  have q : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (bound (s.trans ((Nat.le_add_left m 2).trans Nat.lt_log2_self.le))).trans
  push_cast
  rw [div_mul_eq_mul_div]
  linarith only [(le_div_iff₀ q).mpr (show 32*((2+m).log2:ℝ)*Real.log 2 ≤
    32*Real.log (2+(m:ℝ)) by linarith only [r])]

theorem uniform {m : ℕ → ℕ}
    (a : Tendsto (fun n => Real.log (2+(m n:ℝ))/(n:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A.card ≤ m n →
      (∑ x ∈ A, mass x)/(n:ℝ) < ε := by
  have z := (a.const_mul (32/Real.log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (41:ℝ))
  rw [mul_zero,zero_add] at z
  filter_upwards [z.eventually (gt_mem_nhds e)] with n t
  intro A s
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (logarithmic s) (by positivity))
  rw [add_div,mul_div_assoc]
  exact t

theorem subexp {m : ℕ → ℕ}
    (a : Tendsto (fun n => Real.log (2+(m n:ℝ))/(n:ℝ)) atTop (𝓝 0))
    (V : ℕ → Finset ℕ) (s : ∀ᶠ n in atTop, (V n).card ≤ m n) :
    Tendsto (fun n => (∑ x ∈ V n, mass x)/(n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [uniform a e,s] with n t g
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (sum_nonneg (fun x _ => positive x)) (by positivity))]
  exact t _ g

#print axioms point
#print axioms row
#print axioms bound
#print axioms logarithmic
#print axioms uniform
#print axioms subexp
end ProfileSmall

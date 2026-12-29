import FloorBits

/-! Consequences of a geometric limit profile for fixed high-bit bands.
All limiting assumptions are explicit. -/
namespace FloorBandLimit
open Finset Filter Topology
noncomputable section
variable {f : ℕ → ℕ → ℝ} {V : ℝ}

def prefixSum (f : ℕ → ℕ → ℝ) (h d : ℕ) := ∑ r ∈ range (h-d), f h r

def profile (f : ℕ → ℕ → ℝ) (V : ℝ) :=
  ∀ d : ℕ, Tendsto (fun h => prefixSum f h d) atTop (𝓝 (V/2^d))

def peak (f : ℕ → ℕ → ℝ) (h : ℕ) :=
  if g : (range h).Nonempty then
    (range h).sup' g (fun r : ℕ => ((r:ℝ)+1)*f h r)
  else 0

theorem small (p : ∀ h r, r<h → 0≤f h r) (a : profile f V)
    {s : ℕ → ℕ} (g : Tendsto (fun h => h - s h) atTop atTop) :
    Tendsto (fun h => ∑ r ∈ range (s h), f h r) atTop (𝓝 0) := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul V
  rw [mul_zero] at z
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨d,t,q⟩ := ((eventually_gt_atTop (0:ℕ)).and (z.eventually (gt_mem_nhds e))).exists
  rw [div_pow,one_pow,mul_one_div] at q
  filter_upwards [g.eventually (eventually_ge_atTop d),
    (a d).eventually (gt_mem_nhds q)] with h b m
  change d ≤ h-s h at b
  have v : s h ≤ h-d := by omega

  rw [Real.dist_eq, sub_zero,abs_of_nonneg (sum_nonneg (fun i hi => p h i
    (by have := mem_range.mp hi; omega)))]
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (range_mono v)
    (fun i hi _ => p h i (by have := mem_range.mp hi; omega))) m

theorem layer (a : profile f V) (d : ℕ) :
    Tendsto (fun h => f h (h-(d+1))) atTop (𝓝 (V/2^(d+1))) := by
  have t := (a d).sub (a (d+1))
  rw [show V/2^d-V/2^(d+1) = V/2^(d+1) by rw [pow_succ]; field_simp; ring] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop d] with h p
  rw [prefixSum,prefixSum,show h-d=h-(d+1)+1 by omega,sum_range_succ,add_sub_cancel_left]

theorem squeeze (p : ∀ h r, r<h → 0≤f h r) {h : ℕ} (l:0<h) :
    f h (h-1) ≤ peak f h / (h:ℝ) ∧
    peak f h / (h:ℝ) ≤ max (f h (h-1)) (prefixSum f h 1) := by
  have ne : (range h).Nonempty := ⟨0,mem_range.mpr l⟩
  rw [peak,dif_pos ne,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [mul_comm]
    have b : ((h-1:ℕ):ℝ)+1=(h:ℝ) := by exact_mod_cast Nat.sub_add_cancel l
    exact (show (h:ℝ)*f h (h-1) = (((h-1:ℕ):ℝ)+1)*f h (h-1) by rw [b]).le.trans
      (Finset.le_sup' (fun r : ℕ => ((r:ℝ)+1)*f h r) (mem_range.mpr (by omega : h-1<h)))
  apply Finset.sup'_le
  intro r hr
  have z := mem_range.mp hr
  rw [mul_comm]
  apply mul_le_mul _ (show (r:ℝ)+1 ≤ h by exact_mod_cast z) (by positivity) _
  · by_cases t : r=h-1
    · exact t ▸ le_max_left _ _
    · exact le_max_of_le_right (single_le_sum (fun i hi => p h i
        (by have := mem_range.mp hi; omega)) (mem_range.mpr (by omega : r<h-1)))
  · exact le_max_of_le_left (p h _ (by omega))

theorem scaled (p : ∀ h r, r<h → 0≤f h r) (a : profile f V) :
    Tendsto (fun h => peak f h / (h:ℝ)) atTop (𝓝 (V/2)) := by
  have l := layer a 0
  have u := l.max (a 1)
  simp only [zero_add,pow_one,max_self] at l u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · exact (eventually_gt_atTop 0).mono fun _ g => (squeeze p g).1
  · exact (eventually_gt_atTop 0).mono fun _ g => (squeeze p g).2

#print axioms small
#print axioms layer
#print axioms scaled
end
end FloorBandLimit

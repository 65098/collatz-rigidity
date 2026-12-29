import FloorTopPeak
import FloorTopHalf

/-! Limit results for arbitrary choices of the finite deadline.
Only the one-bit law is needed for the normalized peak. -/
namespace FloorPeakLaw
open FloorTopLaw FloorForce FloorClock Finset Filter Topology FloorBandLimit
noncomputable section

def table (D : ℕ → ℕ) (h : ℕ) := misses h (D h)
variable {D : ℕ → ℕ} {p : ℝ}

theorem transfer (u : ∀ᶠ h in atTop, limit h ≤ D h) {d : ℕ} (q : Law bad d p) :
    Tendsto (fun h => prefixSum (band (table D)) h d) atTop (𝓝 (p*(1-p)/2^d)) := by
  have t : Tendsto (fun h => prefixSum (band (table D)) h d - prefixSum (band bad) h d)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [u,FloorBitsGap.uniform e] with h l v
    rw [Real.dist_eq,sub_zero,prefixSum,prefixSum,←Nat.Ico_zero_eq_range]
    exact v (D h) l 0 (h-d) (Nat.zero_le _) (Nat.sub_le _ _)
  have z : Tendsto (fun h => prefixSum (band bad) h d) atTop (𝓝 (p*(1-p)/2^d)) :=
    truncated FloorTopHalf.subset q
  simpa using t.add z

theorem small (u : ∀ᶠ h in atTop, limit h ≤ D h) (q : ∀ d, Law bad d p)
    {s : ℕ → ℕ} (g : Tendsto (fun h => h - s h) atTop atTop) :
    Tendsto (fun h => ∑ r ∈ range (s h), FloorBits.B (misses h (D h)) h r) atTop (𝓝 0) :=
  FloorBandLimit.small (V:=p*(1-p)) (nonneg (table D)) (fun d => transfer u (q d)) g

theorem scaled (u : ∀ᶠ h in atTop, limit h ≤ D h) (q : Law bad 1 p) :
    Tendsto (fun h => peak (band (table D)) h / (h:ℝ)) atTop (𝓝 (p*(1-p)/2)) := by
  have l : Tendsto (fun h => band (table D) h (h-1)) atTop (𝓝 (p*(1-p)/2)) :=
    FloorTopHalf.finiteTop q u
  have z := l.max (transfer u q)
  simp only [pow_one,max_self] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l z
  · exact (eventually_gt_atTop 0).mono fun _ g => (squeeze (nonneg (table D)) g).1
  · exact (eventually_gt_atTop 0).mono fun _ g => (squeeze (nonneg (table D)) g).2

theorem dominates (u : ∀ᶠ h in atTop, limit h ≤ D h)
    (q : Law bad 1 p) (w : Law bad 2 p) (v : 0 < p*(1-p)) :
    ∀ᶠ h in atTop, ∀ r < h-1, band (table D) h r < band (table D) h (h-1) := by
  have b : Tendsto (fun h => band (table D) h (h-1)) atTop (𝓝 (p*(1-p)/2)) :=
    FloorTopHalf.finiteTop q u
  have s := transfer u w
  have t := (transfer u q).sub s
  norm_num at s t
  rw [show p*(1-p)/2-p*(1-p)/4 = p*(1-p)/4 by ring] at t
  have l : p*(1-p)/4 < p*(1-p)/2 := by linarith
  obtain ⟨x,o,k⟩ := exists_between l
  filter_upwards [t.eventually (gt_mem_nhds o),s.eventually (gt_mem_nhds o),
    b.eventually (lt_mem_nhds k)] with h d j y
  intro r m
  apply lt_trans _ y
  by_cases e : r=h-2
  · rw [prefixSum,prefixSum,show h-1=h-2+1 by omega,sum_range_succ,add_sub_cancel_left] at d
    exact e ▸ d
  exact lt_of_le_of_lt (single_le_sum (fun i hi => nonneg (table D) h i
    (by have := mem_range.mp hi; omega)) (mem_range.mpr (by omega : r<h-2))) j

#print axioms transfer
#print axioms small
#print axioms scaled
#print axioms dominates
end
end FloorPeakLaw

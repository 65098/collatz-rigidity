import FloorBandLimit
import FloorTopLaw

/-! Weighted and unweighted consequences for binary variance layers. -/
namespace FloorTopLaw
open Finset Filter Topology Q3ShellCount FloorBandLimit
noncomputable section

variable {A : ℕ → Finset ℕ} {p : ℝ}

def band (A : ℕ → Finset ℕ) (h r : ℕ) := FloorBits.B (A h) h r

theorem nonneg (A : ℕ → Finset ℕ) (h r : ℕ) (_ : r<h) : 0 ≤ band A h r := by
  unfold band FloorBits.B
  positivity

theorem geometric (a : ∀ h, A h ⊆ box h) (q : ∀ d, Law A d p) :
    profile (band A) (p*(1-p)) := fun d => truncated a (q d)

theorem small (a : ∀ h, A h ⊆ box h) (q : ∀ d, Law A d p)
    {s : ℕ → ℕ} (g : Tendsto (fun h => h - s h) atTop atTop) :
    Tendsto (fun h => ∑ r ∈ range (s h), FloorBits.B (A h) h r) atTop (𝓝 0) :=
  FloorBandLimit.small (nonneg A) (geometric a q) g

theorem scaled (a : ∀ h, A h ⊆ box h) (q : ∀ d, Law A d p) :
    Tendsto (fun h => peak (band A) h / (h:ℝ)) atTop (𝓝 (p*(1-p)/2)) :=
  FloorBandLimit.scaled (nonneg A) (geometric a q)

theorem dominates (a : ∀ h, A h ⊆ box h) (q : ∀ d, Law A d p)
    (v : 0 < p*(1-p)) :
    ∀ᶠ h in atTop, ∀ r < h-1, band A h r < band A h (h-1) := by
  have t := geometric a q
  have z := (FloorBandLimit.layer t 1).max (t 2)
  have b := FloorBandLimit.layer t 0
  norm_num at z b
  have l : p*(1-p)/4 < p*(1-p)/2 := by linarith
  obtain ⟨x,o,k⟩ := exists_between l
  filter_upwards [z.eventually (gt_mem_nhds o), b.eventually (lt_mem_nhds k)] with h u y
  have m := lt_trans u y
  intro r w
  apply lt_of_le_of_lt _ m
  by_cases e : r=h-2
  · exact e ▸ le_max_left _ _
  exact le_max_of_le_right (single_le_sum (fun i hi => nonneg A h i
    (by have := mem_range.mp hi; omega)) (mem_range.mpr (by omega : r<h-2)))

#print axioms small
#print axioms scaled
#print axioms dominates
end
end FloorTopLaw

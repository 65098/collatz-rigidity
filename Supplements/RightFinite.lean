import StripHarmonicTree
namespace RightFinite
open StripHarmonic StripHarmonicTree Classical
variable {K : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ} {R : ℝ}
theorem depth (r : 0≤R) {n j y : ℕ} (a : y∈stage K A R n j) : 96*n ≤ j := by
  induction n generalizing j y with
  | zero => simp
  | succ n ih =>
    have b : R < old (stage K A R n) j y := (Finset.mem_filter.mp a).2
    have t : (prior (stage K A R n) j y).Nonempty := by
      by_contra! e
      simp only [old,e,Finset.sum_empty] at b
      exact r.not_gt b
    obtain ⟨k,h⟩ := t
    obtain ⟨_,⟨l,_⟩,v⟩ := Finset.mem_filter.mp h
    have w := ih v
    omega

theorem empty (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (r : 0≤R) (j : ℕ) :
    ¬ ∃ y, ∀ n, y∈stage K A R n j := by
  rintro ⟨y,h⟩
  have e := depth r (h (j+1))
  omega
#print axioms depth
#print axioms empty
end RightFinite

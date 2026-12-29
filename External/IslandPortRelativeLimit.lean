-- Lean 4.30.0-rc2. Sharp order obstruction to uniform row pricing.
import IslandPortRelativeTree
namespace IslandPortRelativeLimit
open IslandPortKernel
theorem peak (R : ℕ → ℕ) (i n : ℕ) : 4*(n:ℝ)*kernel R i n ≤ 1 := by
  unfold kernel
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (((R i:ℝ)+1)-n)]
theorem wide {b : ℕ → ℕ → ℝ} {C : ℝ} (u : Budget b C) (i n : ℕ)
    (p : 0<n) : ∃ t∈Finset.Ico n (2*n), (n:ℝ)*b i t ≤ C := by
  let U := Finset.Ico n (2*n)
  have size : U.card=n := by unfold U;rw [Nat.card_Ico];omega
  have ne := Finset.card_pos.mp (size.symm ▸ p : 0<U.card)
  obtain ⟨t,q,a⟩ := Finset.exists_min_image U (b i) ne
  refine ⟨t,q,le_trans ?_ (u.2.2 i U)⟩
  simpa [size,nsmul_eq_mul] using Finset.sum_le_sum (s:=U) (fun j h => a j h)
#print axioms peak
#print axioms wide
end IslandPortRelativeLimit

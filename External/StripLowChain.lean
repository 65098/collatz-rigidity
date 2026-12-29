-- Lean 4.30.0-rc2. Fixed-depth split window. All nested pairs of survivors,
-- not just the terminal word and its immediate predecessor.
import StripLowOdd
import StripBillBlock
namespace StripLowChain
open StripBillRange GuardSourceTower CrossScale Clock24 Classical Finset
noncomputable section

variable (S : ℕ → Finset ℕ)
def clean (j : ℕ) := S j \ StripLowOdd.bad j
def chain (j y : ℕ) := insert j (visits (clean S) j y)
theorem tail {j k y : ℕ} (v : y∈clean S j) (f : GuardBloomCost.Fits S)
    (l : k∈chain S j y) : y%2^(k+1)∈clean S k := by
  rcases mem_insert.mp l with rfl|h
  · rwa [Nat.mod_eq_of_lt (mem_range.mp (f _ (mem_sdiff.mp v).1))]
  exact (mem_filter.mp h).2

theorem pair {j y n k i m t : ℕ} (v : y∈clean S j) (f : GuardBloomCost.Fits S)
    (l : k∈chain S j y) (w : j+1≤2^n) (e : i+7*n≤k)
    (a : m<2^n) (b : t<2^n)
    (h : run (y%2^(k+1)) m=run (y%2^(i+1)) t) :
    ∃ s<m, run (y%2^(k+1)) s%2=1 ∧ 3*run (y%2^(k+1)) s+1<2^(8*n) := by
  have r : k≤j := by
    rcases mem_insert.mp l with rfl|g
    · exact le_rfl
    exact (mem_range.mp (mem_filter.mp g).1).le
  apply StripLowOdd.low (k:=i) (Nat.mod_lt _ (Nat.two_pow_pos _))
    (mem_sdiff.mp (tail S v f l)).2 (by omega) e a b
  rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i+1≤k+1))]

theorem trim {r H : ℕ} (u : inside S r H) :
    inside (clean S) r H :=
  ⟨fun j => sdiff_subset.trans (u.1 j),fun j y v => u.2 j y (mem_sdiff.mp v).1⟩

theorem one {r H h : ℕ} (u : inside S r H) :
    (∑ x∈S h, (x:ℝ)⁻¹) ≤ (∑ x∈clean S h, (x:ℝ)⁻¹) + 2/((h:ℝ)+1)^2 := by
  have b := Finset.sum_sdiff (show StripLowOdd.bad h ∩ S h ⊆ S h from Finset.inter_subset_right)
    (f:=fun x : ℕ => (x:ℝ)⁻¹)
  rw [show S h \ (StripLowOdd.bad h ∩ S h) = clean S h by ext; simp [clean]] at b
  rw [← b]
  apply add_le_add le_rfl
  apply (sum_le_card_nsmul _ _ ((2:ℝ)^h)⁻¹ (fun y a => ?_)).trans
  · rw [nsmul_eq_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_comm 2,
      ← pow_succ]
    exact_mod_cast (Nat.mul_le_mul_right ((h+1)^2) (Finset.card_le_card (show StripLowOdd.bad h ∩ S h ⊆ StripLowOdd.bad h from Finset.inter_subset_left))).trans
      (StripLowOdd.cap h)
  dsimp only
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (u.2 h y (mem_inter.mp a).2).2.1)

theorem dense : ∃ C : ℝ, 0≤C ∧ ∀ {S : ℕ → Finset ℕ} {r H : ℕ}, inside S r H →
    1≤H → ∀ q N : ℕ, H^2≤N →
    C*((q:ℝ)+1)+H*(∑ j∈range N, 2/((j:ℝ)+1)^2 * (if (S j).Nonempty then 1 else 0)) <
      H*weight S N →
    ∃ j<N, ∃ y∈clean S j, q<(visits (clean S) j y).card := by
  obtain ⟨C,p,g⟩ := StripBillRange.first
  refine ⟨C,p,fun {S r H} u a q N e l => ?_⟩
  by_contra! h
  have b := g (trim S u) a q N e
  have w : weight S N ≤ weight (low (clean S) q) N +
      ∑ j∈range N, 2/((j:ℝ)+1)^2 * (if (S j).Nonempty then 1 else 0) := by
    unfold weight
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j t
    rw [show low (clean S) q j = clean S j from filter_true_of_mem (h j (mem_range.mp t))]
    by_cases z : (S j).Nonempty
    · rw [if_pos z,mul_one];exact one S u
    simp [clean,not_nonempty_iff_eq_empty.mp z]
  apply l.not_ge
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) H)).trans
    (by rw [mul_add];exact add_le_add b le_rfl)

#print axioms pair
#print axioms one
#print axioms dense
end
end StripLowChain

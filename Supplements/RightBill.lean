import StripBillBlock
namespace RightBill
open StripBillBlock StripBillRange GuardSourceTower GuardBloomCost

theorem mono (S : ℕ → Finset ℕ) {N M : ℕ} (p : N ≤ M) : weight S N ≤ weight S M := by
  unfold weight
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono p)
  intros
  exact Finset.sum_nonneg fun x _ => by positivity

theorem anyCut : ∃ C : ℝ, 0≤C ∧ ∀ {S : ℕ → Finset ℕ} {r H : ℕ},
    inside S r H → 1≤H → ∀ k N : ℕ, H*weight (low S k) N ≤ C*((k:ℝ)+1) := by
  obtain ⟨C,c,t⟩ := StripBillRange.first
  refine ⟨C,c,?_⟩
  intro S r H p h k N
  exact (mul_le_mul_of_nonneg_left (mono _ (le_max_left N (H^2))) (Nat.cast_nonneg H)).trans
    (t p h k _ (le_max_right _ _))

theorem anyBlock : ∃ C : ℝ, 0≤C ∧ ∀ {S : ℕ → Finset ℕ} {r H u M : ℕ},
    inside S r H → (∀ i, ∀ _x∈S i, u≤ i ∧ i<u+M) → 1≤H →
    ∀ d N, H*weight (alone S d) N ≤ C*(((M/(d+1):ℕ):ℝ)+2) := by
  obtain ⟨C,c,t⟩ := StripBillBlock.bound
  refine ⟨C,c,?_⟩
  intro S r H u M p b h d N
  exact (mul_le_mul_of_nonneg_left (mono _ (le_max_left N (H^2))) (Nat.cast_nonneg H)).trans
    (t p b h d _ (le_max_right _ _))

#print axioms mono
#print axioms anyCut
#print axioms anyBlock
end RightBill

-- Lean 4.30.0-rc2. Synchronous pruning with an arbitrary new valid cover at each round.
import GuardMissInduced
namespace GuardMissPeel
open GuardMissEnergy GuardMissPair GuardTwinEnergy GuardMissBulk GuardBloomCost GuardSourceTower
open ForestMenuResidual ForestMenuEnergy Finset Classical
noncomputable section
variable (P : Family) (H : ℕ) (V : ℕ → Selection) (R : ℕ → ℝ)
def stage : ℕ → Family
  | 0 => P
  | n+1 => fun i => stage n i \ weak (stage n) H (V n) (R n) i
theorem sub (n i : ℕ) : stage P H V R n i ⊆ P i := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact Finset.sdiff_subset.trans ih

theorem inside {n i x : ℕ} (m : x∈stage P H V R (n+1) i) :
    x∈stage P H V R n i ∧ R n < incoming (stage P H V R n) (V n) i x ∧
      R n < outgoing (stage P H V R n) H (V n) i x := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  refine ⟨a,lt_min_iff.mp (show R n < smaller (stage P H V R n) H (V n) i x from ?_)⟩
  exact lt_of_not_ge (fun z => b (mem_filter.mpr ⟨a,z⟩))

theorem step (n : ℕ) :
    total (stage P H V R n) H ≤ total (stage P H V R (n+1)) H +
      total (weak (stage P H V R n) H (V n) (R n)) H := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold mass
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [stage]
  exact (card_sdiff_add_card_eq_card (show weak (stage P H V R n) H (V n) (R n) i ⊆
    stage P H V R n i from filter_subset _ _)).symm.le

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => S K A C Z
theorem budget : ∃ B : ℝ, 0≤B ∧ ∀ H V R n,
    (∀ t<n, valid K A C Z H (V t)) → (∀ t<n, 0≤R t) →
    total Q H ≤ total (stage Q H V R n) H + 8*capital D*∑ t∈range n, (R t+B) := by
  obtain ⟨B,b,z⟩ := GuardMissInduced.cap K A C Z D
  refine ⟨B,b,fun H V R n => ?_⟩
  induction n with
  | zero => intros;simp [stage]
  | succ n ih =>
    intro a r
    have f := ih (fun t l => a t (by omega)) (fun t l => r t (by omega))
    have g := z H (V n) (a n (by omega)) _ (sub Q H V R n) (R n) (r n (by omega))
    rw [sum_range_succ]
    linarith only [f,g,step Q H V R n]
#print axioms inside
#print axioms budget
end
end GuardMissPeel

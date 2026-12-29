-- Lean 4.30.0-rc2. Number of occupied layers and deadline obstruction.
import GuardFastWindow
namespace GuardFastLength
open GuardFastVisits Classical
noncomputable section
variable (S : ℕ → Finset ℕ) (sub : ∀ j, S j ⊆ DepthPool.pool j)
def active (K T i x H : ℕ) := (Finset.range H).filter fun n => (repeated S K T i x n).Nonempty
theorem width (K T i x H : ℕ) : (active S K T i x H).card ≤ H-(T+1) := by
  have a : active S K T i x H ⊆ Finset.Ico (T+1) H := by
    intro n m
    obtain ⟨u,t,r⟩ := Finset.mem_filter.mp m
    have q := (past S r).2.trans_le (Finset.card_filter_le _ _)
    rw [Finset.card_range] at q
    exact Finset.mem_Ico.mpr ⟨q,Finset.mem_range.mp u⟩
  simpa using Finset.card_le_card a

include sub in
theorem bound (K T i x H : ℕ) :
    GuardFastVisits.sum S K T i x H ≤
    (active S K T i x H).card / (1+(StripWidths.gap i x:ℝ)+(T+2:ℕ).sqrt) := by
  unfold GuardFastVisits.sum
  rw [← Finset.sum_subset (show active S K T i x H ⊆ Finset.range H from Finset.filter_subset _ _) (by
    intro n m b
    have z : repeated S K T i x n = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun v => b (Finset.mem_filter.mpr ⟨m,v⟩))
    simp [share,z])]
  rw [← mul_one ((active S K T i x H).card:ℝ),mul_div_assoc,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n m
  obtain ⟨_,t,r⟩ := Finset.mem_filter.mp m
  have q := (past S r).2.trans_le (Finset.card_filter_le _ _)
  rw [Finset.card_range] at q
  have v : share S K T i x n ≤ 1 := by
    unfold share
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (count S sub K T i x n)) (by positivity)
  exact (div_le_div_of_nonneg_right v (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (Nat.sqrt_le_sqrt (by omega))) _))

include sub in
theorem short {A i x H : ℕ} (b : H ≤ i + A*(StripWidths.gap i x+1)+2) :
    scoreAt S A i x H ≤ 0 := by
  unfold scoreAt GuardRatioHigh.gap
  apply (bound S sub _ _ _ _ _).trans
  have z := width S (StripWidths.gap i x).sqrt (A*(StripWidths.gap i x+1)) i x (H-i-1)
  rw [Nat.sub_eq_zero_of_le (show H-i-1 ≤ A*(StripWidths.gap i x+1)+1 by omega)] at z
  simp [Nat.eq_zero_of_le_zero z]

open GuardBloomBands Filter ForestWindow
theorem fifth (K : ℕ → ℕ → ℕ → ℕ) {T : ℕ → ℕ} (a : Monotone T) {R : ℝ} (b : 0≤R)
    (v : ForestFast.late K T R) (A : ℕ)
    (q : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      (T h-h-2)^5 ≤ A^5*h) : CollatzGoal.FinalBound := by
  apply GuardFastWindow.sufficient K a b (le_refl 0) v A 0
  apply q.mono
  intro k t h l u x e
  refine ⟨0,by simp,?_⟩
  simp only [mul_zero,add_zero]
  apply short _ (ForestWindowGrid.sub _ _)
  have g := (ForestFast.gap K e).2
  have d : T h-h-2 ≤ A*(StripWidths.gap h x+1) := by
    by_contra! n
    have f := Nat.pow_lt_pow_left n (by decide : 5≠0)
    rw [mul_pow] at f
    exact f.not_ge ((t h l u).trans (Nat.mul_le_mul_left _ g.le))
  omega

#print axioms fifth
#print axioms bound
#print axioms short
end
end GuardFastLength

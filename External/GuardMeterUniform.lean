-- Lean 4.30.0-rc2. Uniform bound on the actual deleted mass, on arbitrary tails.
import GuardMeterCut
namespace GuardMeterUniform
open GuardMeterRoots GuardMeterDebit GuardArmStrip GuardRunStack GuardMeterCut
open PrimitiveRoots WordCover Finset Classical Filter
noncomputable section

def excess (T L : ℕ) (A B : Sheet) (h : ℕ) :=
  rate (fun j x => 2^j≤x ∧ Strip T L x) h-rate (remain T L A B) h

theorem uniform {ε : ℝ} (p : 0<ε) : ∃ N : ℕ,
    ∀ T L : ℕ,∀ A B : Sheet,Allowed A → Allowed B →
    ∀ S : Finset ℕ,(∀ h∈S,N≤h) → ∑ h∈S,excess T L A B h<ε := by
  obtain ⟨N,u⟩ := ((tendsto_sum_nat_add penalty).eventually (gt_mem_nhds p)).exists
  refine ⟨N,?_⟩
  intro T L A B a b S g
  have one : Set.InjOn (fun h : ℕ => h-N) (S:Set ℕ) := by
    intro x X y Y e
    have := g x X
    have := g y Y
    dsimp at e;omega
  have v := ((summable_nat_add_iff N).mpr GuardMeterCut.summable).sum_le_tsum
    (S.image (fun h => h-N)) (by
      intro i _
      unfold penalty
      split
      · norm_num
      · unfold charge rate fee;positivity)
  rw [sum_image one] at v
  apply lt_of_le_of_lt _ (v.trans_lt u)
  apply sum_le_sum
  intro h H
  rw [Nat.sub_add_cancel (g h H)]
  exact sub_le_iff_le_add.mpr (GuardMeterCut.row T L h a b)
#print axioms uniform
end
end GuardMeterUniform

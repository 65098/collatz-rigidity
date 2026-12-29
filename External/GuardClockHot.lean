-- Lean 4.30.0-rc2. Distribution of expensive shells, uniform in the entire cover.
import GuardClockPortFloor
namespace GuardClockHot
open GuardClockBands GuardClockMeshCut GuardClockPortFloor GuardClockOneBand
open IslandPortTower Filter GateTest StripMesh Classical
noncomputable section
def hot (b : ℕ → ℝ) (c : ∀ h, Cover h) (k : ℕ) :=
  (zone k).filter fun h => b h < quoteAt (c h)

theorem spread (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∀ c : ∀ i, Cover i,
      δ≤costOf (hot b c k) ∧ δ*k.sqrt≤(hot b c k).card := by
  obtain ⟨ε,p,K,g⟩ := clipped bad
  refine ⟨ε/2,by linarith,fun b u s => ?_⟩
  obtain ⟨J,t⟩ := eventually_atTop.mp ((tendsto_sum_nat_add b).eventually
    (gt_mem_nhds (show (0:ℝ)<ε/2 by linarith)))
  refine ⟨J+K+1,fun k l e c => ?_⟩
  have v : (∑ i ∈ zone k, b i)<ε/2 := by
    unfold zone
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm (k+1)]
    exact lt_of_le_of_lt (((summable_nat_add_iff (k+1)).mpr s).sum_le_tsum _
      (fun _ _ => u _)) (t _ (by omega))
  have y : ε/2≤costOf (hot b c k) := by
    have z : (∑ i ∈ zone k, min (price i) (quoteAt (c i))) ≤
        ∑ i ∈ zone k, (b i+if b i < quoteAt (c i) then price i else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (min_le_left _ _).trans (le_add_of_nonneg_left (u i))
      rename_i r
      exact (min_le_right _ _).trans (by simpa using le_of_not_gt r)
    rw [Finset.sum_add_distrib,← Finset.sum_filter] at z
    unfold costOf hot
    linarith [g k (by omega) e c]
  refine ⟨y,?_⟩
  apply (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _)).trans
  unfold costOf
  rw [Finset.sum_mul]
  apply le_trans _ (by simp : (∑ _i ∈ hot b c k, (1:ℝ)) ≤ _)
  apply Finset.sum_le_sum
  intro i m
  have a := (Finset.mem_Ico.mp (Finset.mem_filter.mp m).1).1
  have r := Nat.sqrt_le_sqrt (by omega : k≤ i-1)
  have f : 1≤k.sqrt := Nat.sqrt_le_sqrt (by omega : 1≤k)
  have q : (0:ℝ)<(i-1).sqrt := by exact_mod_cast (by omega : 0<(i-1).sqrt)
  unfold price
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ q,one_mul]
  exact_mod_cast r

theorem interval (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ J≥K, ∀ c : ∀ i, Cover i,
      δ*J.sqrt≤((block J).filter fun h => b h < quoteAt (c h)).card := by
  obtain ⟨δ,p,v⟩ := spread bad
  refine ⟨δ,p,fun b l s => ?_⟩
  obtain ⟨K,t⟩ := v b l s
  refine ⟨K,fun J a c => ?_⟩
  obtain ⟨k,u,e,w⟩ := embed J
  apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card
    (show hot b c k ⊆ (block J).filter fun h => b h < quoteAt (c h) from
      fun i m => Finset.mem_filter.mpr ⟨w (Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩)))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sqrt_le_sqrt u)) p.le).trans
    (t k (a.trans u) e c).2

#print axioms spread
#print axioms interval
end
end GuardClockHot

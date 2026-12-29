-- Lean 4.30.0-rc2. Simultaneous deletion for all admissible widths, counts and schedules.
import IslandPortMenuFee
import ForestTwinHarmonic
import ForestSeparated
namespace IslandPortMenuPool
open IslandPortMultiAnchor IslandPortMultiRead IslandPortMenuFee StripAnchor
open GuardSourceTower ForestTwin Filter Classical
noncomputable section
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → Table)

def keys (j : ℕ) := ((Finset.range (j+2)) ×ˢ (Finset.range (j+2))).filter
    fun z => 96≤z.1 ∧ j≤z.1^8 ∧ 1≤z.2
def loss (j : ℕ) := (keys j).biUnion fun z => captured C Z j z.1 z.2

theorem paid (p : FitsBook C Z) : Summable (mass (loss C Z)) := by
  obtain ⟨N,v⟩ := eventually_atTop.mp eventuallySmall
  apply Summable.of_norm_bounded_eventually
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (N^8)] with j l
  unfold mass loss
  rw [Real.norm_of_nonneg (by positivity),Nat.cast_add,Nat.cast_ofNat]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le)
    (by positivity : (0:ℝ)≤2^(j+1))).trans
  rw [Nat.cast_sum,Finset.sum_div]
  have q (z) (b : z∈keys j) :
      ((captured C Z j z.1 z.2).card:ℝ)/2^(j+1) ≤ 1/((j:ℝ)+2)^4 := by
    obtain ⟨_,a,t,r⟩ := Finset.mem_filter.mp b
    exact one p a t r (v _ (by
      by_contra! e
      exact l.not_ge (t.trans (Nat.pow_le_pow_left e.le 8))))
  apply (Finset.sum_le_card_nsmul _ _ _ q).trans
  have z : ((keys j).card:ℝ) ≤ ((j:ℝ)+2)^2 := by
    have g := Finset.card_le_card (show keys j ⊆
      (Finset.range (j+2)) ×ˢ (Finset.range (j+2)) from Finset.filter_subset _ _)
    rw [Finset.card_product,Finset.card_range] at g
    rw [pow_two];exact_mod_cast g
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right z (by positivity)).trans
  exact le_of_eq (by field_simp)

variable {C Z}
theorem fails {j y W : ℕ} {U : Finset ℕ} (f : y<2^(j+1)) (v : y∉loss C Z j)
    (w : 96≤W) (b : j≤W^8) (ne : U.Nonempty) (s : ∀ t∈U,W≤t ∧ t≤j+1)
    (u : sep W U) {c : ℕ} (m : c∈C j W U.card) :
    ∃ t∈U, ¬hit (Z j W U.card c) W t y := by
  by_contra! a
  obtain ⟨t,q⟩ := ne
  have l := s t q
  have sub : U⊆Finset.range (j+2) := fun i v => Finset.mem_range.mpr (by have := s i v;omega)
  have sn : U.card<j+2 := by
    have g : U⊆Finset.Ico 1 (j+2) := fun i v => Finset.mem_Ico.mpr (by have := s i v;omega)
    have h := Finset.card_le_card g
    rw [Nat.card_Ico] at h;omega
  apply v
  refine Finset.mem_biUnion.mpr ⟨(W,U.card),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp;omega),Finset.mem_range.mpr sn⟩,
      w,b,Finset.card_pos.mpr ⟨t,q⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr f,?_⟩⟩
  exact ⟨c,m,U,sub,rfl,fun i e => (s i e).1,u,a⟩

theorem survives (p : FitsBook C Z) (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ}
    (va : IslandPortIterLog.Valid A) (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (R : ℝ) :
    ¬Summable (mass (fun j => (pool K A j \ GuardRatioHarmonic.cheap (pool K A) R j) \ loss C Z j)) :=
  ForestRich.remove (ForestTwinHarmonic.survives K va bad R) (paid C Z p)
#print axioms survives
#print axioms fails
end
end IslandPortMenuPool

-- Lean 4.30.0-rc2. Loss when the visit count is restarted after deletions.
-- The conditional lower survival comparison and reindexing follow ForestReverse.
import GuardHarmonicCost
namespace GuardScoreLoss
open GuardFastVisits GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn
open StripStopping GuardSourceTower Classical
noncomputable section
variable (S U : ℕ → Finset ℕ)
def gone (j : ℕ) := S j \ U j
def loss (K T i x n : ℕ) := repeated S K T i x n \ repeated U K T i x n
theorem cover (K T i x n : ℕ) : loss S U K T i x n ⊆
    words (gone S U) K i x n ∪ low (words U K i x) T n := by
  intro t v
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp v
  obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp a).1
  obtain ⟨m,e⟩ := Finset.mem_filter.mp p
  obtain ⟨z,l⟩ := Finset.mem_filter.mp m
  apply Finset.mem_union.mpr
  by_cases u : y∈U (i+(n+1))
  · have w : y/2^(i+1) ∈ words U K i x n := Finset.mem_image.mpr
      ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨u,l⟩,e⟩,rfl⟩
    exact .inr (Finset.mem_filter.mpr ⟨w,le_of_not_gt (fun q => b (Finset.mem_filter.mpr ⟨w,q⟩))⟩)
  exact .inl (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨z,u⟩,l⟩,e⟩,rfl⟩)

theorem term (D : ActiveWalk.Budget) {i x : ℕ} (reg : StripWidths.Regular i x) (K T n : ℕ) :
    (share S K T i x n - share U K T i x n) / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) * fee i x ≤
      4 * mass (loss S U K T i x) n := by
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool i reg.1)
  obtain ⟨s,_,e,_,pos⟩ := StripWidths.state reg
  have gap : (1:ℝ) ≤ StripWidths.gap i x := by exact_mod_cast (show 1≤StripWidths.gap i x by omega)
  have y : fee i x / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) ≤ 4*StripLaw.portion i x (n+1) := by
    have u := (sandwich D p reg.2 (n+1)).1
    have a : fee i x / (1+(StripWidths.gap i x:ℝ)+(n+1:ℕ).sqrt) ≤
        2 * curve (AdjacentSmall.gap x (i+1)) (n+1) := by
      unfold fee curve
      unfold StripWidths.gap at *
      rw [add_comm (1:ℝ) _,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [u,a]
  let d := (survivors i x (i+(n+1))).card
  let L := ((loss S U K T i x n).card:ℝ)
  have a : share S K T i x n - share U K T i x n ≤ L/d := by
    unfold share
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    unfold L loss
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by have := Finset.card_le_card (Finset.inter_subset_right
      (s₁:=repeated S K T i x n) (s₂:=repeated U K T i x n))
                              have := Finset.card_sdiff_add_card_inter (repeated S K T i x n) (repeated U K T i x n)
                              omega)
  have eq : StripLaw.portion i x (n+1) = (d:ℝ)/2^(n+1) := by unfold d survivors;rw [Nat.add_sub_cancel_left];rfl
  rw [eq] at y
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a (by positivity))
    (show 0≤fee i x by unfold fee; positivity))
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left y (by unfold L;positivity : 0≤L/d))
  change _ ≤ 4 * (L/2^(n+1))
  by_cases h : d=0
  · rw [h];simp;unfold L;positivity
  exact le_of_eq (by field_simp)

theorem localBound (D : ActiveWalk.Budget) {i x : ℕ} (reg : StripWidths.Regular i x)
    (sub : ∀ j, U j ⊆ DepthPool.pool j) (A H : ℕ) :
    (scoreAt S A i x H - scoreAt U A i x H)*fee i x ≤
      4*(volume (gone S U) i x H + ((A*(GuardRatioHigh.gap i x+1)+1:ℕ):ℝ)) := by
  let K := (GuardRatioHigh.gap i x).sqrt
  let T := A*(GuardRatioHigh.gap i x+1)
  let f := fun n : ℕ => i+(n+1)
  let R := Finset.range (H-i-1)
  have inj : Set.InjOn f (R : Set ℕ) := by intro a _ b _ e;unfold f at e;omega
  have inc : R.image f ⊆ (Finset.range H).filter (fun j => i≤j) := by
    intro y hy
    obtain ⟨n,q,rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_range.mp q
    unfold f
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  let G := fun j => ((fiber (gone S U) i x j).card:ℝ)/2^(j-i)
  have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=G) inc (fun j _ _ => by unfold G;positivity)
  rw [Finset.sum_image inj] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add u
    (IslandPortReserve.lowTotal (GuardFastVisits.fits U sub K i x) T (H-i-1))) (by norm_num : (0:ℝ)≤4))
  unfold scoreAt GuardFastVisits.sum GuardBloomCost.total
  rw [← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [← sub_div]
  apply (term S U D reg K T n).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold G f mass
  rw [Nat.add_sub_cancel_left,← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply ((Finset.card_le_card (cover S U K T i x n)).trans (Finset.card_union_le _ _)).trans
  rw [GuardFastVisits.size]
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro y m
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1,(Finset.mem_filter.mp m).2⟩
#print axioms localBound
end
end GuardScoreLoss

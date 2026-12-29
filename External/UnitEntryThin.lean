import UnitEntryPeak

/-! Uniform frequency bound for freely selected incoming depths.
The cut-off is independent of the finite set of positions. -/
namespace UnitEntryThin
open Finset UnitEntryPeak UnitEntry CrossScale Filter Topology
noncomputable section
open scoped Classical
variable {x : ℕ}

def large (x : ℕ) (ε : ℝ) (L : ℕ) (I : Finset ℕ) :=
  I.filter fun i => ∃ j, ε / L ≤ f x i j

theorem frequency (a : x%2=1) (h : Function.Injective (run x)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ I : Finset ℕ, ((large x ε L I).card : ℝ) < ε * L := by
  obtain ⟨s,b⟩ := UnitEntryPeak.all a h
  obtain ⟨A,t⟩ := summable_iff_vanishing_norm.mp s (ε^2/2) (by positivity)
  obtain ⟨N,q⟩ := exists_nat_gt (2*(A.card : ℝ)/ε)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with L hl pl
  intro I
  let J := large x ε L I
  have r : (0:ℝ) < L := by exact_mod_cast pl
  have small : ((J ∩ A).card : ℝ) < ε * L / 2 := by
    have u := (div_lt_iff₀ p).mp (q.trans_le (show (N:ℝ) ≤ L by exact_mod_cast hl))
    have v : ((J ∩ A).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card inter_subset_right
    linarith
  have w : ((J \ A).card : ℝ) * (ε/L) < ε^2/2 := by
    apply lt_of_le_of_lt _ (t (J \ A) sdiff_disjoint)
    refine le_trans ?_ (Real.le_norm_self _)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp (show i ∈ large x ε L I from (mem_sdiff.mp hi).1)).2
    exact hj.trans (b i j)
  have rest : ((J \ A).card : ℝ) < ε * L / 2 := by
    rw [← mul_div_assoc,div_lt_iff₀ r] at w
    apply lt_of_mul_lt_mul_right _ p.le
    linarith
  have c : ((J \ A).card : ℝ) + (J ∩ A).card = J.card := by
    exact_mod_cast card_sdiff_add_card_inter J A
  change (J.card : ℝ) < _
  linarith

theorem blocks (a : x%2=1) (h : Function.Injective (run x))
    (I : ℕ → Finset ℕ) (d : Pairwise (fun m n => Disjoint (I m) (I n))) (j : ℕ → ℕ → ℕ) :
    Summable (fun m => ∑ i ∈ I m, f x i (j m i)) := by
  obtain ⟨s,b⟩ := UnitEntryPeak.all a h
  refine summable_of_sum_le (c:=∑' i, major x i)
    (fun _ => sum_nonneg fun _ _ => UnitEntry.pos a _ _) ?_
  intro U
  have u := s.sum_le_tsum (U.biUnion I) (fun i _ => (UnitEntry.pos a i 0).trans (b i 0))
  rw [sum_biUnion (fun m _ n _ hmn => d hmn)] at u
  exact le_trans (sum_le_sum fun m _ => sum_le_sum fun i _ => b i (j m i)) u

theorem vanish (a : x%2=1) (h : Function.Injective (run x))
    (I : ℕ → Finset ℕ) (d : Pairwise (fun m n => Disjoint (I m) (I n))) (j : ℕ → ℕ → ℕ) :
    Tendsto (fun m => ∑ i ∈ I m, f x i (j m i)) atTop (𝓝 0) :=
  (blocks a h I d j).tendsto_atTop_zero

theorem obstruction (a : x%2=1) {ε : ℝ} (p : 0 < ε)
    (many : ∃ᶠ L : ℕ in atTop, ∃ I : Finset ℕ, ε * L ≤ ((large x ε L I).card : ℝ)) :
    ¬ Function.Injective (run x) := by
  intro h
  obtain ⟨L,⟨I,w⟩,u⟩ := (many.and_eventually (frequency a h p)).exists
  exact (u I).not_ge w

theorem dyadic (a : x%2=1) (h : Function.Injective (run x)) (j : ℕ → ℕ → ℕ) :
    Tendsto (fun m : ℕ => ∑ i ∈ Ico (2^m) (2^(m+1)), f x i (j m i)) atTop (𝓝 0) := by
  apply vanish a h (fun m => Ico (2^m) (2^(m+1))) _ j
  intro m n hmn
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨mi,im⟩ := mem_Ico.mp hi
  obtain ⟨ni,ine⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hmn with lt | gt
  · exact (im.trans_le (Nat.pow_le_pow_right (by decide) lt)).not_ge ni
  · exact (ine.trans_le (Nat.pow_le_pow_right (by decide) gt)).not_ge mi

#print axioms obstruction
#print axioms dyadic
#print axioms frequency
#print axioms blocks
#print axioms vanish
end
end UnitEntryThin

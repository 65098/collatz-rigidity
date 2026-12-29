import GuardMassCube
import ForestSmallFraction

namespace ForestCubeDensity
open GuardMassReduce GuardMassDigit GuardMassCube ForestSmallFraction
open Finset Classical Filter

theorem leOne {P : ℕ → Finset ℕ} (s : ∀ j, P j ⊆ DepthPool.pool j) (j : ℕ) :
    fraction P j ≤ 1 := by
  have sub : P j ⊆ ForestLiveRate.livePool j := by
    intro x h
    have m := s j h
    have z := GuardBloomCost.fitsPool j m
    have g := (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).2.1.1.2
    exact mem_filter.mpr ⟨z,fun e => StripIntercept.never (fun u => g.2 (u.mp g.1)) _ _ e.1⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card sub)) (by positivity)

theorem frequent (P : ℕ → Finset ℕ) (s : ∀ j, P j ⊆ DepthPool.pool j) (p : ¬Small P) :
    ∃ δ : ℝ, 0<δ ∧ ∃ᶠ q : ℕ in atTop,
      δ*q^2 < (((range (q^2)).filter fun j => δ < fraction P j).card:ℝ) := by
  rw [ForestSmallFraction.criterion P s] at p
  push Not at p
  obtain ⟨ε,e,h⟩ := p
  refine ⟨ε/2,by positivity,frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨q,v⟩ := h ((N:ℝ)^2) (by positivity)
  have a := sum_le_card_nsmul _ _ (1:ℝ) (fun i (_ : i∈range (q^2)) => leOne s i)
  rw [nsmul_eq_mul, mul_one,card_range,Nat.cast_pow] at a
  have t : N≤q := by
    by_contra! b
    have z : (q:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
    linarith [mul_nonneg e.le (sq_nonneg (q:ℝ))]
  refine ⟨q,t,?_⟩
  let T := range (q^2)
  let F := fun j => ε/2 < fraction P j
  have u := sum_le_card_nsmul _ _ (1:ℝ)
    (fun i (_ : i∈T.filter F) => leOne s i)
  have b := sum_le_card_nsmul _ _ (ε/2)
    (fun i (m : i∈T.filter (fun j => ¬F j)) => le_of_not_gt (mem_filter.mp m).2)
  rw [nsmul_eq_mul,mul_one] at u
  rw [nsmul_eq_mul] at b
  have w : ((T.filter (fun j => ¬F j)).card:ℝ) ≤ (q:ℝ)^2 := by
    simpa [T] using (Nat.cast_le (α:=ℝ)).mpr (card_filter_le T (fun j => ¬F j))
  have c := b.trans (mul_le_mul_of_nonneg_right w (by positivity))
  have z := sum_filter_add_sum_filter_not T F (fraction P)
  change _ < ((T.filter F).card:ℝ)
  change _ < ∑ j∈T, fraction P j at v
  linarith only [z,u,c,v,sq_nonneg (N:ℝ)]

theorem forced (P : ℕ → Finset ℕ) (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P)
    (W n : ℕ) :
    ∃ T, Cube W n T ∧ T.card=2^n ∧ ∃ b<2^(T.sup id), ∃ δ : ℝ, 0<δ ∧
      ∃ᶠ q : ℕ in atTop, δ*q^2 <
        (((range (q^2)).filter fun j => δ < fraction (word (pattern P T) (T.sup id) b) j).card:ℝ) := by
  obtain ⟨T,a,c,b,l,v⟩ := GuardMassCube.forced P s p W n
  exact ⟨T,a,c,b,l,frequent _ (fun j => (filter_subset _ _).trans ((filter_subset _ _).trans (s j))) v⟩

#print axioms forced
end ForestCubeDensity

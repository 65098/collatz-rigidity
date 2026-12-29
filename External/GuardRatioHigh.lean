-- Lean 4.30.0-rc2. Large parent-dependent delays and large descendant gaps on the same returns.
import StripScaled
import ForestLow
namespace GuardRatioHigh
open GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn StripStopping DepthPool
open Classical
noncomputable section

def share (K i x j : ℕ) :=
  ((fiber (StripVolume.high K) i x j).card:ℝ)/(survivors i x j).card
def tail (K T i x H : ℕ) :=
  ∑ j∈(Finset.range H).filter (fun j => i+T≤j),
    share K i x j/(1+((j-i).sqrt:ℝ))

theorem subset (K i x j : ℕ) : fiber (StripVolume.high K) i x j ⊆ fiber pool i x j :=
  Finset.filter_subset_filter _ (Finset.filter_subset _ _)

theorem cap {i j : ℕ} (a : i≤j) (x K : ℕ) : share K i x j≤1 := by
  apply le_trans _ (exactRate a x).1
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (subset K i x j)))
    (by positivity)

theorem term (D : ActiveWalk.Budget) {i x j : ℕ} (p : x<2^(i+1))
    (q : x∉StripLaw.except i) (a : i≤j) (K : ℕ) :
    ((fiber (StripVolume.high K) i x j).card:ℝ)/2^(j-i) ≤
      factor D*fee i x*(share K i x j/(1+((j-i).sqrt:ℝ))) := by
  have b : ((fiber (StripVolume.high K) i x j).card:ℝ)/2^(j-i) =
      StripLaw.portion i x (j-i)*share K i x j := by
    change _ = (((survivors i x j).card:ℝ)/2^(j-i))*share K i x j
    unfold share
    by_cases z : (survivors i x j).card=0
    · have l := (Finset.card_le_card (subset K i x j)).trans (inclusion a x)
      simp [Nat.eq_zero_of_le_zero (l.trans z.le)]
    field_simp
  rw [b]
  have u := (sandwich D p q (j-i)).2
  apply (mul_le_mul_of_nonneg_right u (show 0≤share K i x j by unfold share;positivity)).trans
  have v : curve (AdjacentSmall.gap x (i+1)) (j-i) ≤ fee i x/(1+((j-i).sqrt:ℝ)) := by
    unfold curve fee StripWidths.gap
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (GuardWalkRich.pos D).le)
    (show 0≤share K i x j by unfold share;positivity)).trans
  exact le_of_eq (by ring)

theorem total (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    (K T H : ℕ) : volume pool i x H ≤ 14*((K:ℝ)+1)*(1+D.B+K)+T+
      factor D*fee i x*tail K T i x H := by
  apply (StripVolume.split i x H K).trans
  rw [add_assoc]
  apply add_le_add (ForestLow.bound D p q K H)
  unfold volume
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => i+T≤j),add_comm]
  apply add_le_add
  · apply (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun j m => ?_)).trans
    · rw [nsmul_eq_mul,mul_one]
      have sub : ((Finset.range H).filter fun j => i≤j).filter (fun j => ¬i+T≤j) ⊆
          Finset.Ico i (i+T) := fun j m => Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2,lt_of_not_ge (Finset.mem_filter.mp m).2⟩
      exact Nat.cast_le.mpr (by simpa using Finset.card_le_card sub)
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Finset.card_le_card (subset K i x j)).trans (IslandPortRelative.trivialBound
      GuardBloomCost.fitsPool (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 x)
  unfold tail
  rw [Finset.mul_sum,Finset.filter_filter]
  have e : (Finset.range H).filter (fun j => i≤j ∧ i+T≤j)=(Finset.range H).filter (fun j => i+T≤j) := by ext j;simp only [Finset.mem_filter,Finset.mem_range];omega
  rw [e]
  apply Finset.sum_le_sum
  intro j m
  exact term D p q (by have := (Finset.mem_filter.mp m).2;omega) K

def gap (i x : ℕ) := StripWidths.gap i x
def score (A i x H : ℕ) := tail (gap i x).sqrt (A*(gap i x+1)) i x H
def charge (D : ActiveWalk.Budget) (A : ℕ) (C : ℝ) := 14*(4+2*D.B)+A+factor D*C

theorem scored (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    {A H : ℕ} {C : ℝ} (s : score A i x H≤C) : volume pool i x H ≤ charge D A C * fee i x := by
  let g := gap i x
  have a : (g.sqrt:ℝ)*g.sqrt≤g := by exact_mod_cast Nat.sqrt_le g
  have b : (g.sqrt:ℝ)≤g := by exact_mod_cast Nat.sqrt_le_self g
  have c : fee i x=1+(g:ℝ) := rfl
  have v : 14*((g.sqrt:ℝ)+1)*(1+D.B+g.sqrt)≤14*(4+2*D.B)*fee i x := by
    rw [c]
    nlinarith [D.pos,mul_le_mul_of_nonneg_left b (show 0≤D.B by linarith [D.pos]),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) (show 0≤D.B by linarith [D.pos])]
  apply (total D p q g.sqrt (A*(g+1)) H).trans
  have r := mul_le_mul_of_nonneg_left s (mul_nonneg (GuardWalkRich.pos D).le
    (show 0≤fee i x by rw [c];positivity))
  unfold score at r
  unfold g at *
  unfold charge
  push_cast
  rw [c] at *
  linarith only [v,r]
#print axioms scored
end
end GuardRatioHigh

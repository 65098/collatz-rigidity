import GuardRatioHigh

namespace ForestRatio
open GuardWalkVolume GuardWalkWeight ForestReturn IslandPortReturn StripStopping
open GuardRatioHigh Classical
noncomputable section

def high (S : ℕ → Finset ℕ) (K j : ℕ) :=
  (S j).filter (fun y => K < StripWidths.gap j y)

variable (S : ℕ → Finset ℕ)

def share (K i x j : ℕ) :=
  ((fiber (high S K) i x j).card:ℝ)/(survivors i x j).card
def tail (K T i x H : ℕ) :=
  ∑ j∈(Finset.range H).filter (fun j => i+T≤j),
    share S K i x j/(1+((j-i).sqrt:ℝ))

def score (A i x H : ℕ) := tail S (gap i x).sqrt (A*(gap i x+1)) i x H

variable {S}

theorem subset (sub : ∀ j, S j ⊆ DepthPool.pool j) (K i x j : ℕ) :
    fiber (high S K) i x j ⊆ fiber DepthPool.pool i x j :=
  Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (sub j))

theorem split (sub : ∀ j, S j ⊆ DepthPool.pool j) (i x H K : ℕ) :
    volume S i x H ≤ volume (StripVolume.low K) i x H + volume (high S K) i x H := by
  unfold volume
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro y v
  obtain ⟨a,b⟩ := Finset.mem_filter.mp v
  rcases le_or_gt (StripWidths.gap j y) K with l|l
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub j a,l⟩,b⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a,l⟩,b⟩)

theorem term (sub : ∀ j, S j ⊆ DepthPool.pool j) (D : ActiveWalk.Budget) {i x j : ℕ} (p : x<2^(i+1))
    (q : x∉StripLaw.except i) (a : i≤j) (K : ℕ) :
    ((fiber (high S K) i x j).card:ℝ)/2^(j-i) ≤
      factor D*fee i x*(share S K i x j/(1+((j-i).sqrt:ℝ))) := by
  have b : ((fiber (high S K) i x j).card:ℝ)/2^(j-i) =
      StripLaw.portion i x (j-i)*share S K i x j := by
    change _ = (((survivors i x j).card:ℝ)/2^(j-i))*share S K i x j
    unfold share
    by_cases z : (survivors i x j).card=0
    · have l := (Finset.card_le_card (subset sub K i x j)).trans (inclusion a x)
      simp [Nat.eq_zero_of_le_zero (l.trans z.le)]
    field_simp
  rw [b]
  have u := (sandwich D p q (j-i)).2
  apply (mul_le_mul_of_nonneg_right u (show 0≤share S K i x j by unfold share;positivity)).trans
  have v : curve (AdjacentSmall.gap x (i+1)) (j-i) ≤ fee i x/(1+((j-i).sqrt:ℝ)) := by
    unfold curve fee StripWidths.gap
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (GuardWalkRich.pos D).le)
    (show 0≤share S K i x j by unfold share;positivity)).trans
  exact le_of_eq (by ring)

theorem total (sub : ∀ j, S j ⊆ DepthPool.pool j) (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    (K T H : ℕ) : volume S i x H ≤ 14*((K:ℝ)+1)*(1+D.B+K)+T+
      factor D*fee i x*tail S K T i x H := by
  apply (split sub i x H K).trans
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
    exact_mod_cast (Finset.card_le_card (subset sub K i x j)).trans (IslandPortRelative.trivialBound
      GuardBloomCost.fitsPool (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 x)
  unfold tail
  rw [Finset.mul_sum,Finset.filter_filter]
  have e : (Finset.range H).filter (fun j => i≤j ∧ i+T≤j)=(Finset.range H).filter (fun j => i+T≤j) := by ext j;simp only [Finset.mem_filter,Finset.mem_range];omega
  rw [e]
  apply Finset.sum_le_sum
  intro j m
  exact term sub D (i:=i) (j:=j) p q (by have := (Finset.mem_filter.mp m).2;omega) K

theorem scored (sub : ∀ j, S j ⊆ DepthPool.pool j) (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉StripLaw.except i)
    {A H : ℕ} {C : ℝ} (s : score S A i x H≤C) : volume S i x H ≤ charge D A C * fee i x := by
  let g := gap i x
  have a : (g.sqrt:ℝ)*g.sqrt≤g := by exact_mod_cast Nat.sqrt_le g
  have b : (g.sqrt:ℝ)≤g := by exact_mod_cast Nat.sqrt_le_self g
  have c : fee i x=1+(g:ℝ) := rfl
  have v : 14*((g.sqrt:ℝ)+1)*(1+D.B+g.sqrt)≤14*(4+2*D.B)*fee i x := by
    rw [c]
    nlinarith [D.pos,mul_le_mul_of_nonneg_left b (show 0≤D.B by linarith [D.pos]),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) (show 0≤D.B by linarith [D.pos])]
  apply (total sub D p q g.sqrt (A*(g+1)) H).trans
  have r := mul_le_mul_of_nonneg_left s (mul_nonneg (GuardWalkRich.pos D).le
    (show 0≤fee i x by rw [c];positivity))
  unfold score at r
  unfold g at *
  unfold charge
  push_cast
  rw [c] at *
  linarith only [v,r]
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRatio.term, #[`ForestRatio.subset, `GuardWalkVolume.sandwich]),
      (`ForestRatio.total, #[`ForestRatio.term, `ForestRatio.split, `ForestLow.bound]),
      (`ForestRatio.scored, #[`ForestRatio.total, `GuardRatioHigh.charge])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRatio

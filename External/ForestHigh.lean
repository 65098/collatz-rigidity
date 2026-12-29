import ForestLow
import ForestScaledDrop
import IslandPortFirstSplit

namespace ForestHigh
open IslandPortThin IslandPortLocalMass IslandPortLateFee GuardSourceTower
open GuardBloomBands IslandPortOnline IslandPortSubgrid ForestReturn Filter GateTest Classical
open GuardWalkVolume GuardWalkWeight
noncomputable section

def fee (D : ActiveWalk.Budget) (K : ℕ) := 14*((K:ℝ)+1)*(1+D.B+K)
def target (D : ActiveWalk.Budget) (K : ℕ) (C : ℝ) := 4*fee D K + C + factor D*C

def threshold (K h x : ℕ) := K+(StripWidths.gap h x+1).sqrt

theorem price (D : ActiveWalk.Budget) (K h x : ℕ) :
    fee D (threshold K h x) ≤ 4*fee D K * StripStopping.fee h x := by
  let s := (StripWidths.gap h x+1).sqrt
  have p : 1≤s := Nat.sqrt_le_sqrt (Nat.le_add_left 1 (StripWidths.gap h x))
  have u : (1:ℝ)≤s := by exact_mod_cast p
  have v : (s:ℝ)^2 ≤ StripStopping.fee h x := by
    unfold StripStopping.fee
    rw [add_comm]
    exact_mod_cast (show s^2 ≤ StripWidths.gap h x+1 by rw [pow_two]; exact Nat.sqrt_le _)
  have z := D.pos
  have l : (K:ℝ)+s+1 ≤ 2*(K+1:ℝ)*s := by nlinarith
  have r : 1+D.B+((K:ℝ)+s) ≤ 2*(1+D.B+K)*s := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left v (by unfold fee; positivity : 0≤4*fee D K))
  unfold fee threshold
  push_cast
  change 14*((K:ℝ)+s+1)*(1+D.B+(K+s:ℝ)) ≤ _
  apply (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤14)) r
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem compare {T : ℕ → ℕ} (i x H : ℕ) :
    volume (early T) i x H ≤ volume DepthPool.pool i x H := by
  unfold volume
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.sdiff_subset.trans Finset.sdiff_subset)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {T : ℕ → ℕ}
    (q : Summable (mass (long T base))) {C : ℝ} (c : 0≤C) (w K : ℕ) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        ∀ x∈S, ∀ r<2^w, let y := x+2^(h+1)*r
        C * StripStopping.fee h x < volume (StripVolume.high (threshold K h x)) (h+w) y (T h) ∧ C * StripStopping.fee h x < ledger (h+w) y (T h) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have f := GuardWalkRich.pos D
  have a : 0≤fee D K := by unfold fee; have := D.pos; positivity
  have t : 0≤target D K C := by unfold target; positivity
  let E := fun i => GuardWalkRich.drop D C w i ∪ ForestScaledDrop.drop T (target D K C) w i
  have e : Summable (mass E) := by
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
      ((GuardWalkRich.paid D c w).add (ForestScaledDrop.paid q t w))
    intro i
    unfold mass E
    rw [← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)
  filter_upwards [IslandPortPredictBand.forced E e bad] with k b
  obtain ⟨h,l,u,_,g⟩ := b
  refine ⟨h,l,u,fun L v z => ?_⟩
  obtain ⟨B,F,S,I,J,m,s,o⟩ := g L v z
  refine ⟨B,F,S,I,J,m,o,fun x p r b => ?_⟩
  have ex := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ (Finset.mem_filter.mp (s p)).1)).2
  have root := m.1 p
  have px := Finset.mem_range.mp (GuardBloomCost.fitsPool h root)
  let y := x+2^(h+1)*r
  have py : y<2^(h+w+1) := by
    have o := Nat.mul_le_mul_left (2^(h+1)) b
    rw [Nat.mul_succ,← pow_add,show h+1+w=h+w+1 by omega] at o
    unfold y;omega
  have reg : y∉StripLaw.except (h+w) := by
    intro j
    exact ex (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨y,j,by unfold y;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt px]⟩)))))
  have localRoot : x∈early T h := by
    have d : x∉ForestScaledDrop.drop T (target D K C) w h :=
      fun a => ex (Finset.mem_union.mpr (.inr a))
    simp only [ForestScaledDrop.drop,Finset.mem_union,not_or] at d
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨root,d.1⟩,d.2.1⟩
  have large : target D K C * StripStopping.fee h x < volume (early T) (h+w) y (T h) := by
    by_contra! n
    apply ex
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr b,Finset.mem_filter.mpr
        ⟨localRoot,fun N => (cutoff (Finset.mem_sdiff.mp localRoot).1 w r N).trans n⟩⟩))))))
  have big := large.trans_le (compare _ _ _)
  unfold target at big
  change C * StripStopping.fee h x < volume (StripVolume.high (threshold K h x)) (h+w) y (T h) ∧ C * StripStopping.fee h x < ledger (h+w) y (T h)
  have pos : 0≤StripStopping.fee h x := by unfold StripStopping.fee; positivity
  constructor
  · have z := (ForestLow.bound D py reg (threshold K h x) (T h)).trans (price D K h x)
    linarith only [big,z,StripVolume.split (h+w) y (T h) (threshold K h x),mul_nonneg (mul_nonneg f.le c) pos]
  apply lt_of_mul_lt_mul_left _ f.le
  linarith only [big,mul_nonneg a pos,mul_nonneg c pos,(estimate D py reg (T h)).2]
end

open Lean in
run_cmd do
  let n := `ForestHigh.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestHigh.price, `ForestLow.bound, `GuardWalkWeight.estimate, `IslandPortLocalMass.cutoff] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestHigh

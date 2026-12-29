-- Lean 4.30.0-rc2. Unconditional square-root gap filter and a gap-sized menu of arbitrary layers.
import IslandPortGapLane
namespace IslandPortGapNear
open IslandPortEarliestFee GuardSourceTower IslandPortReturn Classical
open ActiveWalk StripWidths IslandPortGapLane
noncomputable section

variable {P : Pool}
theorem charge {A : ℕ → ℕ → Pool} {C : ℝ} (c : 0≤C)
    (p : ∀ i, ∀ x∈P i, Regular i x)
    (q : ∀ i, ∀ x∈P i, ∀ H, amount A i x H ≤ C*StripStopping.fee i x) :
    Summable (mass (charged P A)) := by
  obtain ⟨D⟩ := existsBudget
  apply summable_of_sum_range_le (c:=C*StripWeighted.stock D P 0) (fun _ => by unfold mass;positivity)
  exact fun H => IslandPortGapFee.cap D (P:=P)
    (fun i x m => GuardBloomCost.fitsPool i (p i x m).1) c (A:=A)
    (fun i x v => q i x (Finset.mem_filter.mp v).1) (fun _ _ v => (Finset.mem_filter.mp v).2) H

def small (i x : ℕ) := fiber (StripVolume.low (gap i x).sqrt) i x

theorem paid (p : ∀ i, ∀ x∈P i, Regular i x) : Summable (mass (charged P small)) := by
  obtain ⟨D⟩ := existsBudget
  have z : 0≤D.B := by linarith [D.pos]
  apply charge (C:=14*(4+2*D.B)) (by positivity) p
  intro i x m H
  have a := p i x m
  apply (ForestLow.bound D (Finset.mem_range.mp (GuardBloomCost.fitsPool i a.1))
    a.2 (gap i x).sqrt H).trans
  let g := gap i x
  have l : (g.sqrt:ℝ)*g.sqrt≤g := by exact_mod_cast Nat.sqrt_le g
  have u : (g.sqrt:ℝ)≤g := by exact_mod_cast Nat.sqrt_le_self g
  change 14*((g.sqrt:ℝ)+1)*(1+D.B+g.sqrt)≤14*(4+2*D.B)*(1+(g:ℝ))
  linarith only [l,u,mul_le_mul_of_nonneg_left u z,z,Nat.cast_nonneg (α:=ℝ) g,mul_nonneg z (Nat.cast_nonneg (α:=ℝ) g)]

def menu (U : ℕ → ℕ → Finset ℕ) (i x j : ℕ) :=
  if j∈U i x then fiber DepthPool.pool i x j else ∅

theorem times (p : ∀ i, ∀ x∈P i, Regular i x) (U : ℕ → ℕ → Finset ℕ)
    (l : ∀ i, ∀ x∈P i, (U i x).card≤gap i x+1) :
    Summable (mass (charged P (menu U))) := by
  apply charge (C:=1) zero_le_one p
  intro i x m H
  let R := (Finset.range H).filter fun j => i≤j
  apply le_trans (b:=∑ j∈R, if j∈U i x then (1:ℝ) else 0)
  · apply Finset.sum_le_sum
    intro j v
    unfold menu
    split
    · rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast IslandPortThick.trivialBound GuardBloomCost.fitsPool (Finset.mem_filter.mp v).2 x
    simp
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,StripStopping.fee,add_comm]
  exact_mod_cast (Finset.card_le_card (show (R.filter fun j => j∈U i x) ⊆ U i x from
    fun j b => (Finset.mem_filter.mp b).2)).trans (l i x m)
#print axioms paid
#print axioms times
end
end IslandPortGapNear

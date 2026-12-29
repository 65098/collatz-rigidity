-- Lean 4.30.0-rc2. Requires the joint cache through GuardMissInduced.
-- A choice of lower-tail lists at every ancestor, simultaneously, with no
-- modification of the original covers V and no exceptional-ancestor deletion.
import StripLowFiber
import StripFanCore
import GuardMissInduced
namespace StripLowJoint
open GuardMissEnergy GuardMissPair GuardMissBulk GuardTwinEnergy GuardBloomCost GuardSourceTower
open ForestMenuResidual ForestMenuEnergy StripStopping IslandPortReturn Finset Classical
noncomputable section
abbrev Lists := ℕ → ℕ → ℕ → ℕ → Finset ℕ
def fits (Y : Lists) := ∀ i x j n, (Y i x j n).card≤2^n
variable (U : Family) (H : ℕ) (V : Selection) (Y : Lists)
def rest (i x : ℕ) := (∑ j∈(range H).filter (i<·),
   ((((fiber U i x j).filter (keep U V i j)) \ StripLowFiber.book (Y i x) i x j).card:ℝ)/
   2^(j-i))/fee i x

theorem split (p : fits Y) (i x : ℕ) :
    outgoing U H V i x ≤ rest U H V Y i x + (1/((i:ℝ)+1)^2)/fee i x := by
  unfold outgoing rest
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold fee;positivity)
  apply le_trans _ (add_le_add le_rfl (StripLowFiber.total (Y i x) i x (p i x) H))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y m
  by_cases h : y∈StripLowFiber.book (Y i x) i x j
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_sdiff.mpr ⟨m,h⟩)

def weakSide (R : ℝ) := pick U (fun i x => incoming U V i x≤R ∨ rest U H V Y i x≤R)
theorem sub (p : fits Y) (R : ℝ) (j : ℕ) :
    weakSide U H V Y R j ⊆ weak U H V (R+1) j := by
  intro x v
  obtain ⟨m,b⟩ := GuardMissEnergy.picked U v
  refine mem_filter.mpr ⟨m,?_⟩
  change incoming U V j x≤R ∨ rest U H V Y j x≤R at b
  rcases b with a|a
  · exact (min_le_left _ _).trans (a.trans (by linarith))
  apply (min_le_right _ _).trans
  apply (split U H V Y p j x).trans
  apply add_le_add a
  have l : (1:ℝ)≤fee j x := by unfold fee;simp
  rw [div_le_iff₀ (by linarith : 0<fee j x),one_mul]
  apply le_trans _ l
  rw [div_le_iff₀ (by positivity),one_mul]
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestMenuEnergy.S K A C Z
theorem cap (D : ActiveWalk.Budget) : ∃ B : ℝ, 0≤B ∧ ∀ H V, valid K A C Z H V →
    ∀ U : Family, (∀ i, U i ⊆ Q i) → ∀ Y : Lists, fits Y → ∀ R : ℝ, 0≤R →
    total (weakSide U H V Y R) H ≤ 8*capital D*(R+B) := by
  obtain ⟨B,b,g⟩ := GuardMissInduced.cap K A C Z D
  refine ⟨1+B,by linarith,fun h v a u s y p r l => ?_⟩
  rw [← add_assoc]
  apply le_trans _ (g h v a u s (r+1) (by linarith))
  apply sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub u h v y p r i))) (by positivity)

def base (j : ℕ) := (Q j \ StripLowOdd.bad j) \ StripPostClock.bad j
def pool := StripFanCore.core (base K A C Z)
theorem subset (j : ℕ) : pool K A C Z j ⊆ Q j :=
  (StripFanCore.sub _ _).trans (sdiff_subset.trans sdiff_subset)

theorem survives (v : IslandPortIterLog.Valid A) (p : IslandPortMenuFee.FitsBook C Z)
    (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) : ¬Summable (mass (pool K A C Z)) :=
  StripFanCore.survives _ (ForestRich.remove (ForestRich.remove
    (ForestMenuEnergy.survives K A C Z v p bad) StripLowOdd.paid) StripPostClock.paid)

#print axioms split
#print axioms cap
#print axioms subset
#print axioms survives
end
end StripLowJoint

import ForestCombined
import GuardPeelPack

namespace ForestFork
open GuardMissEnergy GuardMissPeel GuardPeelPack GuardPeelSpread
open ForestMenuResidual StripStopping Finset Classical Filter

def threshold (m W : ℕ) : ℝ := 97*m + (W:ℝ)*(m+1) + 192

def Fork (P : Family) (H : ℕ) (V : Selection) (m W i x : ℕ) : Prop :=
  (∃ T ⊆ StripHarmonic.prior P i x \ V i x, m ≤ T.card ∧ spaced (insert i T)) ∧
  ∃ T ⊆ levels P V i x H, m ≤ T.card ∧ (∀ j∈T, i+W≤j) ∧
    (∀ j∈T, ∀ k∈T, j<k → j+W≤k) ∧
    ∀ j∈T, 2^((j-i)/96) ≤ (states P V i x j).card

theorem ofStage {P : Family} (g : StripHarmonic.large P) (a : clean P)
    {m W H i x : ℕ} {V : Selection} (w : 0<W)
    (p : x∈stage P H (fun _ => V) (fun _ => threshold m W) (0+1) i) :
    Fork P H V m W i x := by
  obtain ⟨T,s,t,b⟩ := parents g p
  obtain ⟨U,u,h,v,q⟩ := children P i x a p w
  have r : 0≤threshold m W := by unfold threshold;positivity
  have z := (le_mul_of_one_le_right r (show 1≤fee i x by unfold fee; simp)).trans_lt q
  unfold threshold at b z
  have lt : (m:ℝ)<T.card := by linarith [show 0≤(W:ℝ)*(m+1) by positivity]
  have lu : (m:ℝ)<U.card := by
    by_contra! l
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) W),Nat.cast_nonneg (α:=ℝ) m]
  exact ⟨⟨T,s,by exact_mod_cast lt.le,t⟩,U,u,by exact_mod_cast lu.le,h,v,
    fun j e => (mem_filter.mp (u e)).2⟩

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : IslandPortMenuFee.FitsBook C Z) (m W j0 : ℕ) (w : 0<W) :
    ∀ᶠ H in atTop, ∀ V : Selection, valid K A C Z H V →
      ∃ i≥j0, i<H ∧ ∃ x∈Q i, Fork Q H V m W i x := by
  filter_upwards [ForestCombined.uniform K A C Z bad a p 0 (fun _ => threshold m W)
    (fun _ _ => by unfold threshold;positivity) j0] with H h
  intro V v
  obtain ⟨i,l,u,x,e⟩ := h (fun _ => V) (fun _ _ => v)
  exact ⟨i,l,u,x,GuardMissPeel.sub Q _ _ _ _ i e,
    ofStage (ForestCombined.large K A C Z) (ForestCombined.clean K A C Z) w e⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFork.ofStage, #[`GuardPeelPack.parents, `GuardPeelSpread.children]),
      (`ForestFork.forced, #[`ForestCombined.uniform, `ForestFork.ofStage, `ForestCombined.clean])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFork

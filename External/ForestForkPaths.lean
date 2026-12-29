import ForestMultiPath
import ForestFork

namespace ForestForkPaths
open ForestFork GuardPeelSpread GuardPeelClock GuardMissEnergy IslandPortRealMenu
open ForestMenuResidual Finset Filter Classical

def Grid (P : Family) (H : ℕ) (V : Selection) (m D r i x : ℕ) :=
  ∃ T ⊆ levels P V i x H, T.card=m ∧ (∀ j∈T, i+2*D≤j) ∧
    (∀ j∈T, ∀ k∈T, j<k → j+2*D≤k) ∧
    ∃ f : ℕ × ℕ → ℕ, (∀ z∈T ×ˢ range m, f z∈states P V i x z.1) ∧
      ∀ z∈T ×ˢ range m, ∀ w∈T ×ˢ range m, z≠w →
        Disjoint (path (M D) r (f z)) (path (M D) r (f w))

theorem grid {P : Family} {H m D r i x : ℕ} {V : Selection}
    (d : 384≤D) (r0 : 0<r) (u : r≤M D) (b : m*m*r≤M D)
    (p : Fork P H V m (2*D) i x) : Grid P H V m D r i x := by
  obtain ⟨_,T,s,h,v,e,g⟩ := p
  obtain ⟨U,l,k⟩ := le_card_iff_exists_subset_card.mp h
  refine ⟨U,l.trans s,k,fun j a => v j (l a),fun j a t c => e j (l a) t (l c),?_⟩
  apply ForestMultiPath.select (F:=fun z => states P V i x z.1) d r0 u
  · rwa [card_product,card_range,k]
  intro z a
  have t := l (mem_product.mp a).1
  have c := v _ t
  apply lt_of_lt_of_le _ (g _ t)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 6<2^3 by decide)
    (by unfold M;positivity : 0<M D^5))
  unfold M
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : IslandPortMenuFee.FitsBook C Z) (m D r j0 : ℕ)
    (d : 384≤D) (r0 : 0<r) (u : r≤M D) (b : m*m*r≤M D) :
    ∀ᶠ H in atTop, ∀ V : Selection, valid K A C Z H V →
      ∃ i≥j0, i<H ∧ ∃ x∈Q i, Fork Q H V m (2*D) i x ∧ Grid Q H V m D r i x := by
  filter_upwards [ForestFork.forced K A C Z bad a p m (2*D) j0 (by omega)] with H h
  intro V v
  obtain ⟨i,j,l,x,e,g⟩ := h V v
  exact ⟨i,j,l,x,e,g,grid d r0 u b g⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestForkPaths.grid, #[`ForestMultiPath.select, `ForestFork.Fork]),
      (`ForestForkPaths.forced, #[`ForestFork.forced, `ForestForkPaths.grid])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestForkPaths

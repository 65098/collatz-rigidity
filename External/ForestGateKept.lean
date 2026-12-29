import ForestGateDiffuse
import ForestGateTrim
import IslandPortDigitGate

namespace ForestGateKept
open StripGateClock GateTest FloorVisits ForestGateTrim IslandPortDigitGate Finset Classical
noncomputable section

def U (Z : ℕ → ℕ → Finset ℕ) (j : ℕ) := pool j \ removed Z j
def P (Z : ℕ → ℕ → Finset ℕ) := ForestGateDiffuse.thick (U Z)

theorem sub (Z : ℕ → ℕ → Finset ℕ) (j : ℕ) : P Z j ⊆ pool j :=
  (ForestGateDiffuse.sub (U Z) j).trans sdiff_subset

theorem avoid {Z : ℕ → ℕ → Finset ℕ} {j y b z t : ℕ} (m : y∈P Z j)
    (l : j/20≤b) (r : b≤j/10) (p : Landing (2^b) y z t) : z∉Z j b := by
  intro h
  obtain ⟨a,e⟩ := mem_sdiff.mp (ForestGateDiffuse.sub (U Z) j m)
  have f : y ∈ slice Z j b := mem_filter.mpr ⟨(mem_sdiff.mp a).1,z,h,t,p⟩
  exact e (mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨l,r⟩,f⟩)

theorem criterion {Z : ℕ → ℕ → Finset ℕ} (s : Small Z) :
    (∀ x, 0<x → Converges x) ↔ Summable (scaled (P Z)) := by
  rw [IslandPortDigitGate.criterion, P, ForestGateDiffuse.iff_sum]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ h
    intro j
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)) (by positivity)
  intro h
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ (h.add (paid s))
  intro j
  have a : pool j ⊆ U Z j ∪ removed Z j := by
    intro x hx
    by_cases r : x ∈ removed Z j
    · exact mem_union_right _ r
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,r⟩)
  simp only [scaled,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card a).trans (card_union_le _ _))) (by positivity)) (by positivity)

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateKept.sub, #[`ForestGateDiffuse.sub]),
      (`ForestGateKept.avoid, #[`ForestGateDiffuse.sub, `ForestGateTrim.slice]),
      (`ForestGateKept.criterion, #[`ForestGateTrim.paid, `IslandPortDigitGate.criterion, `ForestGateDiffuse.iff_sum])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateKept

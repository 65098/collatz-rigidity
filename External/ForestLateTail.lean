import StripTriNetwork
import IslandPortRatioTail

namespace ForestLateTail
open StripTriNetwork GuardDualTable Finset Classical IslandPortAverage IslandPortRatioTail
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

noncomputable def hits (F : Data n) (j : Fin (n+1)) (L U : ℕ → ℕ) (m : ℕ) :=
  ((range (F.h j/2)).filter fun d => start (X F j) (min (L d) (U d)) m).card

def Good (F : Data n) (j : Fin (n+1)) (L U : ℕ → ℕ) :=
  Path (X F j) (F.h j/2) L ∧ Path (X F j+1) (F.h j/2) U ∧
  L (F.h j/2)≤6*F.h j ∧ U (F.h j/2)≤6*F.h j ∧
  ∀ m, 3^m*hits F j L U m≤25*F.h j*2^m

theorem cell (a : 3≤n) (g : live S D) {i} (u : i∈S) (j : Fin (n+1)) :
    ∃ L U, Good (D i) j L U := by
  have b := (g.1.1.1.1.1.1.1 i u).2 j
  have e := Nat.pow_le_pow_left (show 4≤n+1 by omega) 6
  have l := b.1.1
  exact tail (by omega : 2048≤(D i).h j) b.2.1

/-- Each row, column and depth contributes separately, even if clocks or sources coincide. -/
theorem total (a : 3≤n) (g : live S D) :
    ∃ L U : ℕ → Fin (n+1) → ℕ → ℕ,
      (∀ i∈S, ∀ j, Good (D i) j (L i j) (U i j)) ∧
      ∀ m : ℕ, 3^m*(∑ i∈S, ∑ j, hits (D i) j (L i j) (U i j) m)
        ≤ S.card*((n+1)*(25*(n+2)^6*2^m)) := by
  choose! L U b using fun i u j => cell a g (i:=i) u j
  refine ⟨L,U,b,fun m => ?_⟩
  rw [mul_sum,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro i u
  rw [mul_sum]
  conv_rhs => rw [← Fintype.card_fin (n+1),← card_univ,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  apply ((b i u j).2.2.2.2 m).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((g.1.1.1.1.1.1.1 i u).2 j).1.2)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateTail.cell, #[`StripTriNetwork.live, `IslandPortRatioTail.tail]),
      (`ForestLateTail.total, #[`ForestLateTail.cell, `Finset.sum_le_card_nsmul])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateTail

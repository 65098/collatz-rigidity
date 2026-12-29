import ForestSharpGraphRoom

namespace ForestSharpEdge
open ForestGateFamily Clock24 CrossScale Finset Classical

abbrev Coord (n : ℕ) := Fin (n+1) × Bool

def Edge {n : ℕ} (Z : ℕ → Coord n → ℕ) (i j : ℕ) :=
  ∃ c d,∃ t≤height n,run (Z i c) t=Z j d

theorem few {n : ℕ} (Z : ℕ → Coord n → ℕ) (V : Finset ℕ)
    (h : ∀ i∈V,∀ j∈V,i≠j → ∀ c d,Z i c≠Z j d) (i : ℕ) :
    (V.filter (Edge Z i)).card≤ForestSharpGraphRoom.cost n := by
  let B := fun p : Coord n × Fin (height n+1) =>
    V.filter fun j => ∃ d,run (Z i p.1) p.2.val=Z j d
  have small (p) : (B p).card≤1 := by
    apply card_le_one.mpr
    intro j J k K
    obtain ⟨u,d,e⟩ := mem_filter.mp J
    obtain ⟨v,c,f⟩ := mem_filter.mp K
    by_contra ne
    exact h j u k v ne d c (e.symm.trans f)
  have sub : V.filter (Edge Z i) ⊆ univ.biUnion B := by
    intro j J
    obtain ⟨u,c,d,t,l,e⟩ := mem_filter.mp J
    exact mem_biUnion.mpr ⟨(c,⟨t,Nat.lt_succ_of_le l⟩),mem_univ _,mem_filter.mpr ⟨u,d,e⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ p, (B p).card := card_biUnion_le
    _ ≤ ∑ _p : Coord n × Fin (height n+1), 1 := sum_le_sum fun p _ => small p
    _ = _ := by simp [ForestSharpGraphRoom.cost,Coord]

open Lean in
run_cmd do
  let n := `ForestSharpEdge.few
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_biUnion_le,`Finset.card_le_card] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestSharpEdge

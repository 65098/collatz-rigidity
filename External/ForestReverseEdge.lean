import ForestReverseBound
import ForestReverseRoom
namespace ForestReverseEdge
open ForestGateFamily ForestSharpEdge Clock24 CrossScale Finset Classical
variable {n : ℕ}

def Link (Z : ℕ → Coord n → ℕ) (r i j : ℕ) :=
  ∃ c d,∃ t≤height n+2*r,run (run (Z i c) (2*r)) t=run (Z j d) (2*r)

theorem few (Z : ℕ → Coord n → ℕ) (V : Finset ℕ) (r : ℕ)
    (h : ∀ i∈V,∀ j∈V,i≠j → ∀ c d,Z i c≠Z j d) (i : ℕ) :
    (V.filter (Link Z r i)).card≤ForestReverseRoom.cost n r := by
  let A := fun y => V.filter fun j => ∃ d,Z j d=y
  have one (y) : (A y).card≤1 := by
    apply card_le_one.mpr
    intro j J k K
    obtain ⟨u,d,e⟩ := mem_filter.mp J
    obtain ⟨v,c,f⟩ := mem_filter.mp K
    by_contra ne
    exact h j u k v ne d c (e.trans f.symm)
  let P := Coord n × Fin (height n+2*r+1)
  let T := fun p : P => ForestReverseTree.tree (run (run (Z i p.1) (2*r)) p.2.val) (2*r)
  let B := fun p => (T p).biUnion A
  have small (p) : (B p).card≤417*2^r := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ (fun y _ => one y)).trans
    simpa using ForestReverseBound.bound (run (run (Z i p.1) (2*r)) p.2.val) r
  have sub : V.filter (Link Z r i) ⊆ univ.biUnion B := by
    intro j J
    obtain ⟨u,c,d,t,l,e⟩ := mem_filter.mp J
    exact mem_biUnion.mpr ⟨(c,⟨t,Nat.lt_succ_of_le l⟩),mem_univ _,
      mem_biUnion.mpr ⟨Z j d,ForestReverseTree.cover e.symm,mem_filter.mpr ⟨u,d,rfl⟩⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun p _ => small p)).trans
  simp [ForestReverseRoom.cost,P]

open Lean in
run_cmd do
  let n := `ForestReverseEdge.few
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestReverseBound.bound,`ForestReverseTree.cover,`Finset.card_biUnion_le,`Finset.card_le_card] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReverseEdge

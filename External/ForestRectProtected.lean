import ForestRectLeft
import GuardLinkRect
import StripLooseAll

namespace ForestRectProtected
open GuardDualTable ForestGateFamily StripRectThrough StripTriGraph GuardLinkRect
open Finset Classical GateTest Filter
noncomputable section

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n) (W : Finset ℕ) (j r k : Fin (n+1)) (L R : ℕ → Finset ℕ),
      ready S D ∧ W⊆S ∧ S.card≤2*W.card ∧
      (∀ i∈W, StripLooseAll.Universal (StripLooseKey.amount n+1) (D i)) ∧ Set.PairwiseDisjoint (S:Set ℕ) L ∧ Set.PairwiseDisjoint (S:Set ℕ) R ∧
      2^(97*height n/100)*n.sqrt ≤ (S.biUnion L).card ∧
      ∀ i∈S, Box (D i) j r k (L i) (R i) ∧ (L i).card=n.sqrt ∧ 2^(n/4)≤(R i).card ∧
        ∀ z∈L i, ∀ v∈R i, Protected n z v := by
  apply ((allRows bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,j,r,k,L,R,g,p⟩,a⟩
  have h : 5000≤n := by omega
  have l : Set.PairwiseDisjoint (S:Set ℕ) L := by
    intro i u b t ne
    exact ForestRectLeft.disjoint h g u t ne (p i u).2.1 (p i u).2.2.2.2 (p b t).2.2.2.2
  have sub (i) (u : i∈S) : R i ⊆ (StripTriNetwork.slice (D i) j r k).image Prod.snd := by
    intro y m
    have w := (p i u).2.2.2.2
    exact mem_image.mpr ⟨((D i).z j,y),StripRectThrough.subset _ _ _ _
      (w.2.2.2.2 (mem_product.mpr ⟨w.1,m⟩)),rfl⟩
  obtain ⟨W,e,t,b⟩ := StripLooseAll.half a g.1
  refine ⟨S,D,W,j,r,k,L,R,g,e,t,b,l,?_,?_,?_⟩
  · intro i u b t ne
    exact (ForestTriRight.disjoint h g.1 u t ne (p i u).1 (p i u).2.1).mono (sub i u) (sub b t)
  · rw [card_biUnion l]
    apply (Nat.mul_le_mul_right n.sqrt g.1.1.2.2).trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => (p i u).2.2.2.2.2.2.1.ge
  intro i u
  obtain ⟨_,_,b,c,w⟩ := p i u
  refine ⟨w,w.2.2.1,(Nat.pow_le_pow_right (by decide : 0<2) (by omega :
    n/4≤(D i).h r-(D i).h k-n/4)).trans w.2.2.2.1,?_⟩
  intro z x v y
  exact (allCells a (ok (ForestLateTable.source g.1.1.1 u)) w (by omega) (by omega) x y).1
end

open Lean in
run_cmd do
  let n := `ForestRectProtected.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripRectThrough.allRows, `ForestRectLeft.disjoint, `ForestTriRight.disjoint,
      `StripRectThrough.subset, `Finset.card_biUnion, `GuardLinkRect.allCells,
      `StripLooseAll.half, `StripRectThrough.Box] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRectProtected

import ForestFuzzyBucket
import ForestFuzzyMix
import ForestTriGrowth

namespace ForestFuzzyProduct
open GuardDualTable ForestGateFamily StripLooseProduct StripFuzzyClosed StripFuzzyExtra
open Finset Classical Filter GateTest GuardLinkRect
noncomputable section

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ L R : Finset ℕ,
      2^(46*height n/100-2)*(2^(n/4)+1) ≤ L.card ∧
      2^(46*height n/100-2)*(2^(n/4)+1) ≤ R.card ∧
      ∀ z∈L, ∀ v∈R, Protected n z v := by
  apply ((StripFuzzyRect.allRows bad).and_eventually
    (ForestTriGrowth.lower.and (eventually_ge_atTop (2^128)))).mono
  rintro n ⟨⟨S,D,j,r,k,_,_,g,p⟩,b,a⟩
  obtain ⟨W,s,t,h⟩ := ForestFuzzyBucket.cluster a g r
  have f : StripTriNetwork.live S D := g.1.1.1.1.1
  let L := fun i => left (D i) j r k
  let R := fun i => right (D i) j r k
  have ge : 5000≤n := by omega
  have dl : Set.PairwiseDisjoint (W:Set ℕ) L := fun i u o v ne =>
    StripLooseProduct.disjoint ge f (s u) (s v) ne (p i (s u)).2.1
  have dr : Set.PairwiseDisjoint (W:Set ℕ) R := fun i u o v ne =>
    ForestTriRight.disjoint ge f (s u) (s v) ne (p i (s u)).1 (p i (s u)).2.1
  have e (i) (u : i∈W) : 2^(n/4)+1≤(L i).card ∧ 2^(n/4)+1≤(R i).card := by
    obtain ⟨x,y,m,o,_⟩ := p i (s u)
    obtain ⟨l,q⟩ := sizes ge f (s u) x y
    have c := ((data g (s u)).2 j).1
    exact ⟨(b _ c _ m).trans_lt l,(b _ c _ o).trans_lt q⟩
  refine ⟨W.biUnion L,W.biUnion R,?_,?_,?_⟩
  · rw [card_biUnion dl]
    apply (Nat.mul_le_mul_right _ t).trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => (e i u).1
  · rw [card_biUnion dr]
    apply (Nat.mul_le_mul_right _ t).trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => (e i u).2
  intro z x v y
  obtain ⟨i,u,l⟩ := mem_biUnion.mp x
  obtain ⟨o,w,q⟩ := mem_biUnion.mp y
  have eq := f.1.1.1.1.1.1.2.1 i (s u) o (s w)
  have c := (eq k).1
  obtain ⟨_,_,m,d,_⟩ := p i (s u)
  exact ForestFuzzyMix.mix a (data g (s u)) (data g (s w)) (g.1.2 i (s u))
    (eq r).1 (by omega) (h i u o w) l q
end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFuzzyProduct.forced, #[`StripFuzzyRect.allRows,`ForestTriGrowth.lower,
        `ForestFuzzyBucket.cluster,`StripLooseProduct.disjoint,`ForestTriRight.disjoint,
        `StripLooseProduct.sizes,`Finset.card_biUnion,`ForestFuzzyMix.mix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestFuzzyProduct

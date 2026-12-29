import StripRichJoint
import ForestFuzzyBucket
import ForestFuzzyMix
import ForestTriGrowth

namespace ForestRichPairs
open GuardDualTable ForestGateFamily StripLooseProduct StripFuzzyClosed StripFuzzyExtra
open StripRichJoint StripFuzzyRows Finset Classical Filter GateTest GuardLinkRect
noncomputable section

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ E : Finset (ℕ × ℕ),
      2^(97*height n/100) * ((2^(n/4)+1) * (mass n * (2^(n/4)+1))) ≤ E.card ∧
      ∀ e∈E, Protected n e.1 e.2 := by
  apply ((StripRichRect.allRows bad).and_eventually
    (ForestTriGrowth.lower.and (eventually_ge_atTop (2^128)))).mono
  rintro n ⟨⟨S,D,j,r,k,_,_,G,p⟩,b,a⟩
  have g := G.1.1
  have f : StripTriNetwork.live S D := g.1.1.1.1.1
  let L := fun i => left (D i) j r k
  let R := fun i => right (D i) j r k
  have ge : 5000≤n := by omega
  have dl : Set.PairwiseDisjoint (S:Set ℕ) L := fun i u o v ne =>
    StripLooseProduct.disjoint ge f u v ne (p i u).2.1
  have dr : Set.PairwiseDisjoint (S:Set ℕ) R := fun i u o v ne =>
    ForestTriRight.disjoint ge f u v ne (p i u).1 (p i u).2.1
  have e (i) (u : i∈S) : 2^(n/4)+1≤(L i).card ∧ 2^(n/4)+1≤(R i).card := by
    obtain ⟨x,y,m,o,_⟩ := p i u
    obtain ⟨l,q⟩ := sizes ge f u x y
    have c := ((data g u).2 j).1
    exact ⟨(b _ c _ m).trans_lt l,(b _ c _ o).trans_lt q⟩
  let M := fun i => mates S D i r false
  let B := fun i => (M i).biUnion R
  let A := fun i => L i ×ˢ B i
  have dis : Set.PairwiseDisjoint (S:Set ℕ) A := by
    intro i u o v ne
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (dl u v ne)
      (mem_product.mp x).1 (mem_product.mp y).1
  refine ⟨S.biUnion A,?_,?_⟩
  · rw [card_biUnion dis]
    apply (Nat.mul_le_mul_right _ f.1.2.2).trans
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i u
    unfold A B
    rw [card_product]
    apply Nat.mul_le_mul (e i u).1
    have sub : M i ⊆ S := fun _ v => (locate v).2.1
    have dm : Set.PairwiseDisjoint (M i : Set ℕ) R := fun _ a _ b ne => dr (sub a) (sub b) ne
    rw [card_biUnion dm]
    apply (Nat.mul_le_mul_right _ (many G u r false)).trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun o v => (e o (sub v)).2
  intro z t
  obtain ⟨i,u,x⟩ := mem_biUnion.mp t
  obtain ⟨v,y⟩ := mem_product.mp x
  obtain ⟨o,w,q⟩ := mem_biUnion.mp y
  obtain ⟨_,oS,eq⟩ := locate w
  have hs := f.1.1.1.1.1.1.2.1 i u o oS
  have c := (hs k).1
  obtain ⟨_,_,m,d,_⟩ := p i u
  exact ForestFuzzyMix.mix a (data g u) (data g oS) (g.1.2 i u)
    (hs r).1 (by omega) (around eq.symm) v q
end
#print axioms forced
open Lean in
run_cmd do
  let n := `ForestRichPairs.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripRichRect.allRows, `ForestTriGrowth.lower, `ForestFuzzyMix.mix, `StripLooseProduct.disjoint, `ForestTriRight.disjoint, `StripRichJoint.many, `StripRichJoint.around, `StripLooseProduct.sizes] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRichPairs

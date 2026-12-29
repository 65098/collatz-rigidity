import ForestWordMass
import ForestWordOverlap
import IslandPortRatioPoolSplit
namespace ForestWordPair
open ForestGateFamily ForestPoolPairs GuardLinkFan GuardDualTable
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical Filter GateTest
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioPoolMatch IslandPortRatioPoolWord
open IslandPortRatioPoolSplit
noncomputable section

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ P Q : Pair n, real P ∧ real Q ∧ key P=key Q ∧
      ¬Around P.v Q.v (tol n) ∧
      2^(93*height n/100)<(words P∩words Q).card ∧
      (∀ e∈words P∩words Q, ∃ x∈rows P, ∃ y∈rows Q,
        word (atRow P x)=e ∧ word (atRow Q y)=e ∧
        ∀ j,(atRow P x).z j=(atRow Q y).z j ∧ (atRow P x).v j=(atRow Q y).v j) ∧
      ∀ j b, (2:ℤ)^keep n < |(atCol P j b:ℤ)-atCol Q j b| := by
  apply ((IslandPortRatioPoolMatch.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨f,V,h,p,t⟩,a⟩
  obtain ⟨i,u,j,v,d,c⟩ := ForestWordOverlap.overlap V (fun i => words (f i))
    (range (2^bits n)) (N n-1) (2^(93*height n/100))
    (fun i r => supply a (p i r)) (by rw [card_range]; exact ForestWordMass.budget a h)
  obtain ⟨k,l,_⟩ := t i u j v d
  refine ⟨f i,f j,p i u,p j v,k,l,c,?_⟩
  have g : ∀ e∈words (f i)∩words (f j), ∃ x∈rows (f i), ∃ y∈rows (f j),
      word (atRow (f i) x)=e ∧ word (atRow (f j) y)=e ∧
      ∀ r,(atRow (f i) x).z r=(atRow (f j) y).z r ∧ (atRow (f i) x).v r=(atRow (f j) y).v r := by
    intro e he
    obtain ⟨s,r⟩ := mem_inter.mp he
    obtain ⟨x,b,hx⟩ := mem_image.mp s
    obtain ⟨y,w,hy⟩ := mem_image.mp r
    exact ⟨x,b,y,w,hx,hy,same a (p i u) (p j v) k b w (hx.trans hy.symm)⟩
  obtain ⟨e,r⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) c)
  obtain ⟨x,b,y,w,_,_,q⟩ := g e r
  exact ⟨g,separate a (p i u) (p j v) k l b w q⟩
end
open Lean in
run_cmd do
  let n := `ForestWordPair.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestWordMass.budget, `ForestWordOverlap.overlap, `IslandPortRatioPoolMatch.forced,
      `IslandPortRatioPoolWord.supply, `IslandPortRatioPoolWord.same, `IslandPortRatioPoolSplit.separate] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWordPair

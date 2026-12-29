-- Adapted from IslandPortRatioFineResult to preserve the seeded upper endpoint exclusion.
import ForestSeedWindow
import IslandPortRatioFineResult
namespace ForestSeedJoint
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix ForestHiddenBlock ForestJointSafe
open StripPoolSample StripPoolPolicy StripPoolBlind IslandPortRatioHiddenList
open IslandPortRatioPoolWord StripPoolAfter StripNearTest IslandPortRatioPalette IslandPortRatioOrdered
open IslandPortRatioFinePack StripPoolOnline StripPoolFrequent IslandPortRatioFineJoint
open IslandPortRatioFineWindow Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ}
def Result (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose r f (count n) ∧ (∀ i<count n,∀ z∈lot (f i),z+(StripPreSpan.tol n-1)<2^height n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,
    ∀ m≤32,∃ E⊆V,E.card=m+1 ∧ i∈E ∧ ∃ Y : Finset ℕ, 2^large n m<Y.card ∧
    (∀ y∈Y,(∀ j∈E,y∈bank f V j) ∧ ∃ L⊆V,E⊆L ∧ later n≤L.card ∧ Hidden f y L) ∧
    ∀ Z : Finset ℕ,Z.card≤2^budget n m →
    ∃ W⊆Y,W.card=2^budget n m ∧ (∀ y∈W, Safe f E Z y) ∧
    ∀ k d R : ℕ,k≤height n → d+1≤cut n → (d+2)*E.card+R+k<budget n m →
      ∃ T⊆W,2^R<T.card ∧ Joint f E Z T d ∧ Complex f E T k

theorem build (a : 2^128≤n) {r : Rule n} (p : ForestSeedWindow.Output r) : Result r := by
  obtain ⟨f,V,o,u,away,s,b,c,i,v,g⟩ := p
  refine ⟨f,V,o,u,away,s,b,c,i,v,?_⟩
  intro m l
  obtain ⟨E,t,e,q,Y,h,d⟩ := g m l
  refine ⟨E,t,e,q,Y,h,d,?_⟩
  have w (y) (j : y∈Y) : Hidden f y E := by
    obtain ⟨L,_,j0,_,p0⟩ := (d y j).2
    exact restrictHidden p0 j0
  exact fun _ z => finish a l
    (fun _ j => peerReal (o.1 _ (mem_range.mp (s (t j)))).1.1)
    (fun _ j _ j' => c _ (t j) _ (t j')) o (t.trans s) ⟨i,q⟩ w h z


end

open Lean in
run_cmd do
  let n := `ForestSeedJoint.build
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestHiddenBlock.restrictHidden,`IslandPortRatioFineJoint.finish] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSeedJoint

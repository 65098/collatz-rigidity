-- Lean 4.30.0-rc2. One online history, one anchor for all 1..33 groups.
import IslandPortRatioFineJoint
namespace IslandPortRatioFineResult
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix ForestHiddenBlock ForestJointSafe
open StripPoolSample StripPoolPolicy StripPoolBlind IslandPortRatioHiddenList
open IslandPortRatioPoolWord StripPoolAfter StripNearTest IslandPortRatioPalette IslandPortRatioOrdered
open IslandPortRatioFinePack StripPoolOnline StripPoolFrequent IslandPortRatioFineJoint
open IslandPortRatioFineWindow Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ}
def Result (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose r f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,
    ∀ m≤32,∃ E⊆V,E.card=m+1 ∧ i∈E ∧ ∃ Y : Finset ℕ, 2^large n m<Y.card ∧
    (∀ y∈Y,(∀ j∈E,y∈bank f V j) ∧ ∃ L⊆V,E⊆L ∧ later n≤L.card ∧ Hidden f y L) ∧
    ∀ Z : Finset ℕ,Z.card≤2^budget n m →
    ∃ W⊆Y,W.card=2^budget n m ∧ (∀ y∈W, Safe f E Z y) ∧
    ∀ k d R : ℕ,k≤height n → d+1≤cut n → (d+2)*E.card+R+k<budget n m →
      ∃ T⊆W,2^R<T.card ∧ Joint f E Z T d ∧ Complex f E T k

theorem build (a : 2^128≤n) {r : Rule n} (p : Output r) : Result r := by
  obtain ⟨f,V,o,u,s,b,c,i,v,g⟩ := p
  refine ⟨f,V,o,u,s,b,c,i,v,?_⟩
  intro m l
  obtain ⟨E,t,e,q,Y,h,d⟩ := g m l
  refine ⟨E,t,e,q,Y,h,d,?_⟩
  have w (y) (j : y∈Y) : Hidden f y E := by
    obtain ⟨L,_,j0,_,p0⟩ := (d y j).2
    exact restrictHidden p0 j0
  exact fun _ z => finish a l
    (fun _ j => peerReal (o.1 _ (mem_range.mp (s (t j)))).1.1)
    (fun _ j _ j' => c _ (t j) _ (t j')) o (t.trans s) ⟨i,q⟩ w h z

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ r : Rule n,allowed r → Result r := by
  apply (IslandPortRatioFineWindow.forced bad).mono
  rintro n ⟨a,h⟩
  exact ⟨a,fun r p => build a (h r p)⟩

theorem concrete (a : 2^128≤n) (m : ℕ) (b : m≤32) :
    let t := height n/20000
    3*height n/1000≤budget n m ∧ t+1≤cut n ∧ (t+2)*(m+1)+t+t<budget n m := by
  intro t
  have l : 9*height n/1000≤large n m := IslandPortRatioFine.last a b
  have H := (IslandPortRatioFine.room a).1
  have q := Nat.mul_le_mul_left (t+2) (show m+1≤33 by omega)
  unfold IslandPortRatioFinePack.budget
  have d : t+1≤cut n := by unfold t cut height;unfold height at H;omega
  unfold t at *
  omega
#print axioms forced
#print axioms concrete
end
end IslandPortRatioFineResult

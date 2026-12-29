-- Lean 4.30.0-rc2. Adapted from StripPoolWindow using IslandPortRatioFine step.
import IslandPortRatioFine
import IslandPortRatioHiddenNear
namespace IslandPortRatioFineWindow
open StripPoolWindow
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolSample StripPoolAfter StripPoolPolicy StripPoolOnline
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense StripPoolFrequent StripPoolBlind
noncomputable section
variable {n : ℕ}
def Block (f : ℕ → Sample n) (V : Finset ℕ) (i m : ℕ) :=
  ∃ E⊆V,E.card=m+1 ∧ i∈E ∧ ∃ Y : Finset ℕ,IslandPortRatioFine.floor n m<Y.card ∧
    ∀ y∈Y,(∀ j∈E,y∈bank f V j) ∧ ∃ W⊆V,E⊆W ∧ later n≤W.card ∧ Hidden f y W
def Output (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose r f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,∀ m≤32, Block f V i m

theorem result (h : Ready n) {r : Rule n} (p : allowed r) : Output r := by
  obtain ⟨f,o,u,_⟩ := build h p le_rfl
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract h.1 d
  obtain ⟨D,t,l,g,w,q,j⟩ := IslandPortRatioFine.rates h.1 b
  have e (i) (v : i∈V) := supply h.1 (d i (mem_range.mp (s v)))
  obtain ⟨i,v,k⟩ := StripPoolRepeat.block V (range (2^bits n)) (fun i => words (F f i))
    (IslandPortRatioFine.size n) D (later n) t (fun i u => ⟨(e i u).1,l.trans (e i u).2⟩)
    (by rw [card_range];exact g) w ((Nat.two_pow_pos _).trans b)
    (Nat.two_pow_pos _) (by omega)
  refine ⟨f,V,o,u,s,b,c,i,v,?_⟩
  intro m m0
  obtain ⟨E,a,e0,b0,Y,l0,k0⟩ := k m (by omega)
  rw [j] at l0
  exact ⟨E,a,e0,b0,Y,IslandPortRatioFine.gain h.1 m0 l0,
    fun y t => ⟨k0 y t,retain h.1 o s c a ⟨i,b0⟩ (k0 y t)⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ r : Rule n,allowed r → Output r :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨h.1,fun _ p => result h p⟩

theorem legacy {r : Rule n} (p : Output r) : StripPoolWindow.Output r := by
  obtain ⟨f,V,o,u,s,b,c,i,v,k⟩ := p
  refine ⟨f,V,o,u,s,b,c,i,v,?_⟩
  intro m l
  obtain ⟨E,t,g,h,Y,p0,r0⟩ := k m l
  refine ⟨E,t,g,h,Y,lt_of_le_of_lt ?_ p0,r0⟩
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.sub_le_sub_left
  apply Nat.mul_le_mul_left
  unfold IslandPortRatioFine.step StripPoolRates.step;omega
#print axioms forced
#print axioms legacy
end
end IslandPortRatioFineWindow

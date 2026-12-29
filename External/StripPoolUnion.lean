-- Lean 4.30.0-rc2. One hub for all quiet rectangles, arithmetic budgets and mixed orders.
import StripPoolOrdered
namespace StripPoolUnion
open ForestGateFamily (height)
open ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope 
open StripPoolPast StripPoolQuiet StripPoolPeel
open StripPoolPin
open StripPoolWitness
open StripPoolHistory StripPoolMulti StripPoolDegree IslandPortRatioRelay
noncomputable section
variable {n a i j y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
open StripPoolOrdered
def Result (n : ℕ) :=
  ∃ (f : ℕ → Sample n) (D : ℕ → Book) (j : ℕ) (T W : Finset ℕ) (r : ℕ → MapRow) (C : Finset (Col n)),
    Ordered (count n) (fun _ => True) f ∧ Chose (popular n) f (count n) ∧
    (∀ i,ValidBook f i (D i)) ∧ j<count n ∧ T⊆range (count n) ∧ W⊆unionAt D T j ∧
    bulk n<W.card ∧ howMany n<T.card ∧ n/2^100<C.card ∧ Grid (F f j) C ∧
    (∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ good f i ∧ per n<(part r W i).card ∧
      ∀ t∈D i j,Five f i j t) ∧
    (∀ y∈W,DataAt f j T y (r y) ∧ y∈cover (D (r y).batch j)) ∧
    (∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f j (r x) (r y)) ∧
    Budget f j W r ∧ StripPoolBound.Spread f j W r ∧
    StripPoolBound.Cost f j W r ∧ StripPoolAny.Cost f j W r ∧ MixedOrder f j W r
theorem result (a0 : 2^128≤n) (h : Multi n) : Result n := by
  obtain ⟨f,D,j,T,o,c,w,p,s,_,b,m⟩ := h
  obtain ⟨C,u,r0⟩ := StripPoolMixed.uniform a0 (peerReal (o.1 j p).1.1)
  obtain ⟨W,_,q,r,e,d⟩ := StripPoolSelect.selectOn w a0 o p s (fun i v => (m i v).2.1) b
  obtain ⟨H,t,Y,v,y,r1,x,k⟩ := packing o a0 c s q (fun z z0 => (e z z0).1)
  have E (z) (z0 : z∈Y) : DataAt f j H z (r z) := ⟨k z z0,(e z (v z0)).1.2⟩
  have M (z) (z0 : z∈Y) (i) (b : i∈Y) := d z (v z0) i (v b)
  have P := peerReal (o.1 j p).1.1
  refine ⟨f,D,j,H,Y,r,C,o,c,w,p,t.trans s,?_,y,r1,u,r0,?_,
    fun z b => ⟨E z b,(e z (v b)).2⟩,M,degree P E M,StripPoolBound.spread a0 o (t.trans s) E,
    StripPoolBound.cost P E M,StripPoolAny.cost a0 P E M,
    mixedOrder a0 o p (t.trans s) (fun i v0 => (m i (t v0)).2.1) E M⟩
  · intro z z0
    exact mem_biUnion.mpr ⟨_,k z z0,(e z (v z0)).2⟩
  intro i g
  exact ⟨(m i (t g)).1,(m i (t g)).2.1,(m i (t g)).2.2.1,x i g,
    fun l l0 => five a0 o (mem_range.mp (s (t g))) ((w i j).1.1 l l0).1⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ Result n :=
  (StripPoolMulti.forced bad).mono fun _ h => ⟨h.1,result h.1 h.2⟩
#print axioms result
#print axioms forced
end
end StripPoolUnion

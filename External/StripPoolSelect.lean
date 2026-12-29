-- Lean 4.30.0-rc2. Thin the packed sets themselves, retaining the terminal index of each word.
import StripPoolMulti
namespace StripPoolSelect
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
open StripPoolMulti GuardLinkWordBand StripPoolCross
noncomputable section
variable {n a i j y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
theorem selectOn {T : Finset ℕ} {D : ℕ → Book} (w0 : ∀ i,ValidBook f i (D i)) (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (p : j<count n) (s : T⊆range (count n))
    (k : ∀ i∈T,key (F f j)=key (F f i)) (b : total n<(unionAt D T j).card) :
    ∃ W⊆unionAt D T j,2*bulk n<W.card ∧ ∃ r : ℕ → MapRow,
      (∀ y∈W,DataAt f j T y (r y) ∧ y∈cover (D (r y).batch j)) ∧ ∀ x∈W,∀ y∈W, Pairwise f j (r x) (r y) := by
  have pick (y) (u : y∈unionAt D T j) : ∃ r,DataAt f j T y r ∧ y∈cover (D r.batch j) := by
    obtain ⟨i,t,X⟩ := mem_biUnion.mp u
    have g := StripPoolWitnessMass.subset (w0 i) j X
    obtain ⟨x,h⟩ := witness a o (mem_range.mp (s t)) g
    obtain ⟨z,w,e⟩ := mem_image.mp (mem_filter.mp g).1
    exact ⟨⟨i,x,z⟩,⟨t,g,h,w,e⟩,X⟩
  choose! r t tr using pick
  have wordEq (y) (u : y∈unionAt D T j) :
      word (atRow (F f j) (r y).first)=word (atRow (F f (r y).batch) (r y).last) :=
    (t y u).2.2.1.2.1.trans (t y u).2.2.2.2.symm
  obtain ⟨W,g,h,w⟩ := chooseKey a b (fun y => recd (F f (r y).batch)) (fun y => lift f j (r y))
    (fun y u => window (wordEq y u))
  refine ⟨W,g,h,r,fun y u => ⟨t y (g u),tr y (g u)⟩,?_⟩
  intro x u y v
  obtain ⟨e,l⟩ := w x u y v
  obtain ⟨i,_,A,t0,_⟩ := t x (g u)
  obtain ⟨m,_,B,t1,_⟩ := t y (g v)
  have t2 := mem_range.mp (s i)
  have t3 := mem_range.mp (s m)
  have d (i) (q : i<count n) : real (F f i) := peerReal (o.1 _ q).1.1
  exact ⟨e,l,mixed a (d j p) (d _ t2) (d _ t3) (k _ i) (k _ m) e A.1 B.1
    (mem_filter.mp t0).1 (mem_filter.mp t1).1 (wordEq x (g u)) (wordEq y (g v)) l,
    fun ne j b k c => IslandPortRatioOrdered.rich o _ t2 _ t3 ne _
      (A.2.2.2 j b) _ (B.2.2.2 k c)⟩


#print axioms selectOn
end
end StripPoolSelect

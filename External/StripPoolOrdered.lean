-- Lean 4.30.0-rc2. Lexicographic order on all four past occurrences plus the actual terminal.
import StripPoolAny
namespace StripPoolOrdered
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
def Five (f : ℕ → Sample n) (i j : ℕ) (t : Tile) :=
  ∃ (E : Finset ℕ) (h : ℕ → ℕ → ℕ) (C : Finset (Col n)),
    E.card=4 ∧ j∈E ∧ (∀ m∈E,m < i) ∧ n/2^100<C.card ∧
    (∀ x∈span t,h x i∈stops f i ∧ word (atRow (F f i) (h x i))=x ∧
      (∀ m∈E,mark f m i x (h x m)) ∧
      ∀ k∈insert i E,Copy (F f j) (h x j) (F f k) (h x k)) ∧
    (∃ k∈E,j≠k ∧ ∀ x∈t.1,∀ y∈t.2,∀ l∈C,∀ b,
      ¬jumps f h x y j k l b ∧ ¬jumps f h y x j k l b) ∧
    ∀ x∈span t,∀ y∈span t,∀ s : Arm n,∀ k∈insert i E,
      jumps f h x y j k s.1 s.2 → Law (F f j) (h x j) (h y j) s

theorem five (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) {t : Tile} (p : Pinned f i j t) : Five f i j t := by
  obtain ⟨_,_,_,a,E,b,J,r,H,C,m,v,k,K,ne,l⟩ := p
  let h := fun x z => if z=i then (r x).last else H x z
  have hi (x) : h x i=(r x).last := if_pos rfl
  have eq (x) (z) (Z : z∈E) : h x z=H x z := if_neg (b.2.2 z Z).1.ne
  have pr (z) (Z : z∈E) := peerReal (o.1 z ((b.2.2 z Z).1.trans q)).1.1
  have mk (x) (X : x∈span t) (z) (Z : z∈E) : mark f z i x (h x z) := by
    rw [eq x z Z];exact ((m x X).2.2.2.2.2 z Z).1
  have cp (x) (X : x∈span t) (u) (U : u∈insert i E) : Copy (F f j) (h x j) (F f u) (h x u) := by
    have h0 := mk x X j J
    rcases mem_insert.mp U with rfl|e
    · rw [hi]
      exact ⟨peerReal (o.1 _ q).1.1,(b.2.2 j J).2,(mem_filter.mp (m x X).2.2.1).1,
        h0.2.1.trans (m x X).2.2.2.1.symm⟩
    exact ⟨pr _ e,(b.2.2 j J).2.trans (b.2.2 u e).2.symm,(mk x X u e).1,
      h0.2.1.trans (mk x X u e).2.1.symm⟩
  refine ⟨E,h,C,b.2.1,J,fun z u => (b.2.2 z u).1,v,?_,⟨k,K,ne,?_⟩,?_⟩
  · intro x X
    rw [hi]
    exact ⟨(m x X).2.2.1,(m x X).2.2.2.1,mk x X,cp x X⟩
  · intro x X y Y z Z d
    unfold jumps
    rw [eq x j J,eq y j J,eq x k K,eq y k K]
    exact l x X y Y z Z d
  intro x X y Y s z Z G
  have P := pr j J
  have S := (mk x X j J).1
  have T := (mk y Y j J).1
  intro O T1 w u1 h1 h2 b1 b2 Q R X1 Y1 q1 r1 e1
  exact StripPoolHistory.order a0 P S T
    (trigger a0 P S T (cp x X z Z) (cp y Y z Z) rfl G) h1 h2 b1 b2 q1 r1 e1

def MixedOrder (f : ℕ → Sample n) (j : ℕ) (W : Finset ℕ) (r : ℕ → MapRow) :=
  (∀ x∈W,Copy (F f j) (r x).first (F f (r x).batch) (r x).last) ∧
  ∀ x∈W,∀ y∈W,∀ s : Arm n,Changes f j r x y s →
    Law (F f j) (r x).first (r y).first s
theorem mixedOrder (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (j0 : j<count n) (s : U⊆range (count n)) (k : ∀ i∈U,key (F f j)=key (F f i))
    (e : ∀ x∈W,DataAt f j U x (r x)) (d : ∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f j (r x) (r y)) :
    MixedOrder f j W r := by
  have q (x) (X : x∈W) : Copy (F f j) (r x).first (F f (r x).batch) (r x).last := by
    have l := e x X
    exact ⟨peerReal (o.1 _ (mem_range.mp (s l.1))).1.1,k _ l.1,(mem_filter.mp l.2.2.2.1).1,
      l.2.2.1.2.1.trans l.2.2.2.2.symm⟩
  refine ⟨q,?_⟩
  intro x X y Y u h
  have p := peerReal (o.1 j j0).1.1
  have S := (e x X).2.2.1.1
  have T := (e y Y).2.2.1.1
  intro O T1 w u1 h1 h2 b1 b2 Q R X1 Y1 q1 r1 e1
  exact StripPoolHistory.order a0 p S T (trigger a0 p S T (q x X) (q y Y) (d x X y Y).1 h) h1 h2 b1 b2 q1 r1 e1
#print axioms five
#print axioms mixedOrder
end
end StripPoolOrdered

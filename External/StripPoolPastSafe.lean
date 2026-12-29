-- Lean 4.30.0-rc2. All lists except the one that actually selected the word are free.
import StripPoolPast
namespace StripPoolPastSafe
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope StripPoolAfter
noncomputable section
variable {n a i y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
open StripPoolPast
def other (f : ℕ → Sample n) (i : ℕ) := ((range (count n)).erase i).biUnion fun k => lot (f k)
theorem historical (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (b : Before f a i E) (t : ∀ j∈E,y∈debit f i j) :
    IslandPortRatioHiddenList.Safe f E (other f i) y := by
  choose! h m using fun j u => StripPoolReturn.witness a0 o q (t j u)
  have ok (j) (J : j∈E) : real (F f j) := peerReal (o.1 j ((b.2.2 j J).1.trans q)).1.1
  refine ⟨h,⟨fun j J => ⟨(m j J).1,(m j J).2.1,(m j J).2.2.1⟩,?_⟩,?_⟩
  · intro j J k K l c
    have eq := same a0 (ok j J) (ok k K)
      ((b.2.2 j J).2.trans (b.2.2 k K).2.symm) (m j J).1 (m k K).1
      ((m j J).2.1.trans (m k K).2.1.symm) l
    cases c;exact eq.1;exact eq.2
  intro j J l c z G
  have r0 : z∈other f i := by
    rcases G with u|⟨k,v,u⟩
    · exact u.1
    have p := v.trans_lt (b.2.2 j J).1
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨p.ne,mem_range.mpr (p.trans q)⟩,u⟩
  obtain ⟨k,K,U⟩ := mem_biUnion.mp r0
  exact rich o k (mem_range.mp (mem_erase.mp K).2) i q (mem_erase.mp K).1 z U _
    ((m j J).2.2.2 l c)

theorem traceBack (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (b : Before f a i E) (t : ∀ j∈E,y∈debit f i j)
    {h : ℕ → ℕ} (R : RowsAt f y E h) :
    ∃ z∈stops f i,word (atRow (F f i) z)=y ∧ ∀ j∈E,mark f j i y (h j) ∧
      ∀ l c,out (atRow (F f j) (h j)) l c=out (atRow (F f i) z) l c := by
  obtain ⟨z,w,u⟩ := mem_image.mp (mem_filter.mp (t a b.1)).1
  refine ⟨z,w,u,?_⟩
  intro j J
  have Q := (o.1 i q).1
  have M := R.1 j J
  have B := b.2.2 j J
  have eq := same a0 (peerReal (o.1 j (B.1.trans q)).1.1) (peerReal Q.1)
    B.2 M.1 (mem_filter.mp w).1 (M.2.1.trans u.symm)
  have d (l) (c : Bool) : out (atRow (F f j) (h j)) l c=out (atRow (F f i) z) l c := by
    cases c;exact (eq l).1;exact (eq l).2
  exact ⟨⟨M.1,M.2.1,M.2.2,fun l c => by
    rw [d l c]; exact StripPoolReal.endpoint a0 Q (mem_filter.mp w).2 l c⟩,d⟩

theorem uniqueRow (a0 : 2^128≤n) {P : Pair n} (p : real P) {x z : ℕ}
    (s : x∈rows P) (t : z∈rows P) (e : word (atRow P x)=word (atRow P z)) : x=z := by
  have g := p.1.2.2.2.2.2.2.1 _ p.2.2
  exact (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 0 0).2
    (mem_erase.mp s).2 (mem_erase.mp t).2 (same a0 p p rfl s t e 0).2
#print axioms historical
#print axioms traceBack
#print axioms uniqueRow
end
end StripPoolPastSafe

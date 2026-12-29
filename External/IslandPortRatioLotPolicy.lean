-- Lean 4.30.0-rc2. Any feasible selection policy can enforce one-way exclusion of every future occurrence.
import StripPoolPolicy
import IslandPortRatioLotPaid
namespace IslandPortRatioLotPolicy
open IslandPortRatioLot IslandPortRatioOrdered StripPoolPolicy
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolAfter StripPoolBeyond
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs
noncomputable section
variable {n : ℕ}
theorem ordered (h : Ready n) {pol : Policy n} (p : Can pol) : ∃ f, Ordered (StripPoolPolicy.count n) (Done pol) f ∧ ∀ i<StripPoolPolicy.count n,(lot (f i)).card≤(num n+1)*fee n := by
  apply IslandPortRatioOrdered.pack h.1 _ (StripPoolPolicy.prices h.1)
  intro U u
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 U
  let Q : FanData n := ⟨U,F,j,r,k,L,R,z,D⟩
  have b : Good Q := ⟨by change U.card≤room n;omega,g⟩
  obtain ⟨W,t,l,d⟩ := p Q b
  refine ⟨sample Q W,⟨b,?_⟩,⟨W,t,l,d,rfl⟩,?_,Subset.rfl⟩
  · intro e v
    obtain ⟨i,m,rfl⟩ := mem_image.mp v
    have s := peerReal b
    refine ⟨s.2.2,?_⟩
    rcases mem_insert.mp m with rfl|c
    · exact (g.2.2.2.2.2.2.1 _ s.2.2).2.1
    exact (mem_erase.mp (t c)).2
  apply card_image_le.trans
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right l.le _

open GuardDualSlope
theorem noRepeat {m : ℕ} {kind : Sample n → Prop} {f : ℕ → Sample n}
    (a : 2^128≤n) (h : Ordered m kind f) {i j : ℕ} (t : j<m) (l : i<j)
    (c : IslandPortRatioPalette.key (peer (f i).1)=IslandPortRatioPalette.key (peer (f j).1))
    {x : ℕ} (u : x∈rows (peer (f i).1))
    (r : word (atRow (peer (f i).1) x)∈words (peer (f j).1)) :
    (pivot (f i).1,x)∉(f i).2 ∧
    ∀ k b,∀ z∈lot (f i), Strong n z (out (atRow (peer (f i).1) x) k b) := by
  obtain ⟨y,w,e⟩ := mem_image.mp r
  have p := (h.1 i (l.trans t)).1
  have q := (h.1 j t).1
  have g := same a (peerReal p.1) (peerReal q.1) c u w e.symm
  have v (k : Fin (n+1)) (b : Bool) :
      out (atRow (peer (f i).1) x) k b∈Universe (f j).1 := by
    have d : out (atRow (peer (f i).1) x) k b=out (atRow (peer (f j).1) y) k b := by
      cases b;exact (g k).1;exact (g k).2
    rw [d]
    exact allRows a q (v:=pivot (f j).1) (x:=y) (peerReal q.1).2.2 (mem_erase.mp w).2 k b
  exact ⟨fun b => excluded h t l (v 0 true) (selected a p b 0 true),
    fun k b z r0 => h.2 j t i l z r0 _ (v k b)⟩
#print axioms ordered
#print axioms noRepeat
end
end IslandPortRatioLotPolicy

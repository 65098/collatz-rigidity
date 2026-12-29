-- Lean 4.30.0-rc2. Even both lots together exclude a negligible number of shared words.
import IslandPortRatioLotOverlap
namespace IslandPortRatioLotReserve
open IslandPortRatioLot IslandPortRatioOrdered IslandPortRatioLotKeys IslandPortRatioLotOverlap
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ}
theorem price (a : 2^128≤n) : costB n*fee n≤2^(height n/1000) := by
  have e := StripPoolPacking.prices a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (989*height n/1000))
  apply e.2.trans
  rw [←pow_add,room]
  have h : 99*height n/100≤989*height n/1000+height n/1000+1 := by omega
  have r := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [pow_succ] at r
  omega

theorem reserve (a : 2^128≤n) {f : ℕ → Sample n} (p : Ordered (countB n) Twin f)
    (cost : ∀ i<countB n,(lot (f i)).card≤costB n*fee n) :
    ∃ i j v w, i<j ∧ j<countB n ∧ Paid (f i) v ∧ Paid (f j) w ∧
      let P := asPair (f i).1 v
      let Q := asPair (f j).1 w
      key P=key Q ∧
      (∀ k b l c,Strong n (out (row P) k b) (out (row Q) l c)) ∧
      ∃ E⊆words P∩words Q,2^(93*height n/100-1)<E.card ∧
      ∀ e∈E,∃ x∈rows P,∃ y∈rows Q,word (atRow P x)=e ∧ word (atRow Q y)=e ∧
        (v,x)∉(f i).2 ∧ (w,y)∉(f j).2 ∧
        ∀ k b,out (atRow P x) k b=out (atRow Q y) k b ∧
          ∀ z∈lot (f i) ∪ lot (f j),Strong n z (out (atRow P x) k b) := by
  obtain ⟨i,j,v,w,t,u,g,h,c,r⟩ := pair a p
  have i0 := t.trans u
  have A := (p.1 i i0).1
  have B := (p.1 j u).1
  have z : (lot (f i) ∪ lot (f j)).card≤2^(92*height n/100) := by
    have e := (StripPreSpan.size a (g.1.1.1.2 0).1).1
    apply (card_union_le ..).trans
    apply (Nat.add_le_add ((cost i i0).trans (price a)) ((cost j u).trans (price a))).trans
    rw [←mul_two,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨E,s,d,o⟩ := many a g.1 h.1 c r _ z
  refine ⟨i,j,v,w,t,u,g,h,c,?_,E,s,d,?_⟩
  · exact fun k b l c0 => IslandPortRatioOrdered.rich p i i0 j u t.ne _ (selected a A g.2 k b)
      _ (selected a B h.2 l c0)
  intro e m
  obtain ⟨x,r1,y,r2,q1,q2,f0⟩ := o e m
  have a0 (k b) (z) (l : z∈lot (f i) ∪ lot (f j)) :
      Strong n z (out (atRow (asPair (f i).1 v) x) k b) := by
    apply (f0 k b).2 z l
    rcases mem_union.mp l with l|l
    · exact inside a A l
    exact inside a B l
  refine ⟨x,r1,y,r2,q1,q2,?_,?_,fun k b => ⟨(f0 k b).1,a0 k b⟩⟩
  · intro a1
    exact IslandPortRatioLotPaid.outside (S:=f i)
      (fun z l => a0 0 true z (mem_union_left _ l)) (selected a A a1 0 true)
  intro a1
  exact IslandPortRatioLotPaid.outside (S:=f j)
    (fun z l => by rw [←(f0 0 true).1];exact a0 0 true z (mem_union_right _ l))
    (show out (atRow (asPair (f j).1 w) y) 0 true∈lot (f j) from selected a B a1 0 true)
#print axioms reserve
end
end IslandPortRatioLotReserve

-- Lean 4.30.0-rc2. What the original Broad/Twin choice guarantees inside lot.
import IslandPortRatioLotHidden
namespace IslandPortRatioLotPaid
open IslandPortRatioLot IslandPortRatioOrdered StripPoolBeyond
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest GuardLinkSuffix GuardLinkCost
noncomputable section
variable {n : ℕ} {S : Sample n}
theorem broad (a : 2^128≤n) (p : Valid S) (b : Broad S) :
    ∃ Y⊆used S.1.R S.1.D,Y.card=costA n ∧ Y⊆lot S := by
  obtain ⟨_,Y,h,g,e⟩ := b
  refine ⟨Y,h,g,?_⟩
  intro y t
  obtain ⟨x,u,_,rfl⟩ := e y t
  exact selected a p u (S.1.D x.1).c true

theorem twin (a : 2^128≤n) (p : Valid S) (b : Twin S) :
    ∃ E⊆used S.1.R S.1.D,E.card=2 ∧ E⊆lot S ∧
      ∃ T⊆S.1.R,T.card=2^(n/16)+1 ∧ T⊆lot S ∧ ∀ v∈T,
        (v,(S.1.D v).i)∈S.2 ∧ ∀ y∈E,∃ i, (v,i)∈S.2 ∧ low (S.1.D v) i=y := by
  obtain ⟨_,E,c,d,V,_,_,_,W,h,_,i,r,T,u,l,f⟩ := b
  have z : T⊆S.1.R := fun v q => (p.2 _ (f v q).1).1
  refine ⟨E,c,d,?_,T,z,l,?_,?_⟩
  · obtain ⟨v,q⟩ := card_pos.mp (show 0<T.card by rw [l];exact Nat.succ_pos _)
    intro y m
    rw [← ((r y m).1 v (h (u q))).2.2]
    exact selected a p ((f v q).2 y m) (S.1.D v).c true
  · intro v q
    have g := p.1.2.2.2.2.2.2.2.1 v (z q)
    have j : low (S.1.D v) (S.1.D v).i∈lot S := selected a p (f v q).1 (S.1.D v).c true
    exact g.2.2.2.2.1 ▸ (show ((S.1.D v).D (S.1.D v).i).v (S.1.D v).c∈lot S from j)
  exact fun v q => ⟨(f v q).1,fun y m => ⟨_,(f v q).2 y m,((r y m).1 v (h (u q))).2.2⟩⟩

theorem outside {x : ℕ} (h : ∀ z∈lot S,Strong n z x) : x∉lot S :=
  fun t => (h x t).1 ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
#print axioms broad
#print axioms twin
end
end IslandPortRatioLotPaid

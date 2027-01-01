import StripRelayResult
namespace RightTogether
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioRelayDrop
open IslandPortRatioGroupTrim IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioRelayMatch IslandPortRatioRelayRead
open GateTest Clock24 CrossScale FloorVisits StripRelayGrid StripNearTest
noncomputable section
variable {n c b t z : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ} {F : ℕ → Key n}

open GuardLinkSharpSelect ForestSharpDelay Filter StripRelayStack
open StripRelayResult GuardClockTail
theorem after (h : Narrow D V F f S) (i) (hi : i∈S) :
    ∃ A⊆S,i∈A ∧ 2^(height n/20000)<A.card ∧ ∀ l d, ∀ m≥2002*height n/1000,
      ∃ z q,∀ j∈A,∀ x∈cell V F (F (f j)),
        run (out (D x) l d) m=z ∧ odds (out (D x) l d) m=q := by
  obtain ⟨A,u,v,w,g⟩ := h i hi
  refine ⟨A,u,v,w,?_⟩
  intro l d m hm
  obtain ⟨t,_,a,z,q,b⟩ := g l d
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show t≤m by omega)
  refine ⟨run z r,q+odds z r,?_⟩
  intro j hj x hx
  obtain ⟨L,e⟩ := b j hj x hx
  rw [shifted,ChargeLanding.splitOdds,L.1,e]
  exact ⟨rfl,rfl⟩
#print axioms after
end
end RightTogether

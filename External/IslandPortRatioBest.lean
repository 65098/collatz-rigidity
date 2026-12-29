-- Lean 4.30.0-rc2. Each group chooses its own column. Original matrix unchanged.
import IslandPortRatioTwin
import StripGateBridge
import GuardDualTable
namespace IslandPortRatioBest
open ForestGateFamily ForestGateUniversal GuardDualTable StripGateBridge StripGateClock
open IslandPortRatioTwin Finset Classical
noncomputable section
variable {n : ℕ}
def pool (n Q : ℕ) := listAt (height n) (StripGateBridge.precision n) Q
def small (D : Data n) (Q : ℕ) := ∃ j, o D j≤p D j+Q ∧ p D j≤o D j+Q
theorem params (a : 5000≤n) :
    7≤StripGateBridge.precision n ∧
    height n=StripGateBridge.precision n+gap ((n+2)^6)+1 := by
  have r : 7+(n+1)^6≤(n+2)^6 := by
    have f := Nat.pow_le_pow_left (show 1≤n by omega) 5
    ring_nf at f ⊢
    omega
  obtain ⟨_,m,t⟩ := tune a (show InBlock ((n+2)^6) n from ⟨by omega,le_rfl⟩)
  exact ⟨by omega,t⟩
theorem choice {D : Data n} {Q} (a : 5000≤n) (d : Ok D) (u : small D Q) :
    ∃ x∈pool n Q, ∃ j, x=D.z j ∨ x=D.v j := by
  obtain ⟨j,l,r⟩ := u
  obtain ⟨b,s,f,g,_⟩ := d.2 j
  rcases realPair (tune a b).1 (params a).1 s f g l r with e|e
  · exact ⟨_,e,j,.inl rfl⟩
  exact ⟨_,e,j,.inr rfl⟩
theorem count {S : Finset ℕ} {D : ℕ → Data n} (Q : ℕ) (a : 5000≤n)
    (d : ∀ i∈S, Ok (D i)) (sep : ∀ i∈S,∀ k∈S,i≠k → apart (D i) (D k)) :
    (S.filter (fun i => small (D i) Q)).card ≤ (pool n Q).card := by
  let F := S.filter (fun i => small (D i) Q)
  have u : ∀ i∈F, ∃ x∈pool n Q, ∃ j, x=(D i).z j ∨ x=(D i).v j :=
    fun i e => choice a (d i (mem_filter.mp e).1) (mem_filter.mp e).2
  choose! f b c using u
  apply card_le_card_of_injOn f b
  intro i l k r e
  by_contra ne
  have L := (mem_filter.mp l).1
  have R := (mem_filter.mp r).1
  obtain ⟨j,h⟩ := c i l
  obtain ⟨m,g⟩ := c k r
  obtain ⟨z,_,v⟩ := sep i L k R ne j m
  obtain ⟨_,_,_,_,_,_,s,t⟩ := (d i L).2 j
  obtain ⟨_,_,_,_,_,_,p,q⟩ := (d k R).2 m
  rcases h with h|h <;> rcases g with g|g <;> rw [h,g] at e
  · exact z (congrArg (IslandPortGateDest.dest n) e)
  · exact q (e ▸ s)
  · exact t (e.symm ▸ p)
  exact v e

theorem rate : ∃ C : ℕ, ∀ n Q : ℕ, 5000≤n →
    (1+(StripGateBridge.precision n-5).sqrt)*(pool n Q).card ≤
      C*(gap ((n+2)^6)+6+Q)*2^(height n-1) := by
  obtain ⟨C,f⟩ := IslandPortRatioTwin.size
  refine ⟨C,fun n Q a => ?_⟩
  obtain ⟨r,e⟩ := params a
  have := f (height n) (StripGateBridge.precision n) Q r (by omega)
  rwa [show height n+5-StripGateBridge.precision n=gap ((n+2)^6)+6 by omega] at this
#print axioms count
#print axioms rate
end
end IslandPortRatioBest

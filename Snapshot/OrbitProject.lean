-- Lean 4.19 / 4.30-rc2. Dyadic projection, no density hypotheses.
import OrbitTurn
namespace OrbitProject
open OrbitWindows OrbitBoundary GateTest PrimitiveRoots FloorUnion Classical
def Image (t x : Nat) :=
  (4*x≤t ∧ t<4*(x+1)) ∨ (2*x≤t ∧ t<2*(x+1)) ∨ t=x

theorem project (N : Nat) :
    tally (fun x => N≤x ∧ Boundary x) (8*N) ≤
    3*tally (fun t => 4*N≤t ∧ Boundary t) (8*N) := by
  apply sumCover _ _ Image
  · intro x l h
    obtain ⟨b,c,q⟩ := h
    by_cases v : x<2*N
    · have a : Converges (4*x) := (OrbitAnchor.shift x 2).mpr c
      have z : ¬Converges (4*(x+1)) := fun g => q ((OrbitAnchor.shift (x+1) 2).mp g)
      obtain ⟨t,p,r,w⟩ := adjacent (by omega) a z
      exact ⟨t,by omega,⟨by omega,w⟩,.inl ⟨p,r⟩⟩
    by_cases s : x<4*N
    · have a : Converges (2*x) := (OrbitAnchor.shift x 1).mpr c
      have z : ¬Converges (2*(x+1)) := fun g => q ((OrbitAnchor.shift (x+1) 1).mp g)
      obtain ⟨t,p,r,w⟩ := adjacent (by omega) a z
      exact ⟨t,by omega,⟨by omega,w⟩,.inr (.inl ⟨p,r⟩)⟩
    exact ⟨x,l,⟨by omega,c,q⟩,.inr (.inr rfl)⟩
  intro t _ _
  apply cover _ (fun j x => (j=0 ∧ 4*x≤t ∧ t<4*(x+1)) ∨
    (j=1 ∧ 2*x≤t ∧ t<2*(x+1)) ∨ (j=2 ∧ t=x))
  · intro x _ h
    rcases h with h|h|h
    · exact ⟨0,by decide,.inl ⟨rfl,h⟩⟩
    · exact ⟨1,by decide,.inr (.inl ⟨rfl,h⟩)⟩
    exact ⟨2,by decide,.inr (.inr ⟨rfl,h⟩)⟩
  intro j _ i _ k _ a b
  omega

theorem cost (N : Nat) (p : 2≤N) :
    tally (OrbitTurn.Fault N) (2*N) ≤ 18*tally (fun t => 4*N≤t ∧ Boundary t) (8*N)+3 := by
  have := project N
  have := OrbitTurn.cost N p
  omega
#print axioms cost
end OrbitProject

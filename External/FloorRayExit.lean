import EventualFloorFlow
import FloorLadder
import Q1ProtectedGap
import FloorLaw

/-! A nonrepeating ray supplies a unit last exit from every sufficiently
large initial interval, in the same canonical class. -/
namespace FloorRayExit
open CrossScale Clock24 FloorCanonical

theorem last {x N : ℕ} (a : Function.Injective (run x)) (l : 2*x+1<N) :
    ∃ i, EventualFloorFlow.exit N (run x i) ∧ run x i%3 ≠ 0 := by
  obtain ⟨i,u,v⟩ := FloorLadder.last (N:=N-1) a (by omega)
  have t : EventualFloorFlow.exit N (run x i) := by
    refine ⟨by omega,?_⟩
    let j := Classical.choose (TimedMinimum.attain (T (run x i)))
    change N ≤ run (run x (i+1)) j
    rw [←shifted]
    have := v (i+1+j) (by omega)
    omega
  refine ⟨i,t,?_⟩
  intro e
  have := (Q1ProtectedGap.drop3 e).1
  have := (EventualFloorFlow.location t).2.1
  omega

theorem witness {x N : ℕ} (a : Function.Injective (run x)) (l : 2*x+1<N) :
    ∃ b, EventualFloorFlow.exit N b ∧ b%3 ≠ 0 ∧ least b = least x := by
  obtain ⟨i,t,u⟩ := last a l
  refine ⟨_,t,u,?_⟩
  clear t u
  induction i with
  | zero => rfl
  | succ i ih => rw [run,FloorLaw.stable,ih]

#print axioms last
#print axioms witness
end FloorRayExit

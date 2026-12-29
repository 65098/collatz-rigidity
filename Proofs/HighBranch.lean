import HoleThreshold
import Proofs.UnitLift

namespace HighBranch
open Clock24 CrossScale FloorRoot SpineFan

/-- The target can depend on B. Both periodic and nonreturning roots
admit an odd unit target whose entire basin satisfies the high condition. -/
theorem existsTarget {a : Nat} (m : Minimum a) (B : Nat) :
    ∃ b, b%2=1 ∧ b%3≠0 ∧ Hits a b ∧ ∀ x, Hits b x → HighMinimum a B x := by
  by_cases ret : ∃ t, 0<t ∧ run a t=a
  · obtain ⟨t,p,e⟩ := ret
    obtain ⟨b,h,g⟩ := HoleThreshold.highHole m p e B
    exact ⟨b,h.1,h.2.1,h.2.2.1,g⟩
  have f : LastOdd.Free a := fun t l e => ret ⟨t,l,e⟩
  obtain ⟨K,h⟩ := PortMinimum.escapes f (3*B+1)
  obtain ⟨u,n⟩ := PortMinimum.existsMin m.2.1 (K+1)
  have big := h (K+1) (Nat.lt_succ_self K) u n
  obtain ⟨b,o,v,g⟩ := UnitLift.lift _ (PortMinimum.unit m.2.1 (K+1))
  refine ⟨b,o,v,PortCross.forward g ⟨K+1,PrimitiveRoots.halve _ _⟩,?_⟩
  intro x w
  exact ⟨a,K+1,u,⟨0,rfl⟩,n,PortCross.forward w g,.inr (by omega)⟩

end HighBranch

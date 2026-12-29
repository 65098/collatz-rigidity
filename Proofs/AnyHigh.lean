import TwinMinimum
import SpineFan
import Proofs.UnitLift

namespace AnyHigh
open Clock24 CrossScale FloorRoot SpineFan LastOdd TwinMinimum

/-- On a cycle, use the successor of an odd point so the doubled
predecessor is off the cycle. This also works on the orbit of 1. -/
theorem side {a t : Nat} (u : a%3≠0) (p : 0<t) (e : run a t=a) :
    ∃ w, Side a w := by
  obtain ⟨x,⟨i,g⟩,m⟩ := FloorUnion.least (P:=fun x => Hits x a) ⟨a,0,rfl⟩
  have v := GateTest.pos a i (by omega)
  rw [g] at v
  have step : run a (i+1)=T x := by rw [run,g]
  have h := m (T x) ⟨i+1,step⟩
  have o : x%2=1 := by unfold T at h;split at h <;> omega
  have back := CycleArms.reverse p e (i+1)
  rw [step] at back
  exact ⟨T x,⟨i+1,step⟩,back,CycleArms.off o rfl (CycleArms.trans back ⟨i,g⟩)⟩

theorem existsTarget {a : Nat} (u : a%3≠0) (B : Nat) :
    ∃ b, b%2=1 ∧ b%3≠0 ∧ Hits a b ∧ ∀ x, Hits b x → HighMinimum a B x := by
  obtain ⟨w,l,r,s,f⟩ : ∃ w l, Hits w a ∧ Hits a w ∧ Free (2^l*w) := by
    by_cases ret : ∃ t, 0<t ∧ run a t=a
    · obtain ⟨t,p,e⟩ := ret
      obtain ⟨w,h⟩ := side u p e
      exact ⟨w,1,h.1,h.2.1,free h⟩
    · refine ⟨a,0,⟨0,rfl⟩,⟨0,rfl⟩,?_⟩
      simp only [Nat.pow_zero,Nat.one_mul]
      exact fun t l e => ret ⟨t,l,e⟩
  have unit : w%3≠0 := by
    obtain ⟨i,g⟩ := r
    exact g ▸ GateTest.unit a i u
  obtain ⟨K,h⟩ := PortMinimum.escapes f (3*B+1)
  let j := K+1
  obtain ⟨y,n⟩ := PortMinimum.existsMin (PortMinimum.unit unit l) j
  have big := h j (Nat.lt_succ_self K) y n
  have mn : PortMinimum.Min w (j+l) y := by
    unfold PortMinimum.Min
    rw [Nat.pow_add,Nat.mul_assoc]
    exact n
  obtain ⟨b,o,v,g⟩ := UnitLift.lift _ (PortMinimum.unit unit (j+l))
  have back : Hits w b := PortCross.forward g ⟨j+l,PrimitiveRoots.halve _ _⟩
  refine ⟨b,o,v,PortCross.forward back s,?_⟩
  intro x q
  exact ⟨w,j+l,y,r,mn,PortCross.forward q g,.inr (by omega)⟩

end AnyHigh

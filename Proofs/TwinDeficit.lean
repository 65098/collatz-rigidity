import PortGap

namespace TwinDeficit
open CrossScale Clock24 FloorRoot TwinCapacity PrimitiveRoots OddCharge WordCover Classical

noncomputable def used (a L N : Nat) :=
  bill (fun x => tally (fun i => Pool a x ∧ True ∧ Hits x (N+i)) N) L

theorem deficit {a t b : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (h : PortGap.Hole a b) (L N : Nat) :
    used a L N + tally (fun i => Hits b (N+i)) N ≤ tally (fun i => Hits a (N+i)) N := by
  simpa only [used,true_and] using
    PortGap.finiteGap m p e h L N (fun i => N+i) (fun _ => True)

def Covered (a x : Nat) := ∃ y, Pool a y ∧ Hits y x

theorem full {a t b : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (h : PortGap.Hole a b) (N : Nat) :
    tally (fun i => Covered a (N+i)) N + tally (fun i => Hits b (N+i)) N ≤
      tally (fun i => Hits a (N+i)) N := by
  unfold tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  by_cases g : Hits b (N+i)
  · have no : ¬Covered a (N+i) := fun ⟨y,w,q⟩ => h.2.2.2 _ g y w q
    simp [bit,no,g,PortCross.forward g h.2.2.1]
  by_cases u : Covered a (N+i)
  · have r : Hits a (N+i) := by
      obtain ⟨y,w,q⟩ := u
      obtain ⟨s,d⟩ := TwinMinimum.sides m p e
      apply PortCross.forward q
      rcases w with ⟨j,v,_⟩|⟨j,v,_⟩
      · exact (TwinMinimum.atSide m s v).2.1.1
      · exact (TwinMinimum.atSide m d v).2.1.1
    simp [bit,u,g,r]
  · simp [bit,u,g]

end TwinDeficit

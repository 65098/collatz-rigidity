-- Lean 4.19.0. Requires ArmCut and its transitive WindowCatch, CycleArms.
import ArmCut

namespace ArmPort
open CrossScale Clock24 FloorRoot ArmCut CycleArms WindowCatch SharedTrace
-- Strictly before the source's first periodic point, and by a given deadline.
def Strict (x i d m : Nat) (U : Nat → Nat) :=
  ∃ k, k<i ∧ k≤d ∧ Trace m U (run x k)

theorem owner {x i d m : Nat} {U : Nat → Nat} (a : Enter x i)
    (h : Strict x i d m U) : ∃ c<m, Arm (run x i) (U c) := by
  obtain ⟨k,t,_,e⟩ := h
  exact earlyArm a t ((exactTime ..).mpr e)

theorem twoNames {x y i j d e m : Nat} {U : Nat → Nat}
    (a : Enter x i) (b : Enter y j) (f : run x i≠run y j)
    (h : Strict x i d m U) (g : Strict y j e m U) :
    ∃ c<m, ∃ r<m, c≠r ∧ Arm (run x i) (U c) ∧ Arm (run y j) (U r) := by
  obtain ⟨c,l,p⟩ := owner a h
  obtain ⟨r,s,q⟩ := owner b g
  exact ⟨c,l,r,s,by intro u;subst r;exact f (disjoint p q),p,q⟩

-- If the in-cycle predecessor is odd then the off-cycle port is exactly 2*z.
theorem last {x i u z : Nat} (a : Enter x (i+1)) (p : run x (i+1)=z)
    (o : u%2=1) (e : T u=z) (h : Hits u z) : run x i=2*z := by
  have v : Loop u := by
    obtain ⟨k,g⟩ := h
    exact ⟨1+k,by omega,by rw [shifted,show run u 1=z from e,g]⟩
  have n : u≠run x i := fun r => a.2 i (by omega) (r ▸ v)
  rcases ForkCollision.twoArms e (show T (run x i)=z from p) n with b|b
  · exact b.2.2.2
  · have := b.2.1;omega

theorem earlyPort {x i d u z : Nat} (a : Enter x (i+1)) (p : run x (i+1)=z)
    (o : u%2=1) (e : T u=z) (h : Hits u z) :
    Strict x (i+1) d 1 (fun _ => 2*z) ↔ i≤d := by
  have v := last a p o e h
  constructor
  · rintro ⟨k,l,s,_,_,t,g⟩
    cases t with
    | zero =>
      change 2*z=run x k at g
      have y : run x (k+1)=z := by rw [run,← g];simp [T]
      have b := a.1
      rw [p,← y] at b
      exact Nat.le_trans (Nat.le_of_not_gt (fun j => a.2 (k+1) (by omega) b)) s
    | succ t =>
      have b := a.1
      rw [p] at b
      have w := forward b t
      have q : run z t=run x k := by
        change run (2*z) (t+1)=run x k at g
        rw [Nat.add_comm t 1,shifted,show run (2*z) 1=z by simp [run,T]] at g
        exact g
      rw [q] at w
      exact False.elim (a.2 k l w)
  · intro r
    exact ⟨i,by omega,r,0,by decide,0,v.symm⟩

theorem portIff {x i u z : Nat} (o : u%2=1) (e : T u=z) (h : Hits u z) :
    (Enter x (i+1) ∧ run x (i+1)=z) ↔ run x i=2*z := by
  constructor
  · exact fun p => last p.1 p.2 o e h
  intro p
  have f : run x (i+1)=z := by rw [run,p];simp [T]
  have ne := CycleArms.off o e h
  have b : Loop z := by
    obtain ⟨t,g⟩ := h
    exact ⟨t+1,by omega,by rw [run,g,e]⟩
  refine ⟨⟨by rwa [f],?_⟩,f⟩
  intro k s r
  have a := forward r (i-k)
  rw [← shifted,Nat.add_sub_of_le (by omega),p] at a
  obtain ⟨n,l,g⟩ := a
  have y := CycleArms.reverse l g 1
  rw [show run (2*z) 1=z by simp [run,T]] at y
  exact ne y

#print axioms twoNames
#print axioms earlyPort
#print axioms portIff
end ArmPort

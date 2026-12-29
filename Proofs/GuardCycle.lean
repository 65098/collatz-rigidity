import Proofs.GuardRepeat
import Proofs.GuardSparse
import Proofs.NonunitBasin

namespace GuardCycle
open Clock24 CrossScale FloorRoot GuardRepeat GuardSparse GuardSwitch CycleArms

/-- The least unit predecessor of a nontrivial cycle passes checks at every
depth. It may reach the cycle only after a transient segment. -/
theorem root {x t : Nat} (p : 0<x) (l : 0<t) (r : run x t=x)
    (nc : ¬GateTest.Converges x) :
    ∃ a, BasinMin x a ∧ Candidates a ∧ (∀ d, Check a d) ∧
      ∃ i, run a i=x ∧ run a (i+t)=x := by
  have unit : x%3≠0 := by
    intro h
    have eq := NonunitBasin.power h r
    have le : 2*x ≤ 2^t*x := Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t from l))
    omega
  obtain ⟨a,⟨u,h⟩,m⟩ := FloorUnion.least (P:=fun y => y%3≠0 ∧ Hits x y)
    ⟨x,unit,0,rfl⟩
  have b : BasinMin x a := ⟨u,h,fun y v w => m y ⟨v,w⟩⟩
  have c := basinChecks l r b
  obtain ⟨i,s⟩ := h
  have ne : a≠1 := by
    rintro rfl
    have z := CycleArms.reverse (by decide : 0<2) (by decide : run 1 2=1) i
    rw [s] at z
    exact nc z
  exact ⟨a,b,⟨GuardTwo.band (by omega) u (c 2),c _⟩,c,i,s,by rw [shifted,s,r]⟩

theorem equivalence :
    Exotic ↔ ∃ a d i j, Candidates a ∧ Check a d ∧ i<j ∧ j≤d ∧ run a i=run a j := by
  constructor
  · rintro ⟨x,t,p,l,r,nc⟩
    obtain ⟨a,_,h,c,i,q,w⟩ := root p l r nc
    exact ⟨a,i+t,i,i+t,h,c _,by omega,Nat.le_refl _,q.trans w.symm⟩
  · rintro ⟨a,d,i,j,h,c,lt,le,e⟩
    have f := h.1
    unfold GuardTwo.Four at f
    exact GuardRepeat.exotic (by omega) (by omega) c lt le e

theorem noRepeat {a d i j : Nat} (no : ¬Exotic) (h : Candidates a)
    (c : Check a d) (lt : i<j) (le : j≤d) : run a i≠run a j :=
  fun e => no (equivalence.mpr ⟨a,d,i,j,h,c,lt,le,e⟩)

/-- Every window contained in a checked prefix is injective. -/
theorem window {a d s n : Nat} (no : ¬Exotic) (h : Candidates a)
    (c : Check a d) (endLe : s+n≤d) :
    ∀ i≤n, ∀ j≤n, run a (s+i)=run a (s+j) → i=j := by
  intro i hi j hj e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (noRepeat no h c (by omega) (by omega) e)
  · exact l
  · exact False.elim (noRepeat no h c (by omega) (by omega) e.symm)

end GuardCycle

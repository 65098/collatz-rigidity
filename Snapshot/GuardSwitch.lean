-- Lean 4.19 / 4.30.0-rc2. No minimum-counterexample hypothesis.
import GuardFront
import CycleArms
namespace GuardSwitch
open FloorRoot GateTest StableEntry SpineFan PortMinimum LastOdd PrimitiveRoots
open FloorUnion Clock24 CrossScale Classical GuardFront

def Collision (a : Nat) := ∃ y i t, y<a ∧ y%3≠0 ∧ run y i=run a t
def Check (a n : Nat) := ∀ y<a, y%3≠0 → ∀ i≤n, ∀ t≤n, run y i≠run a t

theorem pass {a : Nat} : Guard a a ↔ ∀ n, Check a n := by
  constructor
  · intro g n y l u i _ t _ e
    exact Nat.not_lt_of_ge (g t y i u e) l
  · intro h t y i u e
    exact Nat.le_of_not_gt fun l => h (t+i) y l u i (by omega) t (by omega) e

theorem odd {a : Nat} (u : a%3≠0) (g : Guard a a) : a%2=1 := by
  by_cases e : a%2=0
  · have v := GateTest.unit a 1 u
    have p := g 1 (run a 1) 0 v rfl
    change a ≤ T a at p
    simp [T,e] at p;omega
  · omega

-- Exhibit the branch before checking any late part of the guard.
-- Nonreturning: use the chain at a. Returning: leave the cycle at T a.
theorem line {a : Nat} (u : a%3≠0) (o : a%2=1) :
    ∃ w r, Hits w a ∧ Hits a w ∧ w%3≠0 ∧ Free (2^r*w) ∧ r≤1 := by
  by_cases h : ∃ i, 0<i ∧ run a i=a
  · obtain ⟨i,l,e⟩ := h
    have b : Hits a (T a) := CycleArms.reverse l e 1
    have q := CycleArms.off o rfl b
    refine ⟨T a,1,⟨1,rfl⟩,b,GateTest.unit a 1 u,?_,Nat.le_refl _⟩
    rw [Nat.pow_one]
    rintro (_|k) p v
    · omega
    · exact q ⟨k,by rw [Nat.add_comm,shifted,show run (2*T a) 1=T a by simp [run,T]] at v
                    exact v⟩
  · exact ⟨a,0,⟨0,rfl⟩,⟨0,rfl⟩,u,by
       rw [Nat.pow_zero,Nat.one_mul];exact fun j l e => h ⟨j,l,e⟩,by decide⟩

-- One and the same unit predecessor forces high membership for every source
-- in its basin. This construction does not assume Guard or nonconvergence.
theorem branch {a : Nat} (u : a%3≠0) (o : a%2=1) (B : Nat) :
    ∃ w j b, Hits w a ∧ Hits a w ∧ Min w j b ∧ 3*B+1<2*b ∧
      ∀ x, Hits b x → Hits a x ∧ HighMinimum a B x := by
  obtain ⟨w,r,p,h,v,f,_⟩ := line u o
  obtain ⟨k,b,m,l,_⟩ := freeCut f (PortMinimum.unit v r) (3*B+1)
  have n : Min w (k+r) b := by
    unfold PortMinimum.Min at *
    rwa [Nat.pow_add,Nat.mul_assoc]
  refine ⟨w,k+r,b,p,h,n,l,?_⟩
  intro x y
  have z := PortCross.forward y n.2.1
  exact ⟨PortCross.forward (PortCross.forward z ⟨k+r,PrimitiveRoots.halve _ _⟩) h,
    w,k+r,b,p,n,z,.inr l⟩

-- A fixed B gives exactly a pointwise collision criterion, even at a
-- non-minimal root. An arbitrarily large source is no additional condition.
theorem empty {a B : Nat} (u : a%3≠0) :
    (∀ x, ¬G a B x) ↔ Collision a := by
  constructor
  · intro h
    apply (failure (show Hits a a from ⟨0,rfl⟩)).mp
    intro g
    obtain ⟨_,_,b,_,_,_,_,l⟩ := branch u (odd u g) B
    obtain ⟨q,v⟩ := l b ⟨0,rfl⟩
    exact h b ⟨q,(same q).mpr g,v⟩
  · rintro c x ⟨h,t,_⟩
    exact (failure h).mpr c t

-- On a nonreturning guarded root the first level already works at B=a
-- for unit sources.
theorem first {a : Nat} (u : a%3≠0) (f : Free a) (g : Guard a a) :
    Cross a (2*a) 1 := by
  obtain ⟨v,m⟩ := existsMin u 1
  obtain ⟨t,e⟩ := m.2.1
  have h : run v (t+1)=a := by rw [shifted,e,PrimitiveRoots.halve]
  have l := g 0 v (t+1) m.1 h
  have ne : v≠a := by intro q;subst v;exact f (t+1) (by omega) h
  refine ⟨v,m,by omega,?_⟩
  intro k y n c
  by_cases s : k=0
  · subst k
    have := n.2.2 a u ⟨0,by simp [run]⟩
    omega
  · omega

#print axioms pass
#print axioms branch
#print axioms empty
#print axioms first
end GuardSwitch

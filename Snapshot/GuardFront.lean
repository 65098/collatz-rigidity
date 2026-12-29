-- Lean 4.19 / 4.30.0-rc2. Depends on SpineFan and PortPlateau only.
import SpineFan
import MinLanding
import PortPlateau
namespace GuardFront
open FloorRoot GateTest StableEntry SpineFan PortMinimum LastOdd PrimitiveRoots
open FloorUnion Clock24 CrossScale Classical

def G (a B x : Nat) := Hits a x ∧ Guard a x ∧ HighMinimum a B x
def D (B x : Nat) := if x%3=0 then 3*B+1 else 2*B

theorem same {a x : Nat} (h : Hits a x) : Guard a x ↔ Guard a a := by
  obtain ⟨n,e⟩ := h
  constructor
  · intro g j y i q v
    exact g (n+j) y i q (by rw [shifted,e,v])
  · intro g j y i q v
    by_cases b : n≤j
    · exact g (j-n) y i q (by rw [← e,← shifted,Nat.add_sub_of_le b,v])
    · exact g 0 y (i+(n-j)) q (by rw [shifted,v,← shifted,Nat.add_sub_of_le (by omega),e,run])

theorem failure {a x : Nat} (h : Hits a x) :
    ¬Guard a x ↔ ∃ y i t, y<a ∧ y%3≠0 ∧ run y i=run a t := by
  rw [same h]
  constructor
  · intro n
    apply Classical.byContradiction
    intro f
    exact n (fun t y i q e => Nat.le_of_not_gt fun l => f ⟨y,i,t,l,q,e⟩)
  · rintro ⟨y,i,t,l,q,e⟩ g
    exact Nat.not_lt_of_ge (g _ _ _ q e) l

theorem test {x u B : Nat} :
    ((x%3≠0 ∧ B<u) ∨ 3*B+1<2*u) ↔ D B x<2*u := by
  unfold D;split <;> omega

-- No target satisfying the height requirement can occur after a has been hit.
theorem earlier {a z j u x n r B : Nat} (unitA : a%3≠0) (b : a≤B)
    (m : Min z j u) (c : D B x<2*u) (p : run x n=2^j*z) (h : run x r=a) : n<r := by
  apply Nat.lt_of_not_ge
  intro l
  have f := m.2.2 a unitA ⟨n-r,by rw [← h,← shifted,Nat.add_sub_of_le l,p]⟩
  unfold D at c;split at c <;> omega

-- A high target on the way to a guarded root belongs to a chain based
-- at a itself or at a site on the cycle containing a.
theorem close {a z j : Nat} (g : Guard a a) (unitA : a%3≠0) (s : Hits z a)
    (h : Hits a (2^j*z)) : Hits a z := by
  obtain ⟨t,e⟩ := h
  by_cases q : j≤t
  · exact ⟨t-j,by rw [← PrimitiveRoots.halve j z,← shifted,Nat.add_sub_of_le q,e]⟩
  have r := MinLanding.descend (a:=z) (j:=j) (l:=0) (by
    obtain ⟨i,u⟩ := s
    have p := GateTest.unit a i unitA
    rw [u] at p;omega) (by omega)
  have d := r.2.2 t (by omega)
  rw [e,Nat.pow_zero,Nat.one_mul] at d
  obtain ⟨i,u⟩ := s
  exact False.elim (Nat.not_lt_of_ge (g i z 0 (u ▸ GateTest.unit a i unitA) u.symm) d)

def Cross (z d j : Nat) := ∃ u, Min z j u ∧ d<2*u ∧
    ∀ k v, Min z k v → d<2*v → j≤k

theorem cut {z d : Nat} (e : ∃ j u, Min z j u ∧ d<2*u) : ∃ j, Cross z d j := by
  obtain ⟨j,⟨u,m,t⟩,h⟩ := least e
  exact ⟨j,u,m,t,fun k v n q => h k ⟨v,n,q⟩⟩

theorem front {a x B : Nat} (unitA : a%3≠0) (b : a≤B) :
    G a B x ↔ Guard a a ∧ ∃ z j, Hits z a ∧ Hits a z ∧
      Cross z (D B x) j ∧ Hits (2^j*z) x := by
  constructor
  · rintro ⟨h,g,z,k,u,s,m,⟨n,p⟩,c⟩
    have r := (same h).mp g
    obtain ⟨t,e⟩ := h
    have q := test.mp c
    have le := earlier unitA b m q p e
    have w := close r unitA s (j:=k) ⟨t-n,by rw [← p,← shifted,Nat.add_sub_of_le (by omega),e]⟩
    obtain ⟨j,y,v,f,i⟩ := cut (z:=z) (d:=D B x) ⟨k,u,m,q⟩
    have l := i k u m q
    refine ⟨r,z,j,s,w,⟨y,v,f,i⟩,n+(k-j),?_⟩
    rw [shifted,p,show 2^k*z=2^(k-j)*(2^j*z) by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel l],PrimitiveRoots.halve]
  · rintro ⟨g,z,j,s,w,⟨u,m,q,_⟩,r⟩
    have h := PortCross.forward (PortCross.forward r
      (show Hits z (2^j*z) from ⟨_,PrimitiveRoots.halve j z⟩)) w
    exact ⟨h,(same h).mpr g,z,j,u,s,m,r,test.mpr q⟩

theorem unique {z d j k : Nat} (p : Cross z d j) (q : Cross z d k) : j=k := by
  obtain ⟨u,m,h,l⟩ := p
  obtain ⟨v,n,g,r⟩ := q
  exact Nat.le_antisymm (l k v n g) (r j u m h)

theorem freeCut {a : Nat} (f : Free a) (unitA : a%3≠0) (d : Nat) :
    ∃ j, Cross a d j := by
  obtain ⟨k,r⟩ := escapes f d
  obtain ⟨y,h⟩ := existsMin unitA (k+1)
  have := r (k+1) (by omega) y h
  exact cut ⟨k+1,y,h,by omega⟩

theorem single {a B j x : Nat} (f : Free a) (unitA : a%3≠0) (b : a≤B)
    (c : Cross a (D B x) j) :
    G a B x ↔ Guard a a ∧ Hits (2^j*a) x := by
  rw [front unitA b]
  constructor
  · rintro ⟨g,z,k,⟨i,p⟩,⟨t,e⟩,v,h⟩
    have q : i+t=0 := by
      by_cases l : i+t=0
      · exact l
      · exact False.elim (f _ (by omega : 0<i+t) (by rw [shifted,p,e]))
    rw [show i=0 by omega,run] at p
    subst z
    rwa [unique c v, and_iff_right g]
  · exact fun h => ⟨h.1,a,j,⟨0,rfl⟩,⟨0,rfl⟩,c,h.2⟩

#print axioms same
#print axioms failure
#print axioms earlier
#print axioms front
#print axioms single
end GuardFront

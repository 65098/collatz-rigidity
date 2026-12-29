-- Lean 4.19.0. Core snapshot with ExitBarrier and MobileTail.
import ExitBarrier
import MobileTail
namespace ExitTransport
open CrossScale Clock24 ChargeLanding FloorVisits GateTest InverseExit ExitBarrier
open MobileTail PrimitiveRoots FloorRoot

-- Concatenate first exits. The earlier exit may already exceed the new threshold.
theorem compose {M A x r a s t : Nat} (le : M≤A)
    (p : FirstHigh M x r s) (q : FirstHigh A r a t) :
    FirstHigh A x a (s+t) ∧ odds x (s+t)=odds x s+odds r t := by
  refine ⟨⟨by rw [shifted,p.1,q.1],q.2.1,?_⟩,by rw [splitOdds,p.1]⟩
  intro j l h
  by_cases b : j<s
  · exact p.2.2 j b ⟨Nat.lt_of_le_of_lt le h.1,h.2⟩
  have e := q.2.2 (j-s) (by omega)
  rw [← p.1,← shifted,Nat.add_sub_of_le (by omega)] at e
  exact e h

theorem lower {M A r a b c t : Nat} (le : M≤A)
    (p : Least M r b) (q : FirstHigh A r a t) (g : Least A a c) : c≤b := by
  obtain ⟨s,f⟩ := p.2.2.1
  exact g.2.2.2 _ _ p.1 (Nat.le_trans p.2.1 le) (compose le f q).1

-- The old exit of a surviving minimum is unique, including in a cycle.
theorem uniqueParent {M r r' b : Nat} (p : Least M r b) (q : Least M r' b) :
    r=r' := by
  obtain ⟨_,f⟩ := p.2.2.1
  obtain ⟨_,g⟩ := q.2.2.1
  exact (highUnique f g).2

-- A low cut z then an intermediate exit r. No limit is imposed on
-- the time from r to the final high exit a.
def Via (L M A x r a n Q : Nat) :=
  ∃ z i s t, Landing L x z i ∧ (∀ j<i, ¬High A (run x j)) ∧
    FirstHigh M z r s ∧ FirstHigh A r a t ∧
    odds x i+odds z s≤n ∧ odds x (i+s+t)=Q

theorem exitTime {L M A x r a n Q : Nat} (le : M≤A)
    (v : Via L M A x r a n Q) :
    ∃ t, FirstHigh A r a t ∧ odds r t≤Q ∧ Q≤odds r t+n ∧
    ∃ w, FirstHigh A x a w ∧ odds x w=Q := by
  obtain ⟨z,i,s,t,h,g,p,u,b,e⟩ := v
  obtain ⟨w,c⟩ := compose le p u
  rw [Nat.add_assoc,splitOdds,h.1,c] at e
  refine ⟨t,u,by omega,by omega,i+(s+t),⟨by rw [shifted,h.1,w.1],w.2.1,?_⟩,
      by rw [splitOdds,h.1,c,e]⟩
  intro j l d
  by_cases a : j<i
  · exact g j a d
  have f := w.2.2 (j-i) (by omega)
  rw [← h.1,← shifted,Nat.add_sub_of_le (by omega)] at f
  exact f d

theorem cluster {L M A x y r a b n Q R : Nat} (le : M≤A)
    (v : Via L M A x r a n Q) (w : Via L M A y r b n R) :
    a=b ∧ Q≤R+n ∧ R≤Q+n := by
  obtain ⟨t,h,u,l,_⟩ := exitTime le v
  obtain ⟨s,g,d,k,_⟩ := exitTime le w
  obtain ⟨e,p⟩ := highUnique h g
  subst s
  exact ⟨p,by omega,by omega⟩

-- Splice a competing short primitive ancestor into the same low-then-high bill.
theorem attachBill {L A z u a i H K : Nat} (e : run u i=z)
    (s : i≤H) (big : 2^H*L<z) (b : Bill L A K z a) :
    Bill L A (odds u i+K) u a ∧ K≤odds u i+K ∧ odds u i+K≤K+H := by
  obtain ⟨v,t,r,g,h,k⟩ := b
  have p : ∀ j<i, L<run u j := by
    intro j w
    apply Nat.lt_of_not_ge
    intro c
    have a := rise (run u j) (i-j)
    rw [← shifted,Nat.add_sub_of_le (by omega),e] at a
    exact Nat.not_le_of_gt big (Nat.le_trans a (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0<2) (show i-j≤H by omega)) c))
  have q := Competition.oddsBound u i
  refine ⟨⟨v,i+t,r,⟨by rw [shifted,e,g.1],g.2.1,?_⟩,h,by rw [splitOdds,e];omega⟩,by omega,by omega⟩
  intro j w
  by_cases c : j<i
  · exact p j c
  have f := g.2.2 (j-i) (by omega)
  rwa [← e,←shifted,Nat.add_sub_of_le (by omega)] at f

theorem rootAndBill {m L A z a n H K Q : Nat} (root : Minimum m)
    (unit : z%3≠0) (big : 2^H*L<z) (g : m≤L)
    (l : Landing m z m n) (k : odds z n=K) (b : Bill L A Q z a)
    (short : ∀ u≤z, ∀ i, run u i=z → i≤H) :
    ∃ u i, Primitive u ∧ i≤H ∧ run u i=z ∧ Landing m u m (i+n) ∧
      Bill L A (odds u i+Q) u a ∧ odds u (i+n)=odds u i+K ∧ odds u i≤H := by
  have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^H) g) big
  obtain ⟨u,i,p,_,s,e,_,r,_⟩ := primitiveClock root unit h l k short
  exact ⟨u,i,p,s,e,r,(attachBill e s big b).1,by rw [splitOdds,e,k],
    Nat.le_trans (Competition.oddsBound _ _) s⟩

#print axioms lower
#print axioms cluster
#print axioms rootAndBill
end ExitTransport

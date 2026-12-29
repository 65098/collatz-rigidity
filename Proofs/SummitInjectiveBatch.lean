import SummitDistinct
import Proofs.SummitBatch

namespace SummitInjectiveBatch
open GuardSummit SummitTripleFailure SummitConflict SummitDistinct
open StableEntry PrimitiveRoots GuardSparse OddCharge WordCover
open SummitTripleLocal (idx)

/-- Keep the offset explicitly: the interval bounds in sequence alone
do not force parity of the chosen exponent. -/
theorem offset (k : Nat) :
    ∃ a, ∃ r<3, Family a (idx k+2*r) ∧ Drop a (idx k+2*r) 16 := by
  have o : idx k%2=1 := by unfold idx;omega
  have h : 32≤idx k := by unfold idx;omega
  obtain ⟨a,f⟩ := summit o (by omega)
  obtain ⟨b,g⟩ := summit (n:=idx k+2) (by omega) (by omega)
  obtain ⟨c,z⟩ := summit (n:=idx k+4) (by omega) (by omega)
  by_cases x : Drop a (idx k) 16
  · exact ⟨a,0,by decide,f,x⟩
  by_cases y : Drop b (idx k+2) 16
  · exact ⟨b,1,by decide,g,y⟩
  by_cases w : Drop c (idx k+4) 16
  · exact ⟨c,2,by decide,z,w⟩
  have ab := tie f g x y (SummitTripleLocal.meet k).1
  have ac := tie f z x w (SummitTripleLocal.meet k).2
  subst b;subst c
  exact False.elim (SummitTripleLocal.impossible (a:=a) k f.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.1 z.2.2.2.2.2.2.1)

theorem batch (K B D : Nat) :
    ∃ s, ∃ A : Nat → Nat,
      (∀ i<D, ∀ j<D, i≠j → A i≠A j) ∧
      ∀ i<D, B<A i ∧ ∃ r<3, let n := idx (s+i)+2*r
        Family (A i) n ∧ Drop (A i) n 16 ∧ (A i).log2+K<n ∧ Fails (A i) n := by
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨s,hs,h⟩ := SummitBatch.margins K D L
  let A := fun i => Classical.choose (offset (s+i))
  have spec (i : Nat) : ∃ r<3, Family (A i) (idx (s+i)+2*r) ∧
      Drop (A i) (idx (s+i)+2*r) 16 := Classical.choose_spec (offset (s+i))
  refine ⟨s,A,?_,?_⟩
  · intro i _ j _ ne
    obtain ⟨r,u,f,x⟩ := spec i
    obtain ⟨t,v,q,y⟩ := spec j
    exact SummitDistinct.distinct f q (by unfold idx;omega)
      (by unfold idx;omega) (by unfold idx;omega) x y
  · intro i l
    obtain ⟨r,u,f,x⟩ := spec i
    have bad := (failClock f x).1
    have high : B<A i := Nat.lt_of_not_ge fun le => by
      have z := g _ le _ ⟨.inl bad,f⟩
      unfold idx at z
      omega
    exact ⟨high,r,u,f,x,h i l r u _ f,deeper f bad⟩

theorem count (D : Nat) :
    D ≤ tally (fun a => Candidates a ∧ ¬Guard a a) (2^(1889+16384*D)) := by
  obtain ⟨A,E,w,inj⟩ := SummitDistinct.sequence
  have ones (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  have c := sumCover (fun _ => True) (fun a => Candidates a ∧ ¬Guard a a)
    (fun a i => A i=a) D (2^(1889+16384*D)) 1 (by
      intro i l _
      obtain ⟨_,u,f,x⟩ := w i
      unfold idx at u
      have upper : A i < 2^(1889+16384*D) := Nat.lt_of_lt_of_le f.2.2.1
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨_,upper,⟨⟨f.2.2.2.1,f.2.2.2.2.1⟩,(failClock f x).1⟩,rfl⟩) (by
      intro a _ _
      unfold tally
      apply FloorUnion.cover _ (fun _ i => A i=a)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · intro _ _ i _ j _ u v
        rcases Nat.lt_trichotomy i j with l|l|l
        · exact False.elim (inj i j l (u.trans v.symm))
        · exact l
        · exact False.elim (inj j i l (v.trans u.symm)))
  rwa [ones,Nat.one_mul] at c

end SummitInjectiveBatch

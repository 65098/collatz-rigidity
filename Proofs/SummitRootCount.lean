import SummitDistinct
import Proofs.SummitRunBound
import SummitDoubleFail
import SummitResidue

namespace SummitRootCount
open SummitRuns SummitRunCount GuardSummit StableEntry PrimitiveRoots FloorUnion WordCover

def LostRoot (A : Nat → Nat) (N a : Nat) :=
  ¬Guard a a ∧ ∃ i<N, A i=a

/-- Charge each occurrence of a failed root to the first index with
its endpoint. Two such occurrences cannot share the charge. -/
theorem occurrences (N s d : Nat) (o : s%2=1) (l : 2≤d) (big : 2*d≤s)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i))
    (a : Nat) (bad : ¬Guard a a) :
    tally (fun i => A i=a) N ≤ tally (Miss s d) N := by
  rw [← Nat.one_mul (tally (Miss s d) N)]
  apply sumCover _ _ (fun j i => A i=a ∧ F s d i=F s d j)
  · intro i hi p
    obtain ⟨j,u,f⟩ := least (P:=fun j => F s d j=F s d i) ⟨i,rfl⟩
    have h := f i rfl
    refine ⟨j,by omega,?_,p,u.symm⟩
    by_cases z : j=0
    · exact .inl z
    right
    intro v
    have y := SummitRuns.reduce (by unfold Index;omega : Index s (j-1)%2=1) l v
    unfold Edge at y
    rw [show Index s (j-1)+2=Index s j by unfold Index;omega] at y
    exact Nat.not_le_of_gt (by omega : j-1<j) (f _ (y.trans u))
  · intro j _ _
    apply cover _ (fun _ i => A i=a ∧ F s d i=F s d j)
    · exact fun _ _ t => ⟨0,by decide,t⟩
    rintro _ _ i hi k hk ⟨p,x⟩ ⟨q,y⟩
    have gi := g i hi
    have gk := g k hk
    rw [p] at gi
    rw [q] at gk
    by_cases e : i=k
    · exact e
    exact False.elim (bad (SummitDoubleFail.common gi gk
      (d:=d) (by unfold Index;omega) (by unfold Index;omega)
      (by unfold Index;omega) (x.trans y.symm)))

theorem distinct (N s d : Nat) (o : s%2=1) (l : 2≤d) (big : 2*d≤s)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i)) :
    N ≤ (2+tally (LostRoot A N) (2^(s+2*N)))*tally (Miss s d) N := by
  have h := SummitRunBound.failures N s d o l big A g
  have v : tally (fun i => ¬Guard (A i) (A i)) N ≤
      tally (Miss s d) N * tally (LostRoot A N) (2^(s+2*N)) := by
    apply sumCover _ _ (fun a i => A i=a)
    · intro i hi p
      exact ⟨A i,Nat.lt_of_lt_of_le (g i hi).2.2.1 (Nat.pow_le_pow_right
        (by decide : 0<2) (by unfold Index;omega)),⟨p,i,hi,rfl⟩,rfl⟩
    · exact fun a _ p => occurrences N s d o l big A g a p.1
  rw [Nat.add_mul,Nat.mul_comm (tally (LostRoot A N) _)]
  omega

theorem residue (N s m : Nat) (o : s%2=1) (big : 2*(m+3)≤s) (cap : N≤2^m)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i)) :
    N ≤ (2+tally (LostRoot A N) (2^(s+2*N)))*
      (1+tally (SummitResidue.Bad (m+3+1)) (2^(m+3+1))) :=
  Nat.le_trans (distinct N s (m+3) o (by omega) big A g)
    (Nat.mul_le_mul_left _ (SummitResidue.cost s m N cap))

/-- Every index outside Keep accounts for a different failed root,
even when the synchronous endpoints are different. -/
theorem additive (N s d : Nat) (o : s%2=1) (l : 2≤d) (big : 2*d≤s)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i)) :
    N ≤ 2*tally (Miss s d) N + tally (LostRoot A N) (2^(s+2*N)) := by
  let P := Keep s d N A
  have count : tally (fun i => ¬P i) N ≤ 1*tally (LostRoot A N) (2^(s+2*N)) := by
    apply sumCover _ _ (fun a i => ¬P i ∧ A i=a)
    · intro i hi p
      have bad : ¬Guard (A i) (A i) := fun h => p (SummitRunCount.guard g hi h)
      exact ⟨A i,Nat.lt_of_lt_of_le (g i hi).2.2.1 (Nat.pow_le_pow_right
        (by decide : 0<2) (by unfold Index;omega)),⟨bad,i,hi,rfl⟩,p,rfl⟩
    · intro a _ _
      apply cover _ (fun _ i => ¬P i ∧ A i=a)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      rintro _ _ i hi j hj ⟨p,u⟩ ⟨q,v⟩
      by_cases eq : i=j
      · exact eq
      exact False.elim (SummitDistinct.distinct (g i hi) (g j hj)
        (by unfold Index;omega) (by unfold Index;omega) (by unfold Index;omega)
        (SummitDistinct.drops g p) (SummitDistinct.drops g q) (u.trans v.symm))
  rw [Nat.one_mul] at count
  have partition (n : Nat) : tally P n + tally (fun i => ¬P i) n = n := by
    unfold tally
    rw [← TripleAverage.add]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OddCharge.bill,ih]
      by_cases h : P n <;> simp [bit,h]
  exact Nat.le_trans (Nat.le_of_eq (partition N).symm)
    (Nat.add_le_add (SummitRunCount.bound s d N big o l A g) count)

end SummitRootCount

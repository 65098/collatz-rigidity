import Proofs.SummitRootCount
import SummitMultiplicity

namespace SummitSliceRoots
open SummitRuns GuardSummit SummitRootCount SummitDistinct SummitMultiplicity
open FloorUnion PrimitiveRoots OddCharge WordCover

/-- Charge all drops globally, including drops in different windows. -/
theorem inject (N s d : Nat) (hi : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (fun i => Drop (A i) (Index s i) d) N ≤ tally (LostRoot A N) (2^(s+2*N)) := by
  rw [← Nat.one_mul (tally (LostRoot A N) _)]
  apply sumCover _ _ (fun a i => Drop (A i) (Index s i) d ∧ A i=a)
  · intro i hi p
    exact ⟨A i,Nat.lt_of_lt_of_le (g i hi).2.2.1 (Nat.pow_le_pow_right
      (by decide : 0<2) (by unfold Index;omega)),⟨(failClock (g i hi) p).1,i,hi,rfl⟩,p,rfl⟩
  · intro a _ _
    apply cover _ (fun _ i => Drop (A i) (Index s i) d ∧ A i=a)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    rintro _ _ i r j t ⟨p,u⟩ ⟨q,v⟩
    apply Classical.byContradiction
    intro ne
    exact SummitDistinct.distinct (g i r) (g j t) (by unfold Index;omega)
      (by unfold Index;omega) (by unfold Index;omega) p q (u.trans v.symm)

theorem single (s m : Nat) (o : s%2=1) (hi : 2*(m+3)≤s) (A : Nat → Nat)
    (g : ∀ i<2^m+2, Family (A i) (Index s i)) :
    tally (pair m) (2^m) ≤ tally (LostRoot A (2^m+2)) (2^(s+2*(2^m+2))) :=
  Nat.le_trans (SummitMultiplicity.double s m o hi A g) (inject _ _ _ hi A g)

private theorem splitAtIndex (P : Nat → Prop) (a b : Nat) :
    tally P (a+b) = tally P a + tally (fun i => P (a+i)) b := by
  unfold tally
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ a b,bill,ih,bill,Nat.add_assoc]

/-- Every full block of length 2^m+2 contributes the same lower bound;
an incomplete last block may be discarded. -/
theorem blocks (s m N k : Nat) (o : s%2=1) (hi : 2*(m+3)≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) (cap : k*(2^m+2)≤N) :
    k*tally (pair m) (2^m) ≤ tally (LostRoot A N) (2^(s+2*N)) := by
  let P := fun i => Drop (A i) (Index s i) (m+3)
  let W := 2^m+2
  have aux (b : Nat) (l : b*W≤N) : b*tally (pair m) (2^m) ≤ tally P (b*W) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul] at l
      rw [Nat.succ_mul,Nat.succ_mul,splitAtIndex]
      apply Nat.add_le_add (ih (Nat.le_trans (Nat.le_add_right _ _) l))
      have eq (i : Nat) : Index (Index s (b*W)) i = Index s (b*W+i) := by unfold Index;omega
      have w := SummitMultiplicity.double (Index s (b*W)) m (by unfold Index;omega)
        (by unfold Index;omega) (fun i => A (b*W+i)) (by
          intro i r
          rw [eq]
          change i<W at r
          exact g _ (by omega))
      simpa only [eq] using w
  apply Nat.le_trans (aux k cap)
  apply Nat.le_trans _ (inject N s _ hi A g)
  change tally P _ ≤ tally P N
  conv => rhs; rw [← Nat.add_sub_of_le cap,splitAtIndex]
  exact Nat.le_add_right _ _

end SummitSliceRoots

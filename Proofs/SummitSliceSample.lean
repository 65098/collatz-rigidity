import Proofs.SummitSliceRoots
import Proofs.GuardSparse

namespace SummitSliceSample
open SummitRuns GuardSummit SummitRootCount SummitMultiplicity PrimitiveRoots
open CrossScale Clock24 OddCharge

/-- A list of distinct successful residues suffices for a lower bound.
The list need not contain every successful residue. -/
theorem sparse (m : Nat) (xs : List Nat) (uniq : xs.Nodup)
    (ok : ∀ j∈xs, j<2^m ∧ pair m j) : xs.length ≤ tally (pair m) (2^m) := by
  have flat (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [WordCover.bit]
  have h : tally (fun _ => True) xs.length ≤ 1*tally (pair m) (2^m) := by
    apply sumCover _ _ (fun j i => xs[i]?=some j)
    · intro i hi _
      have s := ok _ (List.getElem_mem hi)
      exact ⟨_,s.1,s.2,List.getElem?_eq_getElem hi⟩
    · intro j _ _
      apply FloorUnion.cover _ (fun _ i => xs[i]?=some j)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      intro _ _ i hi k hk p q
      rw [List.getElem?_eq_getElem hi] at p
      rw [List.getElem?_eq_getElem hk] at q
      have e := Option.some.inj (p.trans q.symm)
      have diff := List.pairwise_iff_getElem.mp uniq
      rcases Nat.lt_trichotomy i k with l|l|l
      · exact False.elim (diff i k hi hk l e)
      · exact l
      · exact False.elim (diff k i hk hi l e.symm)
  simpa only [flat,Nat.one_mul] using h

def aligned (m j : Nat) : Bool :=
  decide (run (16*j) (m+4)=run (16*j+1) (m+4) ∧ odds (16*j) (m+4)=odds (16*j+1) (m+4))

def check (m j : Nat) : Bool :=
  decide (j<2^m) && aligned m j && aligned m ((9*j+1)%2^m)

theorem accepted (m j : Nat) (h : check m j=true) : j<2^m ∧ pair m j := by
  simp only [check,aligned,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,fun f => f h.1.2,fun f => f h.2⟩


def sample : List Nat := [
  187, 731, 955, 1243, 1382, 1755, 2779, 2871, 3291, 5339,
  5631, 5851, 6107, 7387, 8923, 9015, 9435, 9947, 11063, 11483,
  12251, 13111, 13531, 14043, 14299, 14878, 15067, 15579, 16347, 17115,
  17339, 17627, 18139, 19163, 19255, 19675, 20279, 20891, 21403, 21723,
  22235, 22491, 23259, 23515, 23771, 25307, 25399, 25819, 25958, 26331,
  27447, 27867, 28471, 28635, 28902, 29627, 29915, 30207, 30427, 30683,
  31707, 31963, 32955, 33499, 33723, 34011, 34523, 35255, 35547, 35639,
  36059, 37687, 37819, 38107, 38399, 38619, 38875, 40155, 40379, 40923,
  41147, 41691, 41783, 42203, 42715, 43831, 44251, 45019, 45879, 46299,
  46811, 47067, 47835, 48347, 49115, 49883, 50107, 50395, 50907, 51931,
  52023, 52155, 52443, 52535, 53047, 54171, 54491, 55003, 55259, 56283,
  56539, 57819, 58075, 58167, 58587, 58726, 59099, 60215, 60635, 61403,
  61495, 62363, 62395, 62683, 63195, 63451, 64731]

set_option maxRecDepth 4096 in
theorem checked : sample.all (check 16)=true := by decide +kernel

set_option maxRecDepth 4096 in
theorem distinct : sample.Nodup := by decide +kernel

theorem lower : 127 ≤ tally (pair 16) (2^16) :=
  sparse 16 sample distinct (fun j hj => accepted _ _ (List.all_eq_true.mp checked j hj))

theorem blocks (s N k : Nat) (o : s%2=1) (hi : 38≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) (cap : k*65538≤N) :
    k*127 ≤ tally (LostRoot A N) (2^(s+2*N)) :=
  Nat.le_trans (Nat.mul_le_mul_left k lower) (SummitSliceRoots.blocks s 16 N k o hi A g cap)

open GuardSparse StableEntry WordCover Classical

theorem unconditional (k : Nat) :
    127*k ≤ tally (fun a => Candidates a ∧ ¬Guard a a) (2^(39+131076*k)) := by
  have ex (i : Nat) : ∃ a, Family a (Index 39 i) :=
    summit (n:=Index 39 i) (by unfold Index;omega) (by unfold Index;omega)
  let A := fun i => Classical.choose (ex i)
  have fam (i : Nat) : Family (A i) (Index 39 i) := Classical.choose_spec (ex i)
  have b := blocks 39 (k*65538) k (by decide) (by decide) A (fun i _ => fam i) (Nat.le_refl _)
  rw [Nat.mul_comm k 127,show 39+2*(k*65538)=39+131076*k by omega] at b
  apply Nat.le_trans b
  unfold tally
  apply HubVariance.mono
  intro a _
  by_cases p : LostRoot A (k*65538) a
  · have c : Candidates a := by
      obtain ⟨i,_,rfl⟩ := p.2
      exact ⟨(fam i).2.2.2.1,(fam i).2.2.2.2.1⟩
    simp [bit,p,c,p.1]
  · simp [bit,p]

end SummitSliceSample

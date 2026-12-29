-- Lean 4.19 / 4.30.0-rc2. Keep the overlap term, no independence.
import SummitPairTree
namespace SummitCorrelation
open SummitTree SummitSlice SummitMultiplicity SummitPairTree SummitRuns SummitDistinct
open PrimitiveRoots FloorUnion OddCharge WordCover Classical GuardSummit

def shift (m i : Nat) := (9*i+1)%2^m
def overlap (m i : Nat) := slice m i ∧ slice m (shift m i)

theorem rotation (m : Nat) (P : Nat → Prop) :
    tally (fun i => P (shift m i)) (2^m) = tally P (2^m) := by
  have a (i : Nat) : shift m (code 1 m i) = code 3 m i := by
    unfold shift
    rw [← next (by decide : 1%2=1)]
    unfold code SummitResidue.point
    rw [show Index 1 (i+1)=Index 3 i by unfold Index;omega]
  rw [← perm (by decide : 1%2=1) m (fun i => P (shift m i))]
  simp only [a]
  exact perm (by decide : 3%2=1) m P

theorem eqn (m : Nat) :
    tally (pair m) (2^m)+2*tally (slice m) (2^m)=2^m+tally (overlap m) (2^m) := by
  have h (N : Nat) : tally (pair m) N+tally (slice m) N+
      tally (fun i => slice m (shift m i)) N=N+tally (overlap m) N := by
    induction N with
    | zero => rfl
    | succ n ih =>
      have t (P : Nat → Prop) : tally P (n+1)=tally P n+bit (P n) := rfl
      rw [t,t,t,t]
      have q : bit (pair m n)+bit (slice m n)+bit (slice m (shift m n))=1+bit (overlap m n) := by
        change bit (¬slice m n ∧ ¬slice m (shift m n))+_+_=_
        by_cases b : slice m n <;> by_cases a : slice m (shift m n) <;> simp [bit,overlap,a,b]
      omega
  have z := h (2^m)
  rw [rotation] at z
  omega

theorem squeeze (m : Nat) :
    tally (pair m) (2^m)+tally (slice m) (2^m)≤2^m ∧
    2^m≤tally (pair m) (2^m)+2*tally (slice m) (2^m) := by
  have t : tally (overlap m) (2^m)≤tally (slice m) (2^m) := by
    apply HubVariance.mono
    intro i _
    by_cases b : slice m i <;> simp [bit,overlap,b] <;> split <;> omega
  have := eqn m
  omega

theorem paid (s m : Nat) (o : s%2=1) (hi : 2*(m+3)≤s) (A : Nat → Nat)
    (g : ∀ i<2^m+2, Family (A i) (Index s i)) :
    2^m + tally (overlap m) (2^m) ≤
      tally (fun i => Drop (A i) (Index s i) (m+3)) (2^m+2) +
      2*weight ⟨0,0⟩ ⟨1,2⟩ m := by
  rw [← eqn,← root]
  exact Nat.add_le_add_right (SummitMultiplicity.double s m o hi A g) _
#print axioms rotation
#print axioms eqn
#print axioms squeeze
#print axioms paid
end SummitCorrelation

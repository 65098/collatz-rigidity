import SummitRunCount

namespace SummitRunBound
open SummitRuns GuardSummit StableEntry PrimitiveRoots WordCover Classical

theorem total (N s d : Nat) (o : s%2=1) (l : 2≤d) (big : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (fun i => Guard (A i) (A i)) N ≤ 2*tally (Miss s d) N := by
  apply Nat.le_trans _ (SummitRunCount.bound s d N big o l A g)
  unfold tally
  apply HubVariance.mono
  intro i hi
  by_cases p : Guard (A i) (A i)
  · have h := SummitRunCount.guard (d:=d) g hi p
    simp [bit,p,h]
  · simp [bit,p]

theorem failures (N s d : Nat) (o : s%2=1) (l : 2≤d) (big : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    N - 2*tally (Miss s d) N ≤ tally (fun i => ¬Guard (A i) (A i)) N := by
  have splitCount (n : Nat) : tally (fun i => Guard (A i) (A i)) n +
      tally (fun i => ¬Guard (A i) (A i)) n = n := by
    unfold tally
    rw [← TripleAverage.add]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OddCharge.bill,ih]
      by_cases p : Guard (A n) (A n) <;> simp [bit,p]
  have := total N s d o l big A g
  have := splitCount N
  omega

end SummitRunBound

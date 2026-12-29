import SharedTrace
import SharedWindow

namespace TraceWindow
open PrimitiveRoots SharedTrace SharedWindow

/-- An unrestricted encounter by the landing time is equivalent to some
listed orbit passing through the landing value. Repeated anchors are allowed. -/
theorem capturedIff (B n N m : Nat) (U : Nat → Nat) (i : Nat) :
    Captured B n N m U i ↔ ∃ j<m, Reached B n N (U j) i := by
  rw [SharedTrace.projection]
  constructor
  · rintro ⟨z,a,j,h,r,e⟩
    exact ⟨j,h,z,a,r,e⟩
  · rintro ⟨j,h,z,a,r,e⟩
    exact ⟨z,a,j,h,r,e⟩

/-- Count sources, not pairs of a source and a witnessing anchor. -/
theorem tallyEq (B n N m : Nat) (U : Nat → Nat) (L : Nat) :
    tally (Captured B n N m U) L =
      tally (fun i => ∃ j<m, Reached B n N (U j) i) L := by
  exact congrArg (fun P => tally P L) (funext fun i => propext (capturedIff B n N m U i))

/-- Same hypotheses, source count and anchor term as SharedWindow.batch.
The exceptional term no longer carries the factor 9*k+1. -/
theorem batch (B n N W l k m : Nat) (U : Nat → Nat)
    (cap : 2*n≤B) (size : n*(2*N)<B*W) (level : B<2^l) (depth : 9*k≤l) :
    20^k*tally (fun i => ∃ j<m, Reached B n N (U j) i) N ≤
    (2*W*(n+1))*(22*(19^k*2^l))+20^k*(2*W*(n+1)*(9*k)*m) := by
  rw [← tallyEq]
  apply Nat.le_trans (SharedTrace.total B n N W l k m U cap size level depth)
  rw [Nat.mul_add]
  exact Nat.le_of_eq (by congr 1; ac_rfl)

/-- The previous bound equals the new one plus exactly this nonnegative
quantity. At k=0 the two bounds agree. -/
theorem savings (n W l k m : Nat) :
    (2*W*(n+1))*(22*(9*k+1)*(19^k*2^l))+20^k*(2*W*(n+1)*(9*k)*m) =
    ((2*W*(n+1))*(22*(19^k*2^l))+20^k*(2*W*(n+1)*(9*k)*m)) +
    (2*W*(n+1))*(22*(19^k*2^l))*(9*k) := by
  rw [Nat.mul_add 22, Nat.mul_one, Nat.add_mul, Nat.mul_add]
  rw [show 2*W*(n+1)*(22*(9*k)*(19^k*2^l)) =
    (2*W*(n+1))*(22*(19^k*2^l))*(9*k) by ac_rfl]
  omega

end TraceWindow

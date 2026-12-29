import IslandEscape
import GuardRunStack

namespace IslandStack
open GateTest IslandEscape GuardRunStack

/-- The same surviving triples satisfy the cost bound for all coding parameters. -/
theorem wide (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4))
    (R : ℕ → ℕ) (s : Summable (activeRate R)) :
    ¬Summable (rate (fun h t =>
      (safe M Z h t ∧ IslandGap.Wide (R h) h t) ∧ Strong h t)) :=
  transfer (fun h t => safe M Z h t ∧ IslandGap.Wide (R h) h t)
    (fun _ _ p => p.1.1.1.1.1) (IslandEscape.deep bad M Z room R s)

/-- Dropping the gap restriction removes the occupation hypothesis. -/
theorem safeStrong (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (fun h t => safe M Z h t ∧ Strong h t)) :=
  transfer (safe M Z) (fun _ _ p => p.1.1.1.1) (GuardRunIsland.deep bad M Z room)

#print axioms wide
#print axioms safeStrong
end IslandStack

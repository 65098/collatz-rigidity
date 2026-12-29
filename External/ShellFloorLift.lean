import ShellFloorFirst
import Q3ShellOdd
import MinArrival

/-! Convert a first shortcut arrival at an odd target into its first odd clock. -/
namespace ShellFloorLift
open Q1Retention Clock24 CrossScale
variable {b y j : ℕ}

theorem convert (o : b%2=1) (p : run b j%2=1)
    (h : ∀ t<j, run b t ≠ run b j) :
    ShellTargetFirst.first (run b j) b (odds b j) := by
  constructor
  · simpa only [od _ o, od _ p] using (Q3ShellOdd.project b j).symm
  intro i hi e
  obtain ⟨d, a, u, _⟩ := Q3ShellOdd.lift b o i
  apply h d _ (u.trans e)
  by_contra! l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ChargeLanding.splitOdds] at a
  omega

theorem first (o : b%2=1) (a : MinArrival.first b j) :
    ShellTargetFirst.first (run b j) b (odds b j) := by
  apply convert o _ (fun _ u => (a.2 _ u).ne')
  by_contra! l
  have p := Q1SparseRun.positive b (by omega) j
  have k := a.1 (j+1)
  rw [run,T,if_pos (show run b j%2=0 by omega)] at k
  omega

#print axioms first
end ShellFloorLift

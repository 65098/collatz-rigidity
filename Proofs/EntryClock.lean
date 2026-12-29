import EntryWindow
import Clock24

namespace CollatzResearch
open CrossScale Clock24

theorem entryRun (b i : Nat) : EntryWindow.run b i = run b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [EntryWindow.run,run,ih]
    rfl

theorem entryOddCount (b i : Nat) : EntryWindow.oddCount b i = odds b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [EntryWindow.oddCount,odds,ih,entryRun]

/-- First visit to any value on the spine. The two clocks need not be equal. -/
theorem entryOnClock (x b t i k : Nat) :
    EntryWindow.Entry x b t i k ↔
      run b i = run x t ∧ odds b i = k ∧
      ∀ j, j<i → ∀ l, run b j ≠ run x l := by
  simp only [EntryWindow.Entry,entryRun,entryOddCount]

end CollatzResearch

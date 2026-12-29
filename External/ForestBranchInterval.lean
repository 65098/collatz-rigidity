import ForestBranchRow

namespace ForestBranchInterval
open Finset ForestBranchRow CrossScale ForestDeltaError

def lo (r : Row) : ℤ := (3:ℤ)^r.p-2^r.p-r.off
def hi (t : ℕ) (r : Row) : ℤ := min r.cap ((3:ℤ)^r.p*2^(t-r.p)-2^t-r.off)

theorem interval {t : ℕ} {r : Row} {v : ℤ} (H : v∈values t r) : lo r≤v ∧ v≤hi t r := by
  obtain ⟨a,b⟩ := (ForestBranchRow.mem t r v).mp H
  obtain ⟨x,X,e⟩ := mem_image.mp a
  have p := (mem_filter.mp X).2
  have L := ForestPairLine.minimum x t
  have U := ForestSplitFiber.upper x t
  unfold OddCharge.top OddCharge.base at L
  unfold OddCharge.top at U
  rw [p] at L U
  rw [mul_add] at U
  have l : (3:ℤ)^r.p*x+3^r.p≤2^t*(run x t:ℤ)+2^r.p := by exact_mod_cast L
  have u : (2:ℤ)^t*run x t+2^t≤3^r.p*(x:ℤ)+3^r.p*2^(t-r.p) := by exact_mod_cast U
  unfold err at e
  unfold lo hi
  exact ⟨by omega,le_min b (by omega)⟩

open Lean in
run_cmd do
  let n := `ForestBranchInterval.interval
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestBranchRow.mem,`ForestPairLine.minimum,`ForestSplitFiber.upper] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestBranchInterval

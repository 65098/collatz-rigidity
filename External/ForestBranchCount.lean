import ForestBranchBlock
import ForestBranchLeaf
import ForestBranchResidue

namespace ForestBranchCount
open ForestBranchFrame ForestBranchLeaf ForestBranchBlock ForestBranchResidue

def total : ℕ → Frame → ℕ
  | 0,F => leaf F
  | t+1,F => if blocked (t+1) F then 0 else
      total t (child t F 0)+total t (child t F 1)

theorem total_eq (t : ℕ) (F : Frame) : total t F=(solutions t F).card := by
  induction t generalizing F with
  | zero => exact (exactLeaf F).symm
  | succ t ih =>
    rw [total]
    split
    · next H => rw [ForestBranchBlock.empty H,Finset.card_empty]
    · rw [ih,ih,ForestBranchFrame.count]

def distinct : ℕ → ℕ → Frame → ℕ
  | 0,t,F => min 1 (total t F)
  | _+1,0,F => leaf F
  | a+1,t+1,F => if blocked (t+1) F then 0 else
      distinct a t (child t F 0)+distinct a t (child t F 1)

theorem exactCount {a t : ℕ} (H:a≤t) (F : Frame) :
    distinct a t F=(residues a t F).card := by
  induction a generalizing t F with
  | zero => rw [distinct,total_eq,ForestBranchResidue.base]
  | succ a ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [distinct]
      split
      · next E => simp [residues,ForestBranchBlock.empty E]
      · rw [ForestBranchResidue.split,ih (by omega),ih (by omega)]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchCount.total_eq, #[`ForestBranchLeaf.exactLeaf,`ForestBranchBlock.empty,`ForestBranchFrame.count]),
      (`ForestBranchCount.exactCount, #[`ForestBranchCount.total_eq,`ForestBranchResidue.split,`ForestBranchResidue.base,`ForestBranchBlock.empty])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchCount

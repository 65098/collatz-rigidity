import ForestBranchRow
import ForestBranchSplit

namespace ForestBranchFrame
open ForestBranchRow Finset
abbrev Frame := Fin 4 → Row

def solutions (t : ℕ) (F : Frame) : Finset ℤ :=
  (values t (F 0)).filter fun v => ∀ i, v∈values t (F i)

def child (t : ℕ) (F : Frame) (b : ℤ) : Frame := fun i => nextRow t b (F i)

theorem allRows (t : ℕ) (F : Frame) (v : ℤ) :
    v∈solutions t F ↔ ∀ i,v∈values t (F i) := by
  rw [solutions,mem_filter]
  exact ⟨And.right,fun H => ⟨H 0,H⟩⟩

theorem descend (t : ℕ) (F : Frame) (b u : ℤ) :
    2*u+b∈solutions (t+1) F ↔ u∈solutions t (child t F b) := by
  rw [allRows,allRows]
  exact forall_congr' fun i => ForestBranchRow.step t (F i) b u

theorem count (t : ℕ) (F : Frame) :
    (solutions (t+1) F).card=(solutions t (child t F 0)).card+(solutions t (child t F 1)).card :=
  ForestBranchSplit.split _ _ _ (fun u => by simpa using descend t F 0 u) (descend t F 1)

def start (t p : ℕ) (h c : ℤ) : Frame :=
  fun i => let a := (![0,h,c,c+h] : Fin 4 → ℤ) i
           ⟨p,a,((2:ℤ)^t*p)/3-a⟩

theorem init (t p : ℕ) (h c : ℤ) :
    solutions (t-1) (start t p h c)=ForestRectEnergy.boxes (ForestRectStrip.allowed t p) h c := by
  ext v
  have four (P : Fin 4 → Prop) : (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    refine ⟨fun g => ⟨g 0,g 1,g 2,g 3⟩,?_⟩
    rintro ⟨a,b,d,e⟩ i
    fin_cases i <;> assumption
  rw [allRows,four]
  rw [ForestBranchRow.mem,ForestBranchRow.mem,ForestBranchRow.mem,ForestBranchRow.mem]
  simp only [start,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,ForestRectEnergy.boxes,ForestRectEnergy.pairs,
    ForestRectStrip.allowed,mem_filter,add_zero,add_assoc]
  constructor
  · rintro ⟨⟨a,A⟩,⟨b,B⟩,⟨d,D⟩,e,E⟩
    exact ⟨⟨⟨a,by omega⟩,b,by omega⟩,⟨d,by omega⟩,e,by omega⟩
  · rintro ⟨⟨⟨a,A⟩,b,B⟩,⟨d,D⟩,e,E⟩
    exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,⟨d,by omega⟩,e,by omega⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchFrame.allRows, #[`Finset.mem_filter]),
      (`ForestBranchFrame.descend, #[`ForestBranchRow.step,`ForestBranchFrame.allRows]),
      (`ForestBranchFrame.count, #[`ForestBranchFrame.descend,`ForestBranchSplit.split]),
      (`ForestBranchFrame.init, #[`ForestBranchFrame.allRows,`ForestBranchRow.mem])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchFrame

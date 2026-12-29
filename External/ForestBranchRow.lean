import ForestBranchDigit

namespace ForestBranchRow
open ForestBranchDigit ForestRectSpectrum Finset

structure Row where
  p : ℕ
  off : ℤ
  cap : ℤ
deriving DecidableEq

def values (t : ℕ) (r : Row) : Finset ℤ :=
  (((spec t r.p).image fun v => v-r.off).filter fun v => v≤r.cap)

def nextRow (t : ℕ) (b : ℤ) (r : Row) : Row :=
  let w := b+r.off
  ⟨left t r.p w,(w-cost r.p w)/2,(r.cap-b)/2⟩

theorem mem (t : ℕ) (r : Row) (v : ℤ) :
    v∈values t r ↔ v+r.off∈spec t r.p ∧ v≤r.cap := by
  constructor
  · intro h
    obtain ⟨m,C⟩ := mem_filter.mp h
    obtain ⟨w,H,E⟩ := mem_image.mp m
    rwa [show v+r.off=w by omega,and_iff_left C]
  · rintro ⟨H,C⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,H,by omega⟩,C⟩

theorem step (t : ℕ) (r : Row) (b u : ℤ) :
    2*u+b∈values (t+1) r ↔ u∈values t (nextRow t b r) := by
  rw [mem,mem,add_assoc,ForestBranchDigit.digit]
  unfold nextRow
  dsimp only
  exact and_congr_right fun _ => by omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchRow.mem, #[`Finset.mem_image,`Finset.mem_filter]),
      (`ForestBranchRow.step, #[`ForestBranchDigit.digit,`ForestBranchRow.mem])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchRow

import ForestTwinCap

namespace ForestTwinHits
open Finset ForestTwinCells ForestTwinShift

def hits (x y k s l a : ℕ) :=
  (Finset.range (2^a)).filter fun q => 3^k*q%2^s∈cells x y s l

theorem bound {x y k s l a : ℕ} {C:Finset ℕ} {Q:ℕ→ℕ}
    (I:Set.InjOn Q C) (H:∀ b∈C,Q b<2^a)
    (M:∀ b∈C,Meet (x+3^k*Q b) (y+3^k*Q b) s l) :
    C.card ≤ (hits x y k s l a).card ∧
    (hits x y k s l a).card≤(cells x y s l).card*2^(a-s) := by
  constructor
  · apply card_le_card_of_injOn Q _ I
    exact fun b B => mem_filter.mpr ⟨mem_range.mpr (H b B),
      (ForestTwinCells.mem x y (3^k*Q b) s l).mpr (M b B)⟩
  · exact ForestTwinCap.cap (Q:=id) (k:=k) (fun _ _ _ _ e => e)
      (fun b B => mem_range.mp (mem_filter.mp B).1)
      (fun b B => (ForestTwinCells.mem x y (3^k*b) s l).mp (mem_filter.mp B).2)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinHits.bound, #[`ForestTwinCells.mem,`ForestTwinCap.cap,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinHits

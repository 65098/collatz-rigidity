import ForestBandTail
import ForestBandNear

namespace ForestBandLate
open Clock24 CrossScale ForestGateFamily ForestOddTight IslandPortRatioRelayTop ForestBandTail Finset

theorem late {n x y u : ℕ} (h : 2^128≤n) (X : x≤2^top n) (Y : y≤2^top n)
    (U : u≤5*height n) (P : odds x u=odds y u)
    (L : ∀ i<u,2^gate n<run x i) (R : ∀ i<u,2^gate n<run y i)
    (D : 2^(height n/3-44*height n/1000000)≤Nat.dist x y)
    (S : ∀ i≤u,run x i∉Bad n ∧ run y i∉Bad n) :
    ∀ t≤u,run x t=run y t → u≤t+height n/50 := by
  intro t T E
  obtain ⟨i,I,b⟩ := ForestBandNear.near h X Y T U E P L R D
  by_contra! g
  have bad {z : ℕ} (a : ∀ j<u,2^gate n<run z j)
      (l : run z i≤2^(gate n+45*height n/1000000)) : run z i∈Bad n := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),?_⟩
    intro j J
    rw [←shifted]
    exact a _ (by omega)
  obtain ⟨s,v⟩ := S i (I.le.trans T)
  exact b.elim (fun l => s (bad L l)) (fun l => v (bad R l))

open Lean in
run_cmd do
  let n := `ForestBandLate.late
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestBandNear.near,`ForestBandTail.Bad,``shifted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestBandLate

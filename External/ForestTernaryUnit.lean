import ForestTernaryMod

namespace ForestTernaryUnit
open GuardDualTable Classical GuardDualSlope Finset ForestGridResult IslandPortRatioDirectPack
open IslandPortRatioRelayDrop IslandPortRatioRelayMatch IslandPortRatioRelayRead

theorem unit {n b i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}
    (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U) (l : stop n≤b)
    (u : b≤IslandPortRatioRelayTop.top n) (I : i∈U) (j : Fin (n+1)) (d : Bool) :
    mark b (D i) j d%3≠0 := by
  obtain ⟨m,big,g⟩ := ForestTreeCells.full h l u I
  obtain ⟨k,K,ne⟩ := exists_mem_ne (lt_of_le_of_lt (Nat.two_pow_pos _) big) i
  have v := mem_range.mp (s I)
  have w := mem_range.mp (s (mem_filter.mp K).1)
  have diff : out (D i) j d ≠ out (D k) j d := by
    intro e
    apply p.2 i v k w ne.symm j d j d
    rw [e]
    unfold StripFuzzySpan.Around
    omega
  obtain ⟨t,_,z,_,L⟩ := g j d
  have f := (L i m).1
  have q := ForestTernaryMod.primitive diff (f.1.trans (L k K).1.1.symm)
  obtain ⟨_,_,_,P,_⟩ := follow a (r i v j d).1
    (StripPoolFour.inside a (p.1 i v).1 j d) (r i v j d).2 u l
  have eq : mark b (D i) j d = z := (read_eq P).symm.trans (read_eq f)
  rw [eq,←f.1]
  exact q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTernaryUnit.unit, #[`ForestTreeCells.full,`ForestTernaryMod.primitive,
        `IslandPortRatioRelayRead.follow,`IslandPortRatioRelayRead.read_eq])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTernaryUnit

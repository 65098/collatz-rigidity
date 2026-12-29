import ForestMixedPrice

namespace ForestMixedInj
open ForestGateFamily GuardDualTable Finset ForestMixedPrice ForestTernarySync
open IslandPortRatioRelayDrop IslandPortRatioRelayMatch IslandPortRatioDirectPack
variable {n b c i : ℕ} {D : ℕ → Data n}

theorem bounds {U : Finset ℕ} (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (I : i∈U) (j : Fin (n+1)) (d : Bool) :
    2^(b-1)≤mark b (D i) j d ∧ mark b (D i) j d≤2^b := by
  have w := mem_range.mp (s I)
  have sh := StripPoolFour.inside a (p.1 i w).1 j d
  obtain ⟨t,_,_,L,_⟩ := IslandPortRatioRelayRead.follow a (r i w j d).1 sh (r i w j d).2 u l
  have z := IslandPortRatioRelayChain.entry sh (by unfold IslandPortRatioRelayTop.top at u;omega : b≤height n)
    (by unfold stop at l;omega) (t:=t) (by rw [L.1];exact L)
  rw [L.1] at z
  exact mem_Icc.mp z

theorem inj {r : ℕ} {S : Finset ℕ} (a : 2^128≤n)
    (gap : b+35*height n/1000000≤c) (u : c≤IslandPortRatioRelayTop.top n)
    (v : r≤c-b) (layer : Layer D S i b c) (j : Fin (n+1)) (d : Bool)
    (lo : 2^(b-1)≤mark b (D i) j d) (hi : ∀ x∈S,mark c (D x) j d≤2^c) :
    Set.InjOn (fun x => mark c (D x) j d % (2^r*3^depth n b c r)) S := by
  obtain ⟨t,T,q,h,f⟩ := layer j d
  have near (x) (X : x∈S) (y) (Y : y∈S) :=
    ForestTernaryStep.close (by omega : b≤c) lo (h x X).1 (h y Y).1
      ((h x X).2.trans (h y Y).2.symm) T (hi y Y)
  intro x X y Y eq
  by_contra ne
  have diff : mark c (D x) j d ≠ mark c (D y) j d := fun e =>
    ne (f X Y (congrArg (fun z => z%3^exponent n b c) e))
  exact ForestTernaryMod.separate diff (near y Y x X) (near x X y Y)
    (ForestMixedPrice.width a gap u v _ rfl) eq

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedInj.bounds, #[`IslandPortRatioRelayChain.entry,`IslandPortRatioRelayRead.follow]),
      (`ForestMixedInj.inj, #[`ForestTernaryMod.separate,`ForestTernaryStep.close,
        `ForestMixedPrice.width,`ForestTernarySync.Layer])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMixedInj

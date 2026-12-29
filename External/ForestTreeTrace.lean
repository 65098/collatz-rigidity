import ForestTreeList
namespace ForestTreeTrace
open ForestGateFamily GuardDualTable GuardLinkFlowReal FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack IslandPortRatioRelayRead IslandPortRatioRelayDrop ForestTreeCells

variable {n b i k : ℕ} {D : ℕ → Data n}

private theorem tail {x y z t : ℕ} (L : Landing (2^b) x z t)
    (R : Landing (2^b) y z t) (e : odds x t=odds y t) :
    ∀ w≥t,run x w=run y w ∧ odds x w=odds y w := by
  intro w hw
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [shifted,shifted,ChargeLanding.splitOdds,ChargeLanding.splitOdds,L.1,R.1,e]
  exact ⟨rfl,rfl⟩

theorem trace (h : same D b i k) (j : Fin (n+1)) (d : Bool) :
    ∃ t,∀ u≥t,run (out (D i) j d) u=run (out (D k) j d) u ∧
      odds (out (D i) j d) u=odds (out (D k) j d) u := by
  obtain ⟨t,z,L,R,e⟩ := h j d
  exact ⟨t,tail L R e⟩

theorem bounded (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (I : i<sizeN n) (_K : k<sizeN n) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (h : same D b i k) (j : Fin (n+1)) (d : Bool) :
    ∃ t≤5*height n,∀ w≥t,run (out (D i) j d) w=run (out (D k) j d) w ∧
      odds (out (D i) j d) w=odds (out (D k) j d) w := by
  obtain ⟨t,z,L,R,e⟩ := h j d
  obtain ⟨_,_,B,G,_⟩ := follow a (r i I j d).1
    (StripPoolFour.inside a (p.1 i I).1 j d) (r i I j d).2 u l
  exact ⟨t,(ForestTreeKey.unique L G).1.le.trans B,tail L R e⟩

theorem lower (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (I : i<sizeN n) (_K : k<sizeN n) (_l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (h : same D b i k) {c : ℕ} (s : stop n≤c) (v : c≤b) : same D c i k := by
  intro j d
  obtain ⟨_,_,_,L,_⟩ := follow a (r i I j d).1
    (StripPoolFour.inside a (p.1 i I).1 j d) (r i I j d).2 (v.trans u) s
  exact ForestTreeKey.lower v (h j d) L

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeTrace.trace, #[``tail]),
      (`ForestTreeTrace.bounded, #[`ForestTreeKey.unique,`IslandPortRatioRelayRead.follow]),
      (`ForestTreeTrace.lower, #[`ForestTreeKey.lower,`IslandPortRatioRelayRead.follow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeTrace

import ForestGridUpper
import StripRelayDeadline

namespace ForestGridEarly
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset CrossScale
open IslandPortRatioDirectPack IslandPortRatioRelayDrop

theorem bound {n b y : ℕ} (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    {S : Finset ℕ} (s : S⊆range (sizeN n)) (l : stop n≤b)
    (u : b≤IslandPortRatioRelayTop.top n) (v : b+6*StripRelayPace.step n≤height n)
    (h : ∀ i∈S,∃ j c t,20754*(t+6*StripRelayPace.step n)≤100000*(height n-b) ∧
      run (out (D i) j c) t=y) :
    S.card≤2^(995001*height n/1000000-b) := by
  apply ForestGridUpper.bound (y:=IslandPortRatioRelayRead.read b y) a p r s l u
  intro i I
  obtain ⟨j,c,t,H,e⟩ := h i I
  have sub := mem_range.mp (s I)
  have inside := StripPoolFour.inside a (p.1 i sub).1 j c
  obtain ⟨f,g⟩ := r i sub j c
  obtain ⟨m,_,_,L,_⟩ := IslandPortRatioRelayRead.follow a f inside g u l
  have w := (StripRelayDeadline.range a inside g l (by omega) (t:=m)
    (by rw [L.1]; exact L)).1
  refine ⟨j,c,?_⟩
  rw [←e]
  exact (IslandPortRatioRelayMatch.suffix L (show t≤m by omega)).symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridEarly.bound, #[`ForestGridUpper.bound,`IslandPortRatioRelayRead.follow,
        `StripRelayDeadline.range,`IslandPortRatioRelayMatch.suffix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridEarly

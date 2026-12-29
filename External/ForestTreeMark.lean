import ForestTreeKey
namespace ForestTreeMark
open GuardDualTable GuardLinkFlowReal IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioRelayRead IslandPortRatioRelayMatch

theorem equal {n b i k : ℕ} {D : ℕ → Data n} (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (I : i<sizeN n) (K : k<sizeN n) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (j : Fin (n+1)) (d : Bool)
    (h : ForestTreeKey.Same b (out (D i) j d) (out (D k) j d)) :
    mark b (D i) j d=mark b (D k) j d := by
  obtain ⟨t,z,L,R,_⟩ := h
  have eq (m : ℕ) (M : m<sizeN n) :
      IslandPortRatioRelayRead.read b (out (D m) j d)=mark b (D m) j d := by
    obtain ⟨_,_,_,g,_⟩ := follow a (r m M j d).1
      (StripPoolFour.inside a (p.1 m M).1 j d) (r m M j d).2 u l
    exact read_eq g
  rw [←eq i I,←eq k K,read_eq L,read_eq R]

open Lean in
run_cmd do
  let n := `ForestTreeMark.equal
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioRelayRead.follow,`IslandPortRatioRelayRead.read_eq,`StripPoolFour.inside] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTreeMark

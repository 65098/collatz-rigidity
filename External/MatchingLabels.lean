import DisjointMatching
import IslandPortUnique

namespace MatchingLabels
open IslandPortUnique GuardClockThin GuardClockReuse ScaleMatching

theorem label {h y z : ℕ} (f : Fits h (h/2)) (s : StripClock.span h ≤ (h/2)/7)
    (g : ThinEdge h (h/2) y z) :
    ∃! p : ℤ × ℤ, Label (h/2) y z p.1 p.2 := by
  obtain ⟨x,_,a,⟨i,u,e⟩,⟨j,v,t⟩,_⟩ := g
  have l := IslandPortUnique.witness f s a.1.1.1
    (fun w => a.2 (.inl w)) (fun w => a.2 (.inr w)) u v e t
  refine ⟨(_, _),l,fun p q => ?_⟩
  exact Prod.ext (IslandPortUnique.unique q l).1 (IslandPortUnique.unique q l).2

open GateTest GuardClockBands GuardClockMeshCut StripMesh ScaleFloor GuardClockSix Filter

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      (∀ h∈S, ∃ M : Finset (ℕ × ℕ), Matching h (h/2) M ∧ b h < charge h (h/2) M.card ∧
        ∀ e ∈ M, ∃! p : ℤ × ℤ, Label (h/2) e.1 e.2 p.1 p.2) ∧
      ∀ h∈S, ∀ j∈S, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,f⟩ := DisjointMatching.forced bad
  obtain ⟨H,r⟩ := eventually_atTop.mp IslandPortUnique.halfReady
  refine ⟨δ,p,fun b l s => ?_⟩
  obtain ⟨K,g⟩ := f b l s
  refine ⟨K+H,fun k a e => ?_⟩
  obtain ⟨S,u,v,w,t,z⟩ := g k (by omega) e
  refine ⟨S,u,v,w,?_,z⟩
  intro h m
  obtain ⟨q,_,M,o,d⟩ := t h m
  have j := (Finset.mem_Ico.mp (u m)).1
  exact ⟨M,o,d,fun x y => label q (r h (by omega)).2 (o.1 x y)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MatchingLabels.label, #[`IslandPortUnique.witness, `IslandPortUnique.unique,
        `GuardClockThin.ThinEdge, `IslandPortUnique.Label]),
      (`MatchingLabels.forced, #[`DisjointMatching.forced, `IslandPortUnique.halfReady,
        `MatchingLabels.label, `ScaleMatching.Matching, `GuardClockSix.Used])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MatchingLabels

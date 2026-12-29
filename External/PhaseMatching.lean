import MatchingClass
import PhasePalette
import DisjointMatching

namespace PhaseMatching
open ScaleMatching StripTiles GuardClockSix ScaleFloor StripClock
open GateTest StripMesh GuardClockBands GuardClockMeshCut

def count (h : ℕ) := 8*(2*span h+1)

def Single (h : ℕ) (S : Finset (ℕ × ℕ)) :=
  Matching h (h/2) S ∧ ∃ u v, ∀ e ∈ S, Exact h (h/2) e.1 e.2 u v

theorem extract {h : ℕ} {M : Finset (ℕ × ℕ)} (l : 2^128≤h)
    (m : Matching h (h/2) M) (p : M.Nonempty) :
    ∃ S ⊆ M, Single h S ∧ M.card ≤ count h * S.card := by
  classical
  have labels (e : ℕ × ℕ) : ∃ a : ℤ × ℤ,
      e ∈ M → Exact h (h/2) e.1 e.2 a.1 a.2 := by
    by_cases t : e ∈ M
    · obtain ⟨u,v,w⟩ := labeled (m.1 e t)
      exact ⟨(u,v),fun _ => w⟩
    exact ⟨(0,0),fun q => (t q).elim⟩
  choose a f using labels
  obtain ⟨S,t,r,c,e,g,w⟩ := MatchingClass.extract m p (fun x => PhasePalette.code h (a x))
  refine ⟨S,t,⟨r,(a e).1,(a e).2,?_⟩,c⟩
  intro x u
  have b := f x (t u)
  have eq : a x = a e := PhasePalette.injective l b (f e (t g)) (w x u)
  rw [eq] at b
  exact b

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0≤b h) → Summable b →
    ∃ K : ℕ, ∀ k≥K, Good k → ∃ T : Finset ℕ, T⊆zone k ∧
      δ≤costOf T ∧ δ*k.sqrt≤T.card ∧
      (∀ h∈T, ∃ S : Finset (ℕ × ℕ), Single h S ∧
        b h < charge h (h/2) (count h*S.card)) ∧
      ∀ h∈T, ∀ j∈T, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,f⟩ := DisjointMatching.forced bad
  refine ⟨δ,p,fun b l s => ?_⟩
  obtain ⟨K,g⟩ := f b l s
  refine ⟨max K (2^128),fun k a e => ?_⟩
  obtain ⟨T,u,v,w,t,z⟩ := g k (le_of_max_le_left a) e
  refine ⟨T,u,v,w,?_,z⟩
  intro h m
  obtain ⟨_,_,M,q,d⟩ := t h m
  have j := (Finset.mem_Ico.mp (u m)).1
  have ne : M.Nonempty := by
    by_contra! r
    simp [r,charge] at d
    exact (l h).not_gt d
  obtain ⟨S,_,r,o⟩ := extract (by omega) q ne
  refine ⟨S,r,d.trans_le ?_⟩
  unfold charge
  gcongr

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PhaseMatching.extract, #[`MatchingClass.extract, `StripTiles.labeled, `PhasePalette.injective]),
      (`PhaseMatching.forced, #[`PhaseMatching.extract, `DisjointMatching.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PhaseMatching

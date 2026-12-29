import ForestFanWords
import StripLooseRect
namespace ForestFanClosed
open GuardDualTable GuardLinkFan GuardLinkCrowd GuardLinkSuffix IslandPortRatioFour
open StripLooseRect StripLooseClosed ForestFanWords Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}

theorem chooseTables (w : Box F j r k L R) (x : z∈L) :
    ∃ D : ℕ → Port n, ∀ v∈R, Closed (D v).S (D v).D ∧ Chosen F j r k L R z v (D v) := by
  letI : Nonempty (Port n) := ⟨⟨∅,fun _ => F,0,0,0,0⟩⟩
  have pick (v) (t : v∈R) : ∃ P : Port n, Closed P.S P.D ∧ Chosen F j r k L R z v P := by
    obtain ⟨S,E,g,i,s,a,b,c,h,m,l,q,e,f,p⟩ := sameCells w x t
    exact ⟨⟨S,E,i,a,b,c⟩,g,g.1.1,s,⟨StripTriGraph.ok (ForestLateTable.source g.1.1.1.1.1 s),
      h,m,l,q,e.symm ▸ x,f.symm ▸ t⟩,e,f,legacy p⟩
  choose! D p using pick
  exact ⟨D,p⟩

theorem gain (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j) (d : Ok F)
    (w : Box F j r k L R) (x : z∈L) :
    ∃ D : ℕ → Port n, (∀ v∈R, Closed (D v).S (D v).D ∧ Chosen F j r k L R z v (D v)) ∧
      ∀ q, R.card*(N n-1) ≤ q*(mids R D).card+R.card*(rich R D q).card ∧
      ∀ y∈rich R D q, y≠F.z r ∧ ∃ V⊆R, q<V.card ∧ ∃ i : ℕ → ℕ,
        (∀ v∈V, i v∈(D v).S ∧ i v≠(D v).i ∧ mid (D v) (i v)=y ∧
          StripLooseConflict.Clear ((D v).D (i v))) ∧
        ∀ u≤cut n, V.card ≤ (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card *
          ((V.image fun v => suffix u (D v) (i v)).card * 2) := by
  obtain ⟨D,h⟩ := chooseTables w x
  have g := fun v t => (h v t).2
  refine ⟨D,h,fun q => ⟨GuardLinkCrowd.mass g q,?_⟩⟩
  intro y m
  obtain ⟨ne,V,s,t,_,p⟩ := GuardLinkCrowd.common a b d g m
  choose! i e using p
  exact ⟨ne,V,s,t,i,fun v r => ⟨(e v r).1,(e v r).2.1,(e v r).2.2.1,
    (h v (s r)).1.1.2 _ (e v r).1⟩,fun _ c => ForestFanWords.bound a l b c
    (fun v r => g v (s r)) (y:=y) (fun v r => ⟨(e v r).1,(e v r).2.2.1⟩)⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFanClosed.chooseTables, #[`StripLooseRect.sameCells, `StripLooseRect.legacy,
        `StripLooseClosed.Closed, `GuardLinkFan.Chosen]),
      (`ForestFanClosed.gain, #[`ForestFanClosed.chooseTables, `GuardLinkCrowd.mass,
        `GuardLinkCrowd.common, `ForestFanWords.bound, `StripLooseConflict.Clear])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFanClosed

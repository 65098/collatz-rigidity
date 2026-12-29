import TreeSlab
import TreeCut
import BandBranch

namespace BandLate
open GuardBloomWindow GuardBloomRate GuardSourceGrid StripInterval StripScale
open GuardBloomBands BandClean GuardSourceTower
open Filter GateTest Clock24 CrossScale

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (E : ℕ → Finset ℕ)
    (paid : Summable (mass E)) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ width h=k ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈rows (clean E (edge (k+1))) k (k+1) h) ∧
      (∀ t∈T, ∀ u∈T, ∀ m k, run (r+2^i*t) m ≠ run (r+2^i*u+1) k) := by
  classical
  filter_upwards [BandClean.every bad E paid,eventually_ge_atTop (2^6144)] with k v a
  obtain ⟨h,b,c,v⟩ := v
  have z := a.trans ((grow.id_le k).trans b)
  have hp : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le z
    omega : h≠0)).mpr z
  let S := rows (clean E (edge (k+1))) k (k+1) h
  have sub : S⊆SafeSources.pool h := fun _ e =>
    (Finset.mem_filter.mp (BandBranch.inside e).2).1
  obtain ⟨i,g,r,x,X,f,p⟩ := TreeSlab.select hp S sub v
  obtain ⟨T,u,q⟩ := TreeCut.retain hp f _ (Finset.filter_subset _ _) p
  have s : ∀ t∈T, r+2^i*t∈S := fun _ e => (Finset.mem_filter.mp (u e)).2
  refine ⟨h,b,c,atBand b c,i,g,r,x,X,T,f,q,s,?_⟩
  have color (t) (e : t∈T) : Converges (r+2^i*t) ∧ ¬Converges (r+2^i*t+1) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (sub (s t e))).1).2.1.1.2
  intro t e j d m l
  apply StripIntercept.never
  exact fun eq => (color j d).2 (eq.mp (color t e).1)

open Lean in
run_cmd do
  let n := `BandLate.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`BandClean.every, `TreeSlab.select, `TreeCut.retain, `StripIntercept.never] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end BandLate

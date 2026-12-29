import TreeSlab
import TreeCut
import GuardBloomGrid

namespace TreeLate
open GuardBloomWindow GuardBloomRate GuardSourceGrid StripInterval StripScale
open Filter GateTest Clock24 CrossScale

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ H, h<H ∧ M H≤2*(M h+reserve+1)+1 ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈rows (clip H) (level H) (level H+1) h) ∧
      (∀ t∈T, ∀ u∈T, ∀ m k, run (r+2^i*t) m ≠ run (r+2^i*u+1) k) := by
  classical
  apply frequently_atTop.2
  intro N
  obtain ⟨h,H,l,b,c,v⟩ := GuardBloomRate.window bad (max N (2^6144))
  obtain ⟨a,z⟩ := max_le_iff.mp l
  have hp : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le z
    omega : h≠0)).mpr z
  let S := rows (clip H) (level H) (level H+1) h
  have sub : S⊆SafeSources.pool h := fun _ e =>
    (Finset.mem_filter.mp (GuardBloomGrid.inside e).2).1
  obtain ⟨i,g,r,x,X,f,p⟩ := TreeSlab.select hp S sub v
  obtain ⟨T,u,q⟩ := TreeCut.retain hp f _ (Finset.filter_subset _ _) p
  have s : ∀ t∈T, r+2^i*t∈S := fun _ e => (Finset.mem_filter.mp (u e)).2
  refine ⟨h,a,H,b,c,i,g,r,x,X,T,f,q,s,?_⟩
  have color (t) (e : t∈T) : Converges (r+2^i*t) ∧ ¬Converges (r+2^i*t+1) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (sub (s t e))).1).2.1.1.2
  intro t e j d m k
  apply StripIntercept.never
  exact fun eq => (color j d).2 (eq.mp (color t e).1)

open Lean in
run_cmd do
  let n := `TreeLate.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`GuardBloomRate.window, `TreeSlab.select, `TreeCut.retain, `StripIntercept.never] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end TreeLate

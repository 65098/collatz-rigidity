import BandLate
import StripParents

namespace BandAvoid
open StripParents
open GuardBloomWindow GuardBloomRate GuardSourceGrid StripInterval StripScale
open GuardBloomBands BandClean GuardSourceTower
open Filter GateTest Clock24 CrossScale

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ width h=k ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧
      (∀ t∈T, r+2^i*t∈rows (clean marks (edge (k+1))) k (k+1) h) ∧
      (∀ t∈T, ∀ u∈T, ∀ m k, run (r+2^i*t) m ≠ run (r+2^i*u+1) k) ∧
      (∀ t∈T, ∀ u∈T, ∀ a b m l, m≤cut h (size h g) → l≤cut h (size h g) →
        run (r+2^i*t+2^(h+1)*a) m ≠ run (r+2^i*u+1+2^(h+1)*b) l) := by
  filter_upwards [BandLate.forced bad marks StripParents.paid] with k p
  obtain ⟨h,s,e,w,i,g,r,x,X,T,f,q,v,c⟩ := p
  refine ⟨h,s,e,w,i,g,r,x,X,T,f,q,v,c,?_⟩
  obtain ⟨_,_,box,_,_,_,n,j,_⟩ := f
  have fresh (t) (a : t∈T) : r+2^i*t∉marks h :=
    (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ (v t a))).2
  intro t ht u hu a b m l hm hl
  have lt := (StripInterval.normal (q.1 ht)).1
  have lu := (StripInterval.normal (q.1 hu)).1
  exact StripParents.avoid n (by omega) lt lu
    (by rw [pow_succ']; exact (box t lt).2)
    (by rw [pow_succ']; exact (box u lu).2)
    (fresh t ht) (fresh u hu) hm hl (c t ht u hu m l)

open Lean in
run_cmd do
  let n := `BandAvoid.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`BandLate.forced, `StripParents.avoid, `StripParents.paid, `StripInterval.normal, `GuardSourceGrid.sub] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end BandAvoid

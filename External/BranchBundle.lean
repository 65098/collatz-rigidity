import BranchLift
import BranchPath
import FinalGoal

namespace BranchBundle
open Classical SourceBranch IslandRestart IslandPortAverage Filter GateTest

def Common (D i r t j : ℕ) :=
  j ≤ i ∧ First D r j ∧ First D (r+2^i*t) j ∧
  err (r+2^i*t) D j = err r D j

def Bundle (h i r : ℕ) (T : Finset ℕ) :=
  r < 2^i ∧ 2^(h-i) < (h+1)^2*T.card ∧
  (∀ t∈T, 2^(h-i)≤t ∧ t<2*2^(h-i) ∧ Witness h r i t) ∧
  ∃ I J : ℕ → ℕ, ∀ D≤h/16, ∀ t∈T,
    Common D i r t (I D) ∧ Common D i (r+1) t (J D)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ r T, Bundle h (h/2) r T := by
  apply ((SourceBranch.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro h ⟨⟨x,m,g⟩,l⟩
  let i := h/2
  let r := x%2^i
  obtain ⟨T,q,c,b⟩ := g i (by unfold i; omega)
  obtain ⟨I,J,f⟩ := BranchPath.path l (Finset.mem_filter.mp m).2
  refine ⟨r,T,Nat.mod_lt _ (Nat.two_pow_pos i),c,b,I,J,?_⟩
  intro D u t _
  obtain ⟨p,v,a,d⟩ := f D u
  have e : r+2^i*(x/2^i)=x := Nat.mod_add_div _ _
  have w : r+1+2^i*(x/2^i)=x+1 := by omega
  have A := BranchLift.down (D:=D) r (x/2^i) (show I D ≤ i from a) (by rw [e]; exact p)
  have B := BranchLift.down (D:=D) (r+1) (x/2^i) (show J D ≤ i from d) (by rw [w]; exact v)
  exact ⟨⟨a,A,BranchLift.lift r t a A⟩,⟨d,B,BranchLift.lift (r+1) t d B⟩⟩

theorem sufficient (bound : ∀ᶠ h : ℕ in atTop, ∀ r T, ¬Bundle h (h/2) r T) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨h,⟨r,T,g⟩,e⟩ := ((forced ⟨x,p,n⟩).and_eventually bound).exists
  exact e r T g

open Lean in
run_cmd do
  for (n,deps) in #[
      (`BranchBundle.forced, #[`SourceBranch.forced, `BranchPath.path, `BranchLift.down, `BranchLift.lift]),
      (`BranchBundle.sufficient, #[`CollatzGoal.criterion, `BranchBundle.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end BranchBundle

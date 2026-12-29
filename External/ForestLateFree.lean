import ForestLateAutomatic
import ForestLateJoint

namespace ForestLateFree
open ForestGateFamily GuardDualTable ForestLateJoint ForestLateScale
open CrossScale (run)

variable {n : ℕ}

theorem budget (a : 2^128≤n) :
    height n/300 ≤ last n ∧ 96*height n/100 ≤ 2^(height n/300) ∧
    2^(96*height n/100)*(2*(2^cut n (height n/300)*2^(height n/300))) ≤ 2^(height n-1) := by
  obtain ⟨p,t,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have scale (k : ℕ) (l : 16≤k) : 300*(k+1)≤2^k := by
    induction k,l using Nat.le_induction with
    | base => decide
    | succ k l ih => rw [pow_succ]; omega
  refine ⟨by unfold last; omega, by have := scale (height n/300) (by omega); omega, ?_⟩
  rw [← pow_add,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold cut last
  omega

theorem distance {F : Data n} (a : 2^128≤n) (d : Ok F) (f : All F)
    {j l : Fin (n+1)} (h : F.h l+9≤F.h j)
    {t u : ℕ} (p : t≤96*height n/100) (q : u≤96*height n/100) :
    run (F.z j) t+2^(height n/300)<run (F.v l) u ∨
      run (F.v l) u+2^(height n/300)<run (F.z j) t := by
  obtain ⟨b,e,c⟩ := budget a
  exact ForestLateAutomatic.window F a d (f _ b) e c h p q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateFree.budget, #[`IslandPortGateNormal.shape, `ForestLateScale.cut]),
      (`ForestLateFree.distance, #[`ForestLateAutomatic.window, `ForestLateFree.budget, `ForestLateJoint.All])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLateFree

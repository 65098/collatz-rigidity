import ForestPairUnique
import ForestPairShell

namespace ForestPairFirst
open Clock24 CrossScale FloorVisits ForestGateFamily ForestOddTight

theorem first {n u p z w x y d : ℕ} (T:u≤5*height n) (X:Landing (2^gate n) x z u)
    (Y:Landing (2^gate n) y w u) (E:odds x u=p) (F:odds y u=p)
    (D:height n/3≤d) (U:d<u) (P:x%2^d=y%2^d) (N:run x d%2≠run y d%2) :
    ForestPairResult.Fits (u-d) p (p-odds x d) 1 z w := by
  have _bounds := And.intro T D
  have b := ForestPairBudget.budget (C:={x}) (i:=x) (f:=fun _ => y) (k:=odds x d)
    (a:=gate n) (z:=z) (w:=w) (p:=p) (by simp) U
    (by intro j J; simp at J; subst j; rfl)
    (by intro j J; simp at J; subst j; exact ⟨X,E,rfl⟩)
    (by intro j J; simp at J; subst j; exact ⟨Y,F,P,N⟩)
  exact ⟨_,b.2.1,by simpa using b.2.2.2,ForestPairMod.residue P rfl U.le b.1⟩

theorem late {x y u p : ℕ} (P:x%2^u=y%2^u) (E:odds x u=p) :
    run x u%3^p=run y u%3^p := by
  have step (a : ℕ) : run a u%3^(odds a u)=run (a%2^u) u%3^(odds a u) := by
    have h := DeepFork.shadow (a%2^u) (a/2^u) u
    rw [Nat.mod_add_div] at h
    rw [h.2,h.1,Nat.add_mul_mod_self_left]
  have q := step x
  have r := step y
  rw [E,P] at q
  rw [←(ForestMixedPrefix.prefix P u le_rfl).1,E] at r
  exact q.trans r.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairFirst.first, #[`ForestPairBudget.budget,`ForestPairMod.residue]),
      (`ForestPairFirst.late, #[`DeepFork.shadow,`ForestMixedPrefix.prefix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairFirst

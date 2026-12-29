import SourceBranch
import IslandPortAverage
import StripSpan

namespace BranchPath
open IslandLadderLog IslandRestart

theorem one {h x : ℕ} (l : 2^128 ≤ h) (g : ¬badAt h x) :
    ∃ I : ℕ → ℕ, ∀ D ≤ h/16, First D x (I D) ∧ I D ≤ h/2 := by
  have s := StripSpan.small l
  have p : 0 < step h := by unfold step; positivity
  obtain ⟨I,a,_⟩ := IslandPortAverage.paths (M:=h/16) g p (by omega)
  let n := (h/16)/step h + 1
  have lo : h/16 ≤ n*step h := by
    have := Nat.mod_add_div (h/16) (step h)
    have := Nat.mod_lt (h/16) p
    unfold n
    rw [Nat.succ_mul, mul_comm ((h/16)/step h)]
    omega
  have hi : n*step h ≤ h/16 + step h := by
    unfold n
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  obtain ⟨t,f,b,_⟩ := IslandLadder.ladder g n (by omega)
  refine ⟨I,fun D u => ⟨a D u,?_⟩⟩
  exact (StripClock.first_le (a D u) f (u.trans lo)).trans (by omega)

theorem path {h x : ℕ} (l : 2^128 ≤ h) (g : StripClockCost.keep h x) :
    ∃ I J : ℕ → ℕ, ∀ D ≤ h/16, First D x (I D) ∧ First D (x+1) (J D) ∧
      I D ≤ h/2 ∧ J D ≤ h/2 := by
  obtain ⟨I,u⟩ := one (x:=x) l (fun e => g.1.2 (.inl e))
  obtain ⟨J,v⟩ := one (x:=x+1) l (fun e => g.1.2 (.inr e))
  exact ⟨I,J,fun D a => ⟨(u D a).1,(v D a).1,(u D a).2,(v D a).2⟩⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`BranchPath.one, #[`StripSpan.small, `IslandPortAverage.paths,
        `IslandLadder.ladder, `StripClock.first_le]),
      (`BranchPath.path, #[`BranchPath.one, `StripClockCost.keep])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end BranchPath

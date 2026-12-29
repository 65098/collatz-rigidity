import IslandClean
import IslandFilter
import GuardRunPrefix

namespace IslandJoint
open GateTest IslandRules GuardRunStack GuardRunPrefix

def base (h t : ℕ) := 2^h ≤ t ∧ Clean t

def joint (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  (((IslandFilter.keep base M Z h t ∧ Strong h t) ∧ Dense h 0 t) ∧
    Dense h 1 t) ∧ Dense h 2 t

theorem deep (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (joint M Z)) := by
  have source : ¬Summable (rate base) := by
    have e : rate base = fun h => (IslandWindow.block Clean h 1 : ℝ)/2^h := by
      funext h
      unfold rate IslandWindow.block base
      rw [pow_succ']
    rw [e]
    exact IslandClean.deep bad
  have a := IslandFilter.triple base (fun _ _ p => p.1) source M Z room
  have b := GuardRunStack.transfer _ (fun _ _ p => p.1.1.1.1) a
  have c := GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1) b 0
  have d := GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1.1) c 1
  exact GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1.1.1) d 2

theorem wide (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4))
    (R : ℕ → ℕ) (s : Summable (IslandEscape.activeRate R)) :
    ¬Summable (rate (fun h t => joint M Z h t ∧ IslandGap.Wide (R h) h t)) := by
  apply IslandFilter.wide _ _ (deep bad M Z room) R s
  intro h t p
  have q : base h t := p.1.1.1.1.1.1.1
  exact ⟨q.1,q.2.1⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandJoint.deep, #[`IslandClean.deep, `IslandFilter.triple, `GuardRunStack.transfer,
          `GuardRunPrefix.transfer]),
      (`IslandJoint.wide, #[`IslandJoint.deep, `IslandFilter.wide])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandJoint

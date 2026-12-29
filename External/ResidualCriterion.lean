import TenRemove
import EightCriterion

namespace ResidualCriterion
open GateTest EightSplit IslandPower GuardRunStack GuardArmFilter

def source (h t : ℕ) := 2^h ≤ t ∧ remaining t

theorem deep {a b : ℕ} (l : 4*b < a) (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (EightCriterion.rest a b M Z)) := by
  have e : rate source = restRate := by
    funext h
    unfold rate restRate IslandWindow.block source
    rw [pow_succ']
  have d : ¬Summable (rate source) := e.symm ▸ TenRemove.deep bad
  have w := IslandFilter.wide source (fun _ _ p => ⟨p.1,p.2.1.1⟩) d _ (ActiveJoin.paid l)
  have u := GuardArmFilter.transfer _ (fun _ _ p => p.1.1) w M Z room
  have f : Full (fun h t => source h t ∧ IslandGap.Wide (threshold a b h) h t) M Z =
      EightCriterion.rest a b M Z := by
    funext h t
    apply propext
    unfold Full EightCriterion.rest GuardArmJoint.Keep
      IslandJoint.joint IslandFilter.keep IslandJoint.base source remaining
    dsimp only
    tauto
  rwa [f] at u

theorem criterion {a b : ℕ} (l : 4*b < a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    (∀ x, 0 < x → Converges x) ↔ Summable (rate (EightCriterion.rest a b M Z)) := by
  refine ⟨fun all => ((EightCriterion.criterion l M Z room).mp all).2, ?_⟩
  intro s x p
  by_contra n
  exact deep l ⟨x,p,n⟩ M Z room s

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ResidualCriterion.deep, #[`TenRemove.deep, `ActiveJoin.paid,
        `IslandFilter.wide, `GuardArmFilter.transfer]),
      (`ResidualCriterion.criterion, #[`EightCriterion.criterion, `ResidualCriterion.deep])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ResidualCriterion

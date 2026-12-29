import EightSplit
import ActiveJoin

namespace EightCriterion
open GateTest GuardRunStack GuardArmJoint IslandPower PrimitiveRoots

private theorem emptyCount {P : ℕ → Prop} (e : ∀ t, P t → False) (n : ℕ) :
    tally P n = 0 := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih => rw [OddCharge.bill, ih]; simp [WordCover.bit, show ¬P n from e n]

theorem base {R M Z h t} (p : Keep R M Z h t) : 2^h ≤ t ∧ IslandRules.Clean t :=
  p.1.1.1.1.1.1.1.1.1

def rest (a b : ℕ) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  Keep (threshold a b) M Z h t ∧ t%256 ≠ 29

theorem criterion {a b : ℕ} (l : 4*b < a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    (∀ x, 0 < x → Converges x) ↔
      Summable EightSplit.pairRate ∧ Summable (rate (rest a b M Z)) := by
  constructor
  · intro all
    have p : EightSplit.pairRate = fun _ => 0 := by
      funext h
      unfold EightSplit.pairRate EightResidue.pairs
      rw [emptyCount (fun k v => v.2 (iff_of_true (all _ (by omega)) (all _ (by omega)))), Nat.cast_zero, zero_div]
    have q : rate (rest a b M Z) = fun _ => 0 := by
      funext h
      unfold rate
      have e : ∀ t, rest a b M Z h t → False := by
        intro t v
        have w := base v.1
        have pos := Nat.two_pow_pos h
        exact w.2.1.2 (iff_of_true (all _ (by omega)) (all _ (by omega)))
      rw [emptyCount e, Nat.cast_zero, zero_div]
    rw [p,q]
    exact ⟨summable_zero, summable_zero⟩
  · rintro ⟨p,q⟩ x hx
    by_contra n
    exact EightSplit.remove _ (fun _ _ w => base w)
      (ActiveJoin.genuine l ⟨x,hx,n⟩ M Z room) p q

open Lean in
run_cmd do
  let env ← getEnv
  for (n, deps) in #[
      (``emptyCount, #[]),
      (`EightCriterion.base, #[]),
      (`EightCriterion.criterion, #[``emptyCount, `EightCriterion.base,
        `EightSplit.remove, `ActiveJoin.genuine])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do
        throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end EightCriterion

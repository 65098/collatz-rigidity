import IslandClean
import GuardRunStack
import Proofs.EightResidue

namespace EightSplit
open GateTest IslandRules IslandWindow PrimitiveRoots WordCover EightResidue

def remaining (t : ℕ) := Clean t ∧ t%256 ≠ 29

noncomputable def pairRate (h : ℕ) : ℝ := (pairs h : ℝ)/2^h
noncomputable def restRate (h : ℕ) : ℝ := (block remaining h 1 : ℝ)/2^h

theorem split (h : ℕ) :
    block Clean (h+8) 1 = block remaining (h+8) 1 + pairs h := by
  rw [← EightResidue.equal]
  unfold block hits
  suffices aux : ∀ n,
      tally (fun t => 2^(h+8) ≤ t ∧ Clean t) n =
      tally (fun t => 2^(h+8) ≤ t ∧ remaining t) n +
      tally (fun t => 2^(h+8) ≤ t ∧ t%256=29 ∧ Clean t) n from aux _
  intro n
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OddCharge.bill,OddCharge.bill,OddCharge.bill,ih,add_add_add_comm]
    by_cases v : n%256=29 <;> simp [remaining,v] <;> simp [bit]

theorem balance (h : ℕ) :
    (block Clean (h+8) 1 : ℝ)/2^(h+8) = restRate (h+8) + pairRate h / 256 := by
  rw [split,Nat.cast_add,add_div]
  unfold restRate pairRate
  rw [div_div, pow_add]
  ring

theorem incompatible (bad : ∃ x, 0<x ∧ ¬Converges x)
    (p : Summable pairRate) (r : Summable restRate) : False := by
  apply IslandClean.deep bad
  apply (summable_nat_add_iff 8).mp
  exact (((summable_nat_add_iff 8).mpr r).add (p.div_const 256)).congr
    (fun h => (balance h).symm)

theorem rest (bad : ∃ x, 0<x ∧ ¬Converges x) (p : Summable pairRate) :
    ¬Summable restRate := fun r => incompatible bad p r

theorem progression (bad : ∃ x, 0<x ∧ ¬Converges x) (r : Summable restRate) :
    ¬Summable pairRate := fun p => incompatible bad p r

open GuardRunStack

theorem remove (P : ℕ → ℕ → Prop)
    (sub : ∀ h t, P h t → 2^h ≤ t ∧ Clean t) (d : ¬Summable (rate P))
    (p : Summable pairRate) : ¬Summable (rate (fun h t => P h t ∧ t%256 ≠ 29)) := by
  intro s
  apply d
  apply (summable_nat_add_iff 8).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity)
    _ ((p.div_const 256).add ((summable_nat_add_iff 8).mpr s))
  intro h
  let Q := fun t => 2^(h+8) ≤ t ∧ t%256 = 29 ∧ Clean t
  have e : (fun t => P (h+8) t ∧ ¬Q t) = (fun t => P (h+8) t ∧ t%256 ≠ 29) := by
    funext t
    apply propext
    exact ⟨fun a => ⟨a.1,fun v => a.2 ⟨(sub _ _ a.1).1,v,(sub _ _ a.1).2⟩⟩,
      fun a => ⟨a.1,fun v => a.2 v.2.1⟩⟩
  have c := GuardRunPack.split (P (h+8)) Q (2*2^(h+8))
  have eq : tally Q (2*2^(h+8)) = pairs h := by
    rw [← EightResidue.equal, ← pow_succ']
    rfl
  rw [e,eq] at c
  have u : pairRate h / 256 = (pairs h : ℝ)/2^(h+8) := by
    unfold pairRate
    rw [div_div,pow_add]
    ring
  unfold rate
  rw [u,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast c

open Lean in
run_cmd do
  for (n,deps) in #[
      (`EightSplit.split, #[`EightResidue.equal]),
      (`EightSplit.balance, #[`EightSplit.split]),
      (`EightSplit.incompatible, #[`IslandClean.deep, `EightSplit.balance]),
      (`EightSplit.rest, #[`EightSplit.incompatible]),
      (`EightSplit.progression, #[`EightSplit.incompatible]),
      (`EightSplit.remove, #[`GuardRunPack.split, `EightResidue.equal])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end EightSplit

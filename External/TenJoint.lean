import IslandTenDeep
import ActiveJoin

namespace TenJoint
open GateTest IslandPower GuardRunStack GuardArmFilter

def base (h t : ℕ) := 2^h ≤ t ∧ IslandTenDeep.P t

def selected (a b : ℕ) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) :=
  Full (fun h t => base h t ∧ IslandGap.Wide (threshold a b h) h t) M Z

theorem deep {a b : ℕ} (l : 4*b < a) (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (selected a b M Z)) := by
  have e : rate base = fun h => (IslandWindow.block IslandTenDeep.P h 1 : ℝ)/2^h := by
    funext h
    unfold rate base IslandWindow.block
    rw [pow_succ']
  have d : ¬Summable (rate base) := e.symm ▸ IslandTenDeep.deep bad
  have w := IslandFilter.wide base (fun _ _ p => ⟨p.1,p.2.1.1⟩) d _ (ActiveJoin.paid l)
  exact GuardArmFilter.transfer _ (fun _ _ p => p.1.1) w M Z room

theorem unpack {a b M Z h t} (p : selected a b M Z h t) :
    base h t ∧ IslandGap.Wide (threshold a b h) h t :=
  p.1.1.1.1.1.1.1.1

theorem criterion {a b : ℕ} (l : 4*b < a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    (∀ x, 0 < x → Converges x) ↔ Summable (rate (selected a b M Z)) := by
  constructor
  · intro all
    have e : rate (selected a b M Z) = fun _ => 0 := by
      funext h
      have no (t : ℕ) : ¬ selected a b M Z h t := by
        intro p
        have q := (unpack p).1
        have u := (Nat.two_pow_pos h).trans_le q.1
        exact q.2.1.1.2 (iff_of_true (all _ u) (all _ (by omega)))
      have zero (n : ℕ) : PrimitiveRoots.tally (selected a b M Z h) n = 0 := by
        unfold PrimitiveRoots.tally
        induction n with
        | zero => rfl
        | succ n ih => rw [OddCharge.bill,ih]; simp [WordCover.bit,no n]
      unfold rate
      rw [zero,Nat.cast_zero,zero_div]
    rw [e]
    exact summable_zero
  · intro s x p
    by_contra n
    exact deep l ⟨x,p,n⟩ M Z room s

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TenJoint.deep, #[`IslandTenDeep.deep, `IslandFilter.wide, `ActiveJoin.paid,
        `GuardArmFilter.transfer]),
      (`TenJoint.unpack, #[`TenJoint.selected]),
      (`TenJoint.criterion, #[`TenJoint.deep, `TenJoint.unpack])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TenJoint

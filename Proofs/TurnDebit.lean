import OrbitPower
import AdjacentLagBudget

namespace TurnDebit
open PrimitiveRoots WordCover OrbitPower AdjacentLagBudget AdjacentLagWindow

theorem interval (P : Nat → Prop) (b n : Nat) :
    tally (fun t => b ≤ t ∧ P t) (b+n) = cnt P b n := by
  induction n with
  | zero =>
    have z (k : Nat) (h : k ≤ b) : tally (fun t => b ≤ t ∧ P t) k = 0 := by
      induction k with
      | zero => rfl
      | succ i ih =>
        change tally _ i + bit (b ≤ i ∧ P i) = 0
        simp [ih (by omega), bit, show ¬ b ≤ i by omega]
    exact z b (Nat.le_refl _)
  | succ i ih =>
    rw [more]
    change tally _ (b+i) + bit (b ≤ b+i ∧ P (b+i)) = _
    simp [ih, Nat.le_add_right]

theorem shell_eq (M : Nat) : shell M = cnt Front M M := by
  unfold shell
  rw [Nat.two_mul]
  exact interval Front M M

theorem dyadic (m : Nat) : shell (2^m) = cnt Front (2^m) (2^m) :=
  shell_eq _

theorem residual (m D : Nat) (h : m ≤ D) :
    2*shell (2^m) + cnt (fun x => Lag x D) (2^m) (2^m) +
      cnt (Other D) (2^m) (2^m) ≤ tally (SummitResidue.Bad m) (2^m) := by
  rw [dyadic]
  exact AdjacentLagBudget.residual m D h

end TurnDebit

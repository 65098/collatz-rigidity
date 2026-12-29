import AdjacentSmall
import OrbitBirth
import Proofs.TurnDebit

namespace IslandGap
open PrimitiveRoots AdjacentSmall WordCover

def Wide (R m x : Nat) :=
  R < gap (2*x) (m+1) ∧ R < gap (2*x+1) (m+1)

theorem split (R m : Nat) (P : Nat → Prop)
    (h : ∀ x, P x → 2^m ≤ x ∧ OrbitBirth.Island x) :
    tally P (2*2^m) ≤ tally (fun x => P x ∧ Wide R m x) (2*2^m) +
      tally (active R (m+1)) (2^(m+1)) := by
  have bound := triple R m
  change AdjacentLagBudget.cnt (side R (m+1)) (2^m) (2^m) ≤ _ at bound
  rw [← TurnDebit.interval, ← Nat.two_mul] at bound
  apply Nat.le_trans _ (Nat.add_le_add_left bound _)
  suffices aux : ∀ n, tally P n ≤ tally (fun x => P x ∧ Wide R m x) n +
      tally (fun x => 2^m ≤ x ∧ side R (m+1) x) n from aux _
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have step : bit (P n) ≤ bit (P n ∧ Wide R m n) + bit (2^m ≤ n ∧ side R (m+1) n) := by
      by_cases p : P n
      · by_cases w : Wide R m n
        · simp [bit,p,w]
        have s : 2^m ≤ n ∧ side R (m+1) n := by
          refine ⟨(h n p).1,(h n p).2,?_⟩
          unfold Wide at w
          omega
        simp [bit,p,w,s]
      · simp [bit,p]
    have t := Nat.add_le_add ih step
    rw [Nat.add_add_add_comm] at t
    exact t

end IslandGap

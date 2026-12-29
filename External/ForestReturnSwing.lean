import ForestReturnRatio

namespace ForestReturnSwing
open ForestGateFamily Clock24 CrossScale FloorVisits ForestOddTight Finset

theorem step {a b : ℕ} (A : a%2=1) (B : b%2=0) : 3*a*T b ≤ b*T a := by
  have x : 2*T a=3*a+1 := by unfold T; split <;> omega
  have y : 2*T b=b := by unfold T; split <;> omega
  linarith only [Nat.mul_le_mul_left b x.ge,Nat.mul_le_mul_left (3*a) y.le,Nat.zero_le b]

theorem swing {n u x y z w j : ℕ} (h : 2^128≤n)
    (X : Landing (2^gate n) x z u) (Y : Landing (2^gate n) y w u)
    (J : j<u) (D : run x j%2≠run y j%2) :
    (3*run x j*run y (j+1) ≤ run y j*run x (j+1) ∨
      3*run y j*run x (j+1) ≤ run x j*run y (j+1)) := by
  have _ := And.intro h (And.intro X (And.intro Y J))
  simp only [run]
  by_cases a : run x j%2=1
  · exact Or.inl (step a (by omega))
  exact Or.inr (step (by omega) (by omega))

theorem count (x y u : ℕ) :
    ((range u).filter fun j=>run x j%2≠run y j%2).card + odds x u =
    2*((range u).filter fun j=>run x j%2=1 ∧ run y j%2=0).card + odds y u := by
  induction u with
  | zero => simp [odds]
  | succ u ih =>
    simp only [card_filter, sum_range_succ, odds] at ih ⊢
    split_ifs <;> omega

theorem balanced {x y u : ℕ} (Q : odds x u=odds y u) :
    ((range u).filter fun j=>run x j%2≠run y j%2).card =
    2*((range u).filter fun j=>run x j%2=1 ∧ run y j%2=0).card := by
  have e := count x y u
  rw [Q] at e
  exact Nat.add_right_cancel e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnSwing.step, #[`CrossScale.T]),
      (`ForestReturnSwing.swing, #[`ForestReturnSwing.step]),
      (`ForestReturnSwing.count, #[`Finset.card_filter,`Finset.sum_range_succ]),
      (`ForestReturnSwing.balanced, #[`ForestReturnSwing.count])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnSwing

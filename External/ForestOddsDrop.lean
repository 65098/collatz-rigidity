import ForestLotDigits
namespace ForestOddsDrop
open Clock24 CrossScale

theorem drop {B x : ℕ} (a : 1000000≤B) (s : x≤2^B) (q : 100*odds x B≤57*B) :
    ∃ t≤B,run x t≤2^(91*B/100) := by
  by_contra! h
  have big : B≤2^(91*B/100) := by
    have sq (n : ℕ) (b : 4≤n) : 2*n ≤ 2^n := by
      induction n,b using Nat.le_induction with
      | base => decide
      | succ n b ih => rw [pow_succ];omega
    exact le_trans (by omega : B≤2*(91*B/100)) (sq _ (by omega))
  have high : GuardDualFuture.High 1 x B := by
    intro i l
    rw [one_mul]
    exact big.trans (h i l.le).le
  have v := GuardDualFuture.loss (le_refl 1) high
  rw [one_mul] at v
  have u : run x B ≤ 2*3^odds x B := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos B)
    rw [mul_comm (2^B) (2*3^odds x B),mul_assoc]
    exact v.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ s))
  let k := odds x B / 41 + 1
  have T : 3^odds x B ≤ 2^(65*k) := by
    calc
      _ ≤ 3^(41*k) := Nat.pow_le_pow_right (by decide) (by unfold k;omega)
      _ ≤ _ := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) _
  apply (h B le_rfl).not_ge
  apply (u.trans (Nat.mul_le_mul_left 2 T)).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)

open Lean in
run_cmd do
  let n := `ForestOddsDrop.drop
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardDualFuture.loss,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddsDrop

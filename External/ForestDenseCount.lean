import GuardLinkCluster

namespace ForestDenseCount
open Finset

theorem many (R A Y : Finset ℕ) (T : ℕ → Finset ℕ) (N t : ℕ)
    (pos : 0<R.card) (a : A⊆R)
    (s : R.card≤A.card+2^t*(R.card/2^(t+2))) (u : Y.card≤2^t*N)
    (p : ∀ v∈A,T v⊆Y ∧ N≤(T v).card) :
    N ≤ 2*(Y.filter fun y => R.card/2^(t+2)<(A.filter fun v => y∈T v).card).card := by
  let q := R.card/2^(t+2)
  let d := fun y => (A.filter fun v => y∈T v).card
  let B := Y.filter fun y => q<d y
  have count : A.card*N ≤ Y.card*q + B.card*R.card := by
    calc
      A.card*N ≤ ∑ v∈A,(T v).card := by
        rw [←smul_eq_mul,←sum_const]
        exact sum_le_sum fun v h => (p v h).2
      _ = ∑ y∈Y,d y := by
        unfold d
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro v h
        rw [←card_filter,show (Y.filter fun y => y∈T v) = T v from by
          ext y
          exact mem_filter.trans ⟨And.right,fun e => ⟨(p v h).1 e,e⟩⟩]
      _ ≤ ∑ y∈Y,(q + if q<d y then R.card else 0) := by
        apply sum_le_sum
        intro y _
        have e : d y ≤ R.card := card_le_card ((filter_subset _ _).trans a)
        split
        · exact e.trans (Nat.le_add_left _ _)
        · rw [Nat.add_zero]; exact le_of_not_gt (by assumption)
      _ = _ := by
        rw [sum_add_distrib,←sum_filter]
        simp [B]
  have small : 4*(2^t*q) ≤ R.card := by
    rw [←mul_assoc,mul_comm 4,show 2^t*4=2^(t+2) by rw [pow_add]; rfl]
    exact Nat.mul_div_le _ _
  have loss := Nat.mul_le_mul_right N small
  have est := Nat.mul_le_mul_right N s
  have tail := Nat.mul_le_mul_right q u
  change R.card*N ≤ (A.card+2^t*q)*N at est
  change N ≤ 2*B.card
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [add_mul] at est
  rw [mul_right_comm] at tail
  rw [mul_assoc 4] at loss
  rw [mul_comm B.card] at count
  rw [mul_left_comm R.card 2]
  omega

open Lean in
run_cmd do
  let n := `ForestDenseCount.many
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.sum_comm, `Finset.sum_le_sum, `Nat.mul_div_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestDenseCount

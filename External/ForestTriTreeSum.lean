import ForestTriTreeWeight

namespace ForestTriTreeSum
open Finset ForestTriTreeWeight

def loss (W : Finset ℕ) (j q : ℕ) := ((range j).filter fun i => ¬full W i q).card
def weight (W : Finset ℕ) (j q : ℕ) : ℕ := 3^(loss W j q)*2^(j-loss W j q)

theorem mod_loss (W : Finset ℕ) (j q : ℕ) : loss W j (q%3^j)=loss W j q := by
  unfold loss
  congr 1
  apply filter_congr
  intro i I
  unfold full
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (mem_range.mp I).le)]

theorem next (W : Finset ℕ) (j q : ℕ) :
    weight W (j+1) q=weight W j (q%3^j)*(if full W j q then 2 else 3) := by
  have h : loss W j q≤j := (card_filter_le ..).trans (card_range j).le
  have e : loss W (j+1) q=loss W j q+(if full W j q then 0 else 1) := by
    unfold loss
    rw [range_add_one,filter_insert]
    by_cases g : full W j q
    · simp [g]
    simp [g]
  unfold weight
  rw [mod_loss,e]
  split
  · rw [add_zero,show j+1-loss W j q=j-loss W j q+1 by omega,pow_succ,mul_assoc]
  · rw [Nat.add_sub_add_right,pow_succ,mul_right_comm]

theorem sum (W : Finset ℕ) (j : ℕ) :
    (∑ v∈W.image (fun q=>q%3^j),weight W j v)≤6^j := by
  induction j with
  | zero =>
    have sub : W.image (fun q=>q%3^0)⊆{0} := by
      intro v V
      obtain ⟨x,_,rfl⟩ := mem_image.mp V
      simp; omega
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
    simp [weight,loss]
  | succ j ih =>
    simp only [next W j]
    apply (step W j (weight W j)).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ih

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTreeSum.mod_loss, #[`Nat.mod_mod_of_dvd]),
      (`ForestTriTreeSum.next, #[`ForestTriTreeSum.mod_loss,`Finset.filter_insert]),
      (`ForestTriTreeSum.sum, #[`ForestTriTreeSum.next,`ForestTriTreeWeight.step])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTreeSum

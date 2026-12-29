import DepthBill
import SafeSources

namespace DepthPool
open DepthBill GuardRunStack StripClockCost Classical Filter
noncomputable section

def band (h : ℕ) := Finset.Icc (h/16) (h/8)
def many (j h x : ℕ) := h+1 ≤ 128*((band h).filter (fun d => event j h d x)).card
def clean (h x d : ℕ) := ¬event 0 h d x ∧ ¬event 1 h d x
def pool (h : ℕ) := (SafeSources.pool h).filter fun x => ¬many 0 h x ∧ ¬many 1 h x

theorem paid (j : ℕ) : Summable (rate (many j)) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ ((DepthBill.paid j).mul_left 128)
  intro h
  change rate (many j) h ≤ 128*((∑ d ∈ band h, rate (event j · d) h)/((h:ℝ)+1))
  unfold rate
  rw [← Finset.sum_div,← mul_div_assoc,← mul_div_assoc,div_right_comm,div_le_div_iff_of_pos_right (by positivity),
    le_div_iff₀ (by positivity)]
  simp_rw [GuardArmWalk.asSum]
  rw [Finset.sum_mul,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  simp only [WordCover.bit]
  by_cases e : many j h x
  · simp only [if_pos e,Nat.cast_one,one_mul]
    push_cast
    rw [Finset.sum_boole]
    exact_mod_cast e
  simp only [if_neg e,Nat.cast_zero,zero_mul]
  positivity

theorem enough {h x : ℕ} (p : x∈pool h) :
    h≤32*((band h).filter (clean h x)).card := by
  obtain ⟨_,u,v⟩ := Finset.mem_filter.mp p
  unfold many at u v
  let B (j : ℕ) := (band h).filter fun d => event j h d x
  have s : band h ⊆ ((band h).filter (clean h x)) ∪ (B 0 ∪ B 1) := by
    intro d t
    simp [B,clean,t]
    tauto
  have a := (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have c : (band h).card=h/8+1-h/16 := Nat.card_Icc _ _
  unfold B at a
  omega

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(pool h).card := by
  have t := SparseFilter.remove _ _ (SafeSources.survives bad) (paid 0)
  have v := SparseFilter.remove _ _ t (paid 1)
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2 * (pool h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply v
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  unfold rate
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  unfold pool SafeSources.pool SourceDensity.pool at l
  simp only [Finset.filter_filter,and_assoc] at l
  rw [GuardArmWalk.asSum]
  simp [WordCover.bit,and_assoc]
  exact_mod_cast l

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthPool.paid, #[`DepthBill.paid, `GuardArmWalk.asSum, `Finset.sum_boole]),
      (`DepthPool.enough, #[`Finset.card_union_le, `Nat.card_Icc]),
      (`DepthPool.often, #[`DepthPool.paid, `SparseFilter.remove, `SafeSources.survives,
        `GuardArmWalk.asSum])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end DepthPool

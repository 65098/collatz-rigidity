import ShellTargetRepeat
import ShellTargetFirst
import ShellHarmonicHeight

/-! First and repeated terminal visits give a bound with only finite
hypotheses on the source orbits. -/
namespace ShellTargetHigh
open Finset FloorAll Q1Retention CrossScale Filter Topology PeriodPropagation ShellInput RecordShare
variable {L n : ℕ} {B : Finset ℕ}

theorem bound (l : 64≤L)
    (p : ∀ b ∈ B, b%2=1 ∧ b < 2^n ∧ ∀ i ≤ n, 2^L ≤ S^[i] b) :
    (∑ b ∈ B, (1:ℝ)/b) ≤ (n:ℝ)*fee L + (B.image (S^[n])).card * cost L / saved := by
  classical
  let R (b : ℕ) := ∃ j < n, S^[n] b = S^[j] b
  let A := B.filter (fun b => ¬ R b)
  have h := ShellTargetRepeat.bound (L:=L) (n:=n) (B:=B.filter R) (by omega)
    (fun b hb => p b (mem_filter.mp hb).1) (fun _ hb => (mem_filter.mp hb).2)
  have u : saved*(∑ b ∈ A, (1:ℝ)/b) ≤ (A.image (S^[n])).card * cost L := by
    apply ShellTargetFirst.total l
    intro b hb
    obtain ⟨q,e⟩ := mem_filter.mp hb
    exact ⟨(p b q).1,fun j a t => e ⟨j,a,t.symm⟩,(p b q).2.2⟩
  rw [←sum_filter_add_sum_filter_not B R]
  apply add_le_add h
  apply (le_div_iff₀ saved_pos).mpr
  rw [mul_comm]
  apply u.trans
  have c : 0 ≤ cost L := by
    have v := ShellSharp.rate_pos
    have d := ShellSum.nonneg
    have z := NearMix.base_pos.trans_le NearMix.le_C
    unfold cost
    positivity
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (image_mono _ (filter_subset _ _)))) c

theorem uniform {ε : ℝ} (e : 0<ε) :
    ∀ᶠ L in atTop, ∀ n : ℕ, ∀ B : Finset ℕ,
      (∀ b ∈ B, b%2=1 ∧ b < 2^n ∧ ∀ i≤n, 2^L ≤ S^[i] b) →
      (B.image (S^[n])).card ≤ n → (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n := by
  have a := half_pos e
  filter_upwards [eventually_ge_atTop 64,fee_limit.eventually (gt_mem_nhds a),
    ShellHarmonicHeight.decay.eventually (gt_mem_nhds (mul_pos a saved_pos))] with L l t u
  intro n B p m
  apply (bound l p).trans
  rw [show ε*(n:ℝ) = n*(ε/2)+n*(ε/2) by ring]
  apply add_le_add (mul_le_mul_of_nonneg_left t.le (by positivity))
  rw [div_le_iff₀ saved_pos,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left u.le (by positivity))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m) (mul_pos a saved_pos).le

#print axioms bound
#print axioms uniform
end ShellTargetHigh

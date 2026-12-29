-- Lean 4.30.0-rc2. Lists may depend on the block, uniformly across initial heights.
import StripPoolCharge
open StripPreSeries (band frac)
namespace StripPoolSeries
open ForestGateFamily ForestGateUniversal StripPreSpan StripPoolCharge
open IslandLadderMass GuardRunStack StripGateClock Finset Classical Filter
noncomputable section
def list (n : ℕ) (U : Finset ℕ) := if U.card≤room n then U ∩ StripNearTest.shell n else ∅
theorem fits (n : ℕ) (U : Finset ℕ) :
    list n U ⊆ StripNearTest.shell n ∧ (list n U).card≤room n := by
  unfold list;split
  next u => exact ⟨inter_subset_right, (card_le_card inter_subset_left).trans u⟩
  simp
variable (W : ℕ → Finset ℕ)
def hits (h : ℕ) := if p : ∃ n, band h n then charged (list p.choose (W p.choose)) p.choose h else ∅
theorem cost (h : ℕ) : (hits W h).card*2^gain h ≤ 2^h := by
  unfold hits
  split
  next p => exact small (fits ..).1 (fits ..).2 p.choose_spec.1 p.choose_spec.2
  simp
theorem paid : Summable (frac (hits W)) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_norm_bounded_eventually z
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2000000] with h l
  have f (k : ℕ) (u : 100≤k) : 20000*(k+1)≤2^k := by
    induction k,u using Nat.le_induction with
    | base => decide
    | succ k u ih => rw [pow_succ];omega
  have e : (h+1)^2≤2^gain h := by
    have b := f (h/20000) (by omega)
    apply (Nat.pow_le_pow_left (by omega : h+1≤2^(h/20000)) 2).trans
    rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold gain;omega)
  unfold frac
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ e).trans (cost W h)

theorem scaledPaid : Summable (scaled (hits W)) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ ((paid W).mul_left 4)
  intro h
  unfold frac
  rw [← mul_div_assoc]
  exact StripGateClock.cost _ _
#print axioms paid
#print axioms scaledPaid
end
end StripPoolSeries

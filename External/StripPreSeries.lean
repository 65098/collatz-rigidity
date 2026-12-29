-- Lean 4.30.0-rc2. Shell series, including exceptions on either arm.
import StripPreCharge
namespace StripPreSeries
open ForestGateFamily ForestGateUniversal StripPreSpan StripPreCharge
open IslandLadderMass GuardRunStack StripGateClock Finset Classical Filter
noncomputable section
def band (h n : ℕ) := 2^128≤n ∧ InBlock h n
def hits (h : ℕ) := if p : ∃ n, band h n then charged p.choose h else ∅
def frac (S : ℕ → Finset ℕ) (h : ℕ) := ((S h).card:ℝ)/2^h
theorem cost (h : ℕ) : (hits h).card*2^gain h ≤ 2^h := by
  unfold hits
  split
  next p => exact small p.choose_spec.1 p.choose_spec.2
  simp
theorem paid : Summable (frac hits) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_norm_bounded_eventually z
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 800000] with h l
  have f (k : ℕ) (u : 100≤k) : 8000*(k+1)≤2^k := by
    induction k,u using Nat.le_induction with
    | base => decide
    | succ k u ih => rw [pow_succ];omega
  have e : (h+1)^2≤2^gain h := by
    have b := f (h/8000) (by omega)
    apply (Nat.pow_le_pow_left (by omega : h+1≤2^(h/8000)) 2).trans
    rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold gain;omega)
  unfold frac
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ e).trans (cost h)

def errors (h : ℕ) := (range (2*2^h)).filter (exceptional h)
def reject (h : ℕ) := hits h ∪ (errors h ∪ (errors h).image Nat.pred)
theorem late (h : ℕ) : frac errors h=rate exceptional h := by
  simp only [frac,rate,errors,StripLaw.count]
theorem full : Summable (frac reject) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold frac;positivity) _
    (paid.add (IslandLadderMass.paid.add IslandLadderMass.paid))
  intro h
  rw [← late]
  unfold frac
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_union_le ..).trans
    (Nat.add_le_add le_rfl ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le)))))
    (by positivity)
theorem scaledPaid : Summable (scaled reject) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (full.mul_left 4)
  intro h
  unfold frac
  rw [← mul_div_assoc]
  exact StripGateClock.cost _ _
#print axioms cost
#print axioms paid
#print axioms full
#print axioms scaledPaid
end
end StripPreSeries

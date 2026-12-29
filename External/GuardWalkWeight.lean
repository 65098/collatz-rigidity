-- Lean 4.30.0-rc2. Separate finite survival from the return of true opposite colours.
import GuardWalkVolume
namespace GuardWalkWeight
open GuardWalkVolume IslandPortReturn StripLaw ForestReturn DepthPool Classical
noncomputable section

def survivors (i x j : ℕ) := StripHoles.live i (j-i) (i+1+(j-i)) x
def ratio (i x j : ℕ) : ℝ := ((fiber pool i x j).card:ℝ)/(survivors i x j).card
def weight (i x j : ℕ) := curve (AdjacentSmall.gap x (i+1)) (j-i)*ratio i x j
def ledger (i x H : ℕ) := ∑ j∈(Finset.range H).filter (fun j => i≤j), weight i x j

theorem inclusion {i j : ℕ} (a : i≤j) (x : ℕ) :
    (fiber pool i x j).card≤(survivors i x j).card := by
  apply Finset.card_le_card_of_injOn (fun y => y/2^(i+1))
  · intro y v
    obtain ⟨p,q⟩ := Finset.mem_filter.mp v
    have z := Finset.mem_range.mp (GuardBloomCost.fitsPool j p)
    have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).2.1.1.2
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_range,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,
        show j-i+(i+1)=j+1 by omega];exact z
    rw [← q,Nat.mod_add_div]
    exact SummitResidue.project (StripIntercept.never (fun e => g.2 (e.mp g.1)) _ _)
  intro y p z q e
  have d := (Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm
  have u := Nat.mod_add_div y (2^(i+1))
  change y/2^(i+1)=z/2^(i+1) at e
  rw [d,e,Nat.mod_add_div] at u
  exact u.symm

theorem exactRate {i j : ℕ} (a : i≤j) (x : ℕ) :
    ratio i x j≤1 ∧ ((fiber pool i x j).card:ℝ)/2^(j-i)=portion i x (j-i)*ratio i x j := by
  have u := inclusion a x
  change _ ∧ _=(((survivors i x j).card:ℝ)/2^(j-i))*ratio i x j
  unfold ratio
  by_cases z : (survivors i x j).card=0
  · simp [z,Nat.eq_zero_of_le_zero (u.trans z.le)]
  constructor
  · rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast u
  field_simp

theorem estimate (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1)) (q : x∉except i) (H : ℕ) :
    ledger i x H≤2*volume pool i x H ∧ volume pool i x H≤factor D*ledger i x H := by
  unfold ledger volume
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j m
    rw [(exactRate (Finset.mem_filter.mp m).2 x).2,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sandwich D p q _).1 (by unfold ratio;positivity)
  apply Finset.sum_le_sum
  intro j m
  rw [(exactRate (Finset.mem_filter.mp m).2 x).2,weight,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sandwich D p q _).2 (by unfold ratio;positivity)

theorem noSum {s : ActiveWalk.S} (l : 0<s.1) :
    ¬Summable (fun n => ActiveWalk.tree ActiveWalk.live n s) := by
  intro z
  have v := Real.not_summable_one_div_natCast
  apply v
  apply Summable.of_norm_bounded_eventually ((z.mul_left 2).mul_left ((s.1:ℝ)+2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1] with i b
  have a : (1:ℝ)≤s.1 := by exact_mod_cast l
  have m : (1:ℝ)≤ i := by exact_mod_cast b
  have h : (i.sqrt:ℝ)≤ i := by exact_mod_cast Nat.sqrt_le_self i
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (low s i) (by positivity : (0:ℝ)≤s.1+2))
  unfold curve
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (s.1:ℝ)+2≤(s.1+2:ℝ)*(s.1:ℝ) by nlinarith)
    (Nat.cast_nonneg (α:=ℝ) i)]
#print axioms estimate
#print axioms noSum
end
end GuardWalkWeight

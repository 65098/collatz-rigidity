-- Lean 4.30.0-rc2. Counts distinct exceptional centres once, without path multiplicity.
import StripNearControl
namespace StripFuzzyMass
open ForestGateFamily StripFuzzyBand StripNearTest Finset Classical Filter
noncomputable section
def targets (n : ℕ) := (shell n).filter (Conflict n)
def weight (n : ℕ) := ∑ x∈targets n, (1:ℝ)/(x:ℝ)
def saving (n : ℕ) := height n-1-971*height n/1000

theorem large {n} (a : 2^128≤n) : n≤saving n ∧ 971*height n/1000+saving n=height n-1 := by
  have l : n+1≤height n/100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<100),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have t : 1000≤n := by omega
    clear a;obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    ring_nf;omega
  unfold saving;omega

theorem bound {n} (a : 2^128≤n) : weight n ≤ 1/(2:ℝ)^saving n := by
  have h := StripFuzzyCount.bound (S:=targets n) a (fun i u => (mem_filter.mp u).2)
  have y : StripLooseConflict.exponent n ≤ 971*height n/1000 := by
    have := (StripLoosePrice.slack a).2.2
    unfold StripLoosePrice.budget at this;omega
  have b : ((targets n).card:ℝ)≤2^(971*height n/1000) := by
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0<2) y)
  unfold weight
  apply le_trans (b:=∑ _x∈targets n,(1:ℝ)/2^(height n-1))
  · apply sum_le_sum
    intro i u
    have t := (mem_Ioc.mp (mem_filter.mp u).1).1
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast t.le
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
  rw [← pow_add,(large a).2]

theorem paid : Summable weight := by
  have y : Summable (fun n : ℕ => (1:ℝ)/2^n) := by
    simpa [one_div] using summable_geometric_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)
  have tail (N : ℕ) (e : 2^128≤N) : Summable (fun i : ℕ => weight (i+N)) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold weight;positivity) _ y
    intro i
    have l := e.trans (Nat.le_add_left N i)
    exact (bound l).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right i N).trans (large l).1)))
  exact (summable_nat_add_iff (2^128)).mp (tail _ le_rfl)

#print axioms bound
#print axioms paid
end
end StripFuzzyMass

import UnitPackingPeak
import PeriodWindow

/-! Simultaneous control of the correction term at different depths.
Each odd site chooses its own positive depth before all sites are
compared with one sufficiently late complete period. -/
namespace UnitCorrection
open Finset PeriodMoment PeriodFlow UnitUniform Q1Retention
noncomputable section

theorem ceiling {a : ℝ} {J : ℕ} (h : ∀ m ≥ J, a ≤ correction m) : a ≤ 1 := by
  apply UnitPacking.scalar (J:=J+1)
  intro H
  let M := max H J
  have b : J ≤ M := le_max_right ..
  refine ⟨M,le_max_left ..,?_⟩
  have u : Ico J M ⊆ range M := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  calc
    _ = ∑ _i ∈ Ico J M, a := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub b,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ∑ i ∈ Ico J M, correction i := sum_le_sum (fun i hi => h i (mem_Ico.mp hi).1)
    _ ≤ ∑ i ∈ range M, correction i :=
      sum_le_sum_of_subset_of_nonneg u (fun i _ _ => PeriodWindow.positive i)
    _ ≤ _ := PeriodWindow.budget M

theorem finite (A : Finset ℕ) (o : ∀ y ∈ A, y%2=1)
    (j : ℕ → ℕ) (l : ∀ y ∈ A, 1 ≤ j y) :
    (∑ y ∈ A, v (j y) y / (3*(y:ℝ)+1)) ≤ 1/delta := by
  rw [le_div_iff₀ delta_pos,mul_comm]
  apply ceiling (J:=max (A.sup id) (A.sup j))
  intro m hm
  have sub : A ⊆ period m := by
    intro y hy
    have u : y ≤ m := le_trans (le_sup (f:=id) hy) (le_trans (le_max_left ..) hm)
    have p : y%2=1 := o y hy
    have t : m < 2^m := Nat.lt_two_pow_self
    have := Nat.pow_le_pow_left (show 2≤3 by decide) m
    exact mem_period.mpr ⟨by omega,by omega,p⟩
  unfold correction
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ =>
    div_nonneg (v_nonneg ..) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have d : j y ≤ m := le_trans (le_sup hy) (le_trans (le_max_right ..) hm)
  have e := weighted (l y hy) (m-j y) y
  rw [Nat.add_sub_of_le d] at e
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right e (by positivity)

def entry (y j : ℕ) : ℝ :=
  if y%2=1 then v (j-1) y / (3*(y:ℝ)+1) else 0

def peak := UnitPacking.peak entry

theorem finite_peak (A : Finset ℕ) : ∑ y ∈ A, peak y ≤ 1/delta := by
  apply UnitPacking.peak_sum
  intro j l
  unfold entry
  rw [←sum_filter]
  exact finite _ (fun y hy => (mem_filter.mp hy).2) (fun y => j y-1)
    (fun y hy => by change 1 ≤ j y - 1; have := l y (mem_filter.mp hy).1; omega)

theorem dominates (y : ℕ) {j : ℕ} (l : 2 ≤ j) : entry y j ≤ peak y := by
  unfold peak UnitPacking.peak
  refine le_csSup ?_ ⟨j,l,rfl⟩
  refine ⟨1/delta,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have p : 2 ≤ k := hk
  unfold entry
  split
  · next o =>
      simpa using finite {y} (by simpa using o) (fun _ => k-1)
        (fun _ _ => by change 1 ≤ k-1; omega)
  exact div_nonneg zero_le_one delta_pos.le

theorem peak_pos (y : ℕ) : 0 ≤ peak y := by
  apply le_trans _ (dominates y (le_refl 2))
  unfold entry
  split
  · exact div_nonneg (v_nonneg ..) (by positivity)
  exact le_rfl

theorem summable : Summable peak ∧ ∑' y, peak y ≤ 1/delta :=
  ⟨summable_of_sum_le peak_pos finite_peak, Real.tsum_le_of_sum_le peak_pos finite_peak⟩

theorem odd {n y : ℕ} (l : 1 ≤ n) (o : y%2=1) :
    v n y / (3*(y:ℝ)+1) ≤ peak y := by
  have u := dominates y (show 2 ≤ n+1 by omega)
  simpa [entry,o] using u

theorem bound (n y : ℕ) : v n y ≤ (3*(y:ℝ)+1)/delta := by
  have p : 0 < delta := delta_pos
  by_cases z : y=0
  · rw [z,v,Nat.cast_zero,div_zero]
    positivity
  have u : 0<y := by omega
  by_cases a : n=0
  · rw [a,v,PeriodPath.init]
    have d : (1:ℝ) ≤ y := by exact_mod_cast u
    exact (div_le_self zero_le_one d).trans ((le_div_iff₀ p).mpr
      (by linarith only [delta_le_one,d]))
  obtain ⟨s,t⟩ := PeriodSpine.strip n y
  have e := odd (show 1 ≤ n by omega) (description y u).2.1
  have b : peak (oddPart y) ≤ 1/delta := by simpa using finite_peak {oddPart y}
  have r := (div_le_iff₀ (by positivity : (0:ℝ) < 3*oddPart y+1)).mp (e.trans b)
  apply s.trans
  apply r.trans
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by gcongr) p.le

theorem cost (n : ℕ) : correction n ≤ 1/delta := by
  cases n with
  | zero =>
    have e : period 0 = {1} := by decide
    simp only [correction,e,sum_singleton,v,PeriodPath.init,Nat.cast_one,div_one]
    apply (le_div_iff₀ delta_pos).mpr
    linarith only [delta_le_one]
  | succ n =>
    exact finite _ (fun y hy => (mem_period.mp hy).2.2) (fun _ => n+1)
      (fun _ _ => Nat.succ_pos n)

#print axioms finite
#print axioms summable
#print axioms bound
#print axioms cost
end
end UnitCorrection


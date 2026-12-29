import HarmonicUpper
import RecordRepetition
import Q3ShellOdd

/-! If every positive integer reaches 1, only a bounded final stretch
can visit any fixed finite core. The complement has small summable loss. -/
namespace HarmonicUpper
open Finset Filter Topology Q1Retention CrossScale PeriodMoment
noncomputable section

def major (z : ℕ) := UnitCorrection.peak z + (1:ℝ)/(z:ℝ)^2

theorem major_pos (z : ℕ) : 0 ≤ major z :=
  add_nonneg (UnitCorrection.peak_pos z) (by positivity)

theorem paid : Summable major :=
  UnitCorrection.summable.1.add (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))

theorem dominates {z : ℕ} (o : z%2=1) (j : ℕ) :
    v j z / (3*(z:ℝ)+1) ≤ major z := by
  unfold major
  cases j with
  | zero =>
    rw [v,PeriodPath.init]
    have p : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
    apply le_trans _ (le_add_of_nonneg_left (UnitCorrection.peak_pos z))
    field_simp
    nlinarith
  | succ j =>
    exact (UnitCorrection.odd (Nat.succ_pos j) o).trans (le_add_of_nonneg_right (by positivity))

theorem core (g : ∀ x, 0<x → GateTest.Converges x) (K : ℕ) :
    ∃ H : ℕ, ∀ z < K, z%2=1 → ∀ i ≥ H, S^[i] z=1 := by
  have a (z : ℕ) (o : z%2=1) : ∃ j, S^[j] z=1 := by
    obtain ⟨k,e⟩ := g z (by omega)
    have u := Q3ShellOdd.project z k
    rw [e,od _ o,od 1 (by decide)] at u
    exact ⟨_,u.symm⟩
  choose! j h using a
  refine ⟨(range K).sup j,?_⟩
  intro z hz o i hi
  have l : j z ≤ i := (le_sup (f:=j) (mem_range.mpr hz)).trans hi
  clear hi
  induction i, l using Nat.le_induction with
  | base => exact h z o
  | succ i _ ih =>
    rw [Function.iterate_succ_apply',ih]
    change oddPart (2*1) = 1
    rw [ev,od 1 (by decide)]

theorem finite {B : Finset ℕ} (o : ∀ b ∈ B, b%2=1) (j : ℕ) :
    loss B j ≤ ∑' z, major z := by
  apply le_trans _ (paid.sum_le_tsum (B.image (S^[j])) (fun z _ => major_pos z))
  exact sum_le_sum (fun _ hz => dominates (odd o j hz) j)

theorem decay (g : ∀ x, 0<x → GateTest.Converges x) {e : ℝ} (p : 0<e) :
    ∃ H : ℕ, ∀ n j : ℕ, j+H ≤ n → ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1) →
      1 ∉ B.image (S^[n]) → loss B j ≤ e := by
  obtain ⟨K,h⟩ := (paid.tendsto_sum_tsum_nat.eventually
    (lt_mem_nhds (sub_lt_self (∑' z, major z) p))).exists
  obtain ⟨H,t⟩ := core g K
  refine ⟨H,?_⟩
  intro n j l B o a
  have d : Disjoint (range K) (B.image (S^[j])) := by
    apply disjoint_left.mpr
    intro z hz hv
    have r := t z (mem_range.mp hz) (odd o j hv) (n-j) (by omega)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : j≤n)] at r
    exact a (mem_image.mpr ⟨b,hb,r⟩)
  have u := paid.sum_le_tsum (range K ∪ B.image (S^[j])) (fun z _ => major_pos z)
  rw [sum_union d] at u
  refine le_trans (b:=∑ z ∈ B.image (S^[j]), major z)
    (sum_le_sum (fun _ hz => dominates (odd o j hz) j)) ?_
  linarith only [h,u]

theorem sublinear (g : ∀ x, 0<x → GateTest.Converges x) {e : ℝ} (p : 0<e) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1) →
      1 ∉ B.image (S^[n]) → (∑ j ∈ range n, loss B j) < e*n := by
  obtain ⟨H,h⟩ := decay g (half_pos p)
  obtain ⟨M,q⟩ := exists_nat_gt (H*(∑' z, major z)/(e/2))
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop M] with n a b B o u
  have v := (div_lt_iff₀ (half_pos p)).mp (q.trans_le (Nat.cast_le.mpr b))
  have r := sum_le_sum (s:=range (n-H)) (fun j hj =>
    h n j (by have := mem_range.mp hj; omega) B o u)
  have s := sum_le_sum (s:=range H) (fun i _ => finite o (n-H+i))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub a] at r
  rw [sum_const,card_range,nsmul_eq_mul] at s
  have m := sum_range_add (loss B) (n-H) H
  rw [Nat.sub_add_cancel a] at m
  rw [m]
  linarith only [r,s,v,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) H)]

#print axioms decay
#print axioms sublinear
end
end HarmonicUpper

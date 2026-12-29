import UnitWordPrice
import UnitWordBounds
import CapMean

/-! The truncation cost scales quadratically in the last allowed
depth: each digit is charged at most once, at cost O(N) per digit. -/
namespace CapBudget
open Finset UnitBudget UnitBudgetPrice UnitWord
noncomputable section

theorem select (C : ℝ) :
    ∃ M ≥ 32, ∀ i ≥ M,
      (∑ j ∈ range (i+1), price C j) - (∑ j ∈ range M, price C j) < 1/8 := by
  obtain ⟨M,l,t⟩ := choose_start ((paid C).mul_left 2) 32
  refine ⟨M,l,fun i hi => ?_⟩
  have u := t i hi
  rw [←mul_sum,←mul_sum] at u
  linarith only [u]

theorem total {B V N i n : ℕ} (l : i ≤ n) (r : n ≤ N) :
    (∑ j ∈ range i, fee B j * (1/2:ℝ)^V) + fee B i * ((↑(n-i):ℝ)*(1/2:ℝ)^V) ≤
      flat B * ((N:ℝ)+1)^2 / 2^V := by
  let d := flat B * ((N:ℝ)+1)
  have h : (∑ j ∈ range i, fee B j) ≤ i*d := by
    apply le_trans (b:=∑ _j ∈ range i, d)
    · exact sum_le_sum (fun j hj => fee_le ((mem_range.mp hj).le.trans (l.trans r)) B)
    rw [sum_const,card_range,nsmul_eq_mul]
  have t := add_le_add h (mul_le_mul_of_nonneg_right
    (fee_le (l.trans r) B) (by positivity : (0:ℝ) ≤ ↑(n-i)))
  have v : (∑ j ∈ range i, fee B j) + fee B i * ↑(n-i) ≤ flat B * ((N:ℝ)+1)^2 := by
    apply t.trans
    rw [Nat.cast_sub l]
    have p : 0 < d := mul_pos (flat_pos _) (by positivity)
    have a : (n:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (by omega : n ≤ N+1)
    change (i:ℝ)*d+d*(n-i) ≤ _
    calc
      _ = d*n := by ring
      _ ≤ d*(N+1) := mul_le_mul_of_nonneg_left a p.le
      _ = _ := by unfold d; ring
  rw [←sum_mul,←mul_assoc,←add_mul,div_pow,one_pow,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right v (by positivity)

theorem scale {B V N K M : ℕ} (a : 2^(3*M+500) ≤ B) (b : 8*flat K ≤ B)
    (h : B*(N+1)^2 ≤ 2^V) :
    3*M+500 ≤ V ∧ flat K * ((N:ℝ)+1)^2 / 2^V ≤ 1/8 := by
  have p := a.trans ((Nat.le_mul_of_pos_right B (by positivity : 0<(N+1)^2)).trans h)
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp p,?_⟩
  have t : (B:ℝ)*((N:ℝ)+1)^2 ≤ 2^V := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [t,mul_le_mul_of_nonneg_right b (sq_nonneg ((N:ℝ)+1))]


theorem positive {F : ℕ → ℕ → ℕ → ℝ}
    (initial : ∀ {V i : ℕ}, 3*i+500 ≤ V → F V i = UnitWord.G 500 i)
    (step : ∀ V i : ℕ, 32 ≤ i → ∀ y,
      F V i y - (price (charge 500) i + fee 500 i * (1/2:ℝ)^V) ≤ F V (i+1) y)
    (fill : ∀ V i : ℕ, 32 ≤ i → ∀ n, n = depth i ∨ n = depth i + 1 → ∀ y,
      F V i y - (price (charge 500) i + fee 500 i * ((↑(n-i):ℝ)*(1/2:ℝ)^V)) ≤
      CapMean.value n V y) :
    ∃ m a B : ℕ, ∀ N V : ℕ, B*(N+1)^2 ≤ 2^V → ∀ n ≥ m, n ≤ N →
      ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ CapMean.value n V y := by
  obtain ⟨M,l,t⟩ := select (charge 500)
  obtain ⟨a,_,g⟩ := pick (UnitWord.initial M)
  obtain ⟨D,b⟩ := exists_nat_gt (8 * flat 500)
  let B := max (2^(3*M+500)) D
  have hB : 8*flat 500 ≤ B := b.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨depth M,a,B,?_⟩
  intro N V h n hn u y hy
  obtain ⟨s,e⟩ := scale (le_max_left (2^(3*M+500)) D) hB h
  obtain ⟨i,hi,r,_,q⟩ := locate hn
  have d : i ≤ n := by unfold depth at r; omega
  have v : n = depth i ∨ n = depth i + 1 := by unfold depth at r ⊢; omega
  have start : 1/2 ≤ F V M y := by rw [initial s,UnitWord.stable 500 M y a hy]; exact g
  have p := t i hi
  rw [sum_range_succ] at p
  have c := telescope (step V) l y hi
  rw [sum_add_distrib,sum_add_distrib] at c
  have m : 0 ≤ ∑ j ∈ range M, fee 500 j * (1/2:ℝ)^V :=
    sum_nonneg fun j _ => mul_nonneg (fee_pos ..).le (by positivity)
  linarith only [m,p,c,start,(total d u).trans e,fill V i (l.trans hi) n v y]

#print axioms select
#print axioms total
#print axioms scale
#print axioms positive
end
end CapBudget

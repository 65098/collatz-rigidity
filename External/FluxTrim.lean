import FluxFloor
namespace FluxTrim
open Finset Classical NearLanding NearSites LandingFlux FluxFloor SyracuseSmooth
noncomputable section
variable {n k H b s D m : ℕ}

def mid (n k H b D s : ℕ) := (sites n H k b).filter fun z =>
  1 ≤ (D:ℝ)*flux n k H b s z ∧ flux n k H b s z ≤ D
def high (n k H b D s : ℕ) := (sites n H k b).filter fun z =>
  (D:ℝ) < flux n k H b s z
def cells (n k H b D : ℕ) := ∑ s ∈ range (20*k+1), (mid n k H b D s).card

theorem positive (n k H b s z : ℕ) : 0 ≤ flux n k H b s z := by unfold flux; positivity

theorem large (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (g : 1 ≤ m)
    (u : s ∈ range (20*k+1)) (a : 96*3^m ≤ D) :
    ∑ z ∈ high n k H b D s, flux n k H b s z ≤ 192*2^b*err m := by
  let S := high n k H b D s
  have sub : S ⊆ sites n H k b := filter_subset ..
  have w : 3^s ≤ 2^b := by
    have := mem_range.mp u
    have := (mem_Icc.mp B).1
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y := smooth (S:=S) w (fun z Z => (mem_Icc.mp (mem_filter.mp (sub Z)).1).2) g
  have f : ∑ z ∈ S, flux n k H b s z ≤ 48*(3^m*S.card + 2*2^b*err m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 48))
    rw [mul_sum]
    apply sum_le_sum
    intro z Z
    rw [←mul_assoc]
    exact FluxPrice.point d B (sub Z)
  have y1 : 96*(3:ℝ)^m*S.card ≤ ∑ z ∈ S, flux n k H b s z := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    have e : 96*(3:ℝ)^m ≤ D := by exact_mod_cast a
    exact sum_le_sum fun _ Z => e.trans (mem_filter.mp Z).2.le
  change ∑ z ∈ S, _ ≤ _
  linarith only [f,y1]

theorem line (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (g : 1 ≤ m)
    (u : s ∈ range (20*k+1)) (a : 96*3^m ≤ D) :
    ∑ z ∈ sites n H k b, flux n k H b s z ≤
      (1/(D:ℝ)+192*err m)*2^b + D*(mid n k H b D s).card := by
  let S := sites n H k b
  let F := flux n k H b s
  have dp : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (by positivity) a
  have p (z : ℕ) (Z : z ∈ S) : F z ≤ 1/(D:ℝ) +
      (if z ∈ mid n k H b D s then (D:ℝ) else 0) +
      (if z ∈ high n k H b D s then F z else 0) := by
    by_cases r : (D:ℝ) < F z
    · rw [if_pos (show z ∈ high n k H b D s from mem_filter.mpr ⟨Z,r⟩)]
      exact le_add_of_nonneg_left (by positivity)
    have h : z ∉ high n k H b D s := fun f => r (mem_filter.mp f).2
    rw [if_neg h,add_zero]
    by_cases j : 1 ≤ (D:ℝ)*F z
    · rw [if_pos (show z ∈ mid n k H b D s from mem_filter.mpr ⟨Z,j,le_of_not_gt r⟩)]
      exact (le_of_not_gt r).trans (le_add_of_nonneg_left (by positivity))
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ dp,mul_comm]
    exact (lt_of_not_ge j).le
  have e := sum_le_sum p
  have em : (S.filter fun z => z ∈ mid n k H b D s) = mid n k H b D s := by
    ext z
    simp [mid,S]
  have eh : (S.filter fun z => z ∈ high n k H b D s) = high n k H b D s := by
    ext z
    simp [high,S]
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,em,eh,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  have r : (S.card:ℝ) ≤ 2^b := by
    have h : S.card ≤ 2^b := by
      apply (card_filter_le ..).trans
      rw [Nat.card_Icc]
      have := Nat.two_pow_pos (b-1)
      have := Nat.two_pow_pos b
      omega
    exact_mod_cast h
  have v := large (H:=H) d B g u a
  change ∑ z ∈ S, F z ≤ _
  linarith only [e,v,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 1/(D:ℝ))]

theorem upper (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (g : 1 ≤ m)
    (a : 96*3^m ≤ D) :
    total n k H b ≤ (1/(D:ℝ)+192*err m)*((20*k+1)*2^b) + D*(cells n k H b D:ℕ) := by
  unfold total cells
  apply (sum_le_sum fun s u => line (H:=H) d B g u a).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [←mul_sum]
  exact le_of_eq (by ring)
#print axioms upper
end
end FluxTrim

import LandingConcentration

namespace LandingRefined
open Finset PortResidualSum PortResidualSpan LandingSupport DensitySquare DensityDescent
open LandingSpan LandingConcentration LandingTotal DensityFast
noncomputable section
variable {c n H : ℕ}

def cost (d H s : ℕ) : ℝ :=
  min (mean d H s) ((span s : ℝ)*meanMiss d H s)

def sumCost (c n H : ℕ) : ℝ :=
  ∑ s ∈ keep c (n*n) (2*(n*n)), cost (min (2*(n*n)) (2*s+2*(c+1)*n)) H s

theorem compare (c n H : ℕ) : sumCost c n H ≤ LandingTotal.total c n H :=
  sum_le_sum fun _ _ => min_le_left .. 

theorem layer {s d : ℕ} (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) :
    ((fast d H s).card:ℝ) / 3^s ≤ 12 / ((s:ℝ)+1)^4 + 2116*cost d H s := by
  unfold cost
  rcases le_total (mean d H s) ((span s:ℝ)*meanMiss d H s) with l|l
  · rw [min_eq_left l]
    exact (control a big).trans (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right l,←mul_assoc]
  exact normalized a big

theorem estimate (a : 2^40+4+2*c ≤ n) (big : HeightOK c n H) :
    (bill c (n*n) (2*(n*n)) (2*(c+1)*n) H:ℝ) / 3^(2*(n*n)) ≤
      36/((n:ℝ)+1)^2 + 2116 * sumCost c n H := by
  let S := keep c (n*n) (2*(n*n))
  have ca : S.card ≤ 2*(n*n)+1 :=
    (card_le_card (filter_subset ..)).trans (card_range _).le
  have err : ∑ _s ∈ S, (12:ℝ)/((n:ℝ)+1)^4 ≤ 36/((n:ℝ)+1)^2 := by
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have j : (S.card:ℝ) ≤ 2*((n:ℝ)*n)+1 := by exact_mod_cast ca
    have k : (S.card:ℝ)*12 ≤ 36*((n:ℝ)+1)^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right k (show 0 ≤ ((n:ℝ)+1)^2 by positivity) using 1
    ring
  apply le_trans _ (add_le_add_left err (2116 * sumCost c n H))
  unfold bill sumCost S
  rw [Nat.cast_sum,sum_div,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro s P
  obtain ⟨j,d,D,h⟩ := mem_filter.mp P
  have t := Nat.le_of_lt_succ (mem_range.mp j)
  have q : 2*c*(2*(n*n)) ≤ 2*(c+1)*n*(2*(c+1)*n) := by
    nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))]
  have v : 2*n+2*(c+1)*n ≤ n*n := by nlinarith
  have x := (mem_Icc.mp (centerRange h (mem_Icc.mp D).2 q)).2
  have y := (mem_Icc.mp D).1
  have w : n ≤ s := by omega
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (3:ℝ)^(2*(n*n)) = 3^s * 3^(2*(n*n)-s) by rw [←pow_add,Nat.add_sub_of_le t],
    mul_div_mul_right _ _ (by positivity)]
  apply le_trans (layer (by omega : 2^40 ≤ s) (big s P))
  gcongr

def Bound := ∀ c L : ℕ, ∃ n > L, ∃ H, HeightOK c n H ∧
    8464*(D c:ℝ)*sumCost c n H ≤ n

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityFast.sufficient
  intro c L
  obtain ⟨n,t,H,g,b⟩ := p c (L+2^40+4+2*c+144*D c)
  refine ⟨n,by omega,H,?_⟩
  have u := mul_le_mul_of_nonneg_left (estimate (by omega) g) (by positivity : 0 ≤ 2*(D c:ℝ))
  rw [←mul_div_assoc] at u
  have j : 144*(D c:ℝ) ≤ n := by exact_mod_cast (by omega : 144*D c ≤ n)
  have r : 36/((n:ℝ)+1)^2 ≤ 36 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have m := u.trans (show 2*(D c:ℝ)*(36/((n:ℝ)+1)^2+2116*sumCost c n H) ≤ n by
    linarith only [b,j,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (D c))])
  rw [div_le_iff₀ (by positivity)] at m
  exact_mod_cast m

#print axioms sufficient
end
end LandingRefined

import GuardSourceBinomial
namespace RightTilt
open Finset Real
noncomputable section
variable {u : ℝ} {n m j : ℕ}

theorem scaled (l : m ≤ n) (j : ℕ) :
    (n.choose m:ℝ) * m.choose j * √((n:ℝ)+1) ≤
      ((n+1).choose (m+1):ℝ) * 2^m := by
  have e : ((n:ℝ)+1)*n.choose m = ((n+1).choose (m+1):ℝ)*((m:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n m
  have b := GuardSourceBinomial.fair m j
  rw [rpow_neg (by positivity),←sqrt_eq_rpow] at b
  push_cast at b
  have p : 0 < √((m:ℝ)+1) := by positivity
  have q : √((m:ℝ)+1) ≤ √((n:ℝ)+1) := sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right l 1)
  apply le_of_mul_le_mul_right _ p
  calc
    _ = (n.choose m:ℝ) * ((m.choose j:ℝ) * √((m:ℝ)+1)) * √((n:ℝ)+1) := by ring
    _ ≤ (n.choose m:ℝ) * 2^m * √((n:ℝ)+1) := by
      rw [←div_eq_mul_inv] at b
      gcongr
      exact (le_div_iff₀ p).mp b
    _ ≤ ((n+1).choose (m+1):ℝ) * 2^m * √((m:ℝ)+1) := by
      apply le_of_mul_le_mul_right _ (show 0<√((n:ℝ)+1) by positivity)
      rw [mul_assoc _ (√_ : ℝ),mul_self_sqrt (by positivity)]
      calc
        _ = ((n+1).choose (m+1):ℝ) * 2^m * √((m:ℝ)+1)*√((m:ℝ)+1) := by
          rw [mul_assoc _ (√_ : ℝ),mul_self_sqrt (by positivity)]
          linear_combination (2:ℝ)^m * e
        _ ≤ _ := by gcongr

theorem atom (p : 1 < u) (l : j ≤ n) :
    (n.choose j:ℝ) * u^j * √((n:ℝ)+1) ≤ (1+u)^(n+1) := by
  let k := n-j
  have t : 0 ≤ u-1 := sub_nonneg.mpr p.le
  let f (m : ℕ) := (2:ℝ)^m * (u-1)^(n+1-m) * (n+1).choose m
  have total : (∑ m ∈ range (n+1), f (m+1)) ≤ (1+u)^(n+1) := by
    rw [show 1+u=2+(u-1) by ring,add_pow, sum_range_succ' f (n+1)]
    exact le_add_of_nonneg_right (by positivity)
  have r : (n.choose j:ℝ) * u^j * √((n:ℝ)+1) =
      ∑ i ∈ range (j+1), (n.choose j:ℝ) * j.choose i * (u-1)^(j-i) * √((n:ℝ)+1) := by
    conv => lhs; rw [show u=1+(u-1) by ring,add_pow]
    simp only [one_pow,one_mul,mul_sum,sum_mul]
    apply sum_congr rfl
    intros; ring
  rw [r]
  apply le_trans _ total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=Ico k (n+1)) (t:=range (n+1)) (f:=fun m => f (m+1)) (by
    intro m h;exact mem_range.mpr (mem_Ico.mp h).2) (by intro i _ _;unfold f;positivity))
  rw [sum_Ico_eq_sum_range,show n+1-k=j+1 by unfold k;omega]
  apply sum_le_sum
  intro i hi
  have b := mem_range.mp hi
  have z : (n.choose j:ℝ) * j.choose i = (n.choose (k+i):ℝ) * (k+i).choose k := by
    exact_mod_cast (show n.choose j * j.choose i = n.choose (k+i) * (k+i).choose k by
      rw [Nat.choose_mul (Nat.le_add_right k i),Nat.add_sub_cancel_left,
        show n-k=j by unfold k;omega,show n.choose k=n.choose j from Nat.choose_symm l])
  rw [z]
  unfold f
  rw [show n+1-(k+i+1)=j-i by unfold k;omega,pow_succ]
  have a := scaled (show k+i≤n by unfold k;omega) k
  have c := mul_le_mul_of_nonneg_right a (pow_nonneg t (j-i))
  linarith only [c,show 0 ≤ ((n+1).choose (k+i+1):ℝ) * 2^(k+i) * (u-1)^(j-i) by positivity]
end
end RightTilt

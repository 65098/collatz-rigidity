import SyracuseCharge
namespace SyracuseWindow
open Finset Classical NearLanding NearSites SyracuseLift SyracuseSmooth
open PooledSource NearColumns ColumnKernel
noncomputable section
variable {n k H b c m : ℕ}

theorem collect (p : 2 ≤ k) (d : 42*k ≤ 100*n) (e : k*k+k ≤ n)
    (big : 2^((A c+1)*(A c+1))+k ≤ n) (B : b ∈ cuts n k)
    (h : ∀ i, i ≤ n → n ≤ i+k → 2^(100*i) ≤ 16*c*(core i k H c).card) :
    ((k/200+1:ℕ):ℝ)*2^b ≤ 16*c* ∑ r ∈ Icc 0 (2*k),
        ∑ z ∈ sites n H k b, (weight k r z:ℝ)/2^r := by
  let F := fun r => ∑ z ∈ sites n H k b, (weight k r z:ℝ)/2^r
  let f := fun j => 100*(n-j)-b
  let J := range (k/200+1)
  have row (j) (a : j ∈ J) : (2:ℝ)^b ≤ 16*c*F (f j) := by
    have r := mem_range.mp a
    have y : j+(n-j)=n := by omega
    have u := SyracuseCharge.lower (H:=H) (j:=j) (n:=n-j) (c:=c) (b:=b) p
      (by omega) (by omega) (by omega) (by omega) (by rw [y];exact B)
      (h _ (by omega) (by omega))
    rw [y] at u
    exact u
  have o := sum_le_sum row
  unfold J at o
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum] at o
  apply o.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨l,u⟩ := mem_Icc.mp B
  have sub : J.image f ⊆ Icc 0 (2*k) := by
    intro r R
    obtain ⟨j,_,rfl⟩ := mem_image.mp R
    unfold f
    exact mem_Icc.mpr (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) sub
    (fun _ _ _ => by unfold F;positivity))
  rw [sum_image]
  intro i I j V a
  have := mem_range.mp I
  have := mem_range.mp V
  unfold f at a
  omega

theorem uniform (p : 2 ≤ k) (d : 42*k ≤ 100*n) (e : k*k+k ≤ n)
    (big : 2^((A c+1)*(A c+1))+k ≤ n) (B : b ∈ cuts n k)
    (h : ∀ i, i ≤ n → n ≤ i+k → 2^(100*i) ≤ 16*c*(core i k H c).card) (g : 1 ≤ m) :
    (2:ℝ)^b ≤ 3072000*c*(3^m*(sites n H k b).card + 2*2^b*err m) := by
  have y := collect p d e big B h
  have l := (mem_Icc.mp B).1
  have v := SyracusePool.pool (S:=sites n H k b) (by omega : 40*k ≤ b)
    (fun _ a => (mem_Icc.mp (mem_filter.mp a).1).2) g
  have a : 20*(k:ℝ)+1 ≤ 4000*((k/200+1:ℕ):ℝ) := by
    exact_mod_cast (show 20*k+1 ≤ 4000*(k/200+1) by omega)
  have w : 0 ≤ err m := by unfold err C;positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((k/200+1:ℕ):ℝ))
  apply (y.trans (mul_le_mul_of_nonneg_left v (by positivity))).trans
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ 16*(c:ℝ)*48*(3^m*(sites n H k b).card + 2*2^b*err m) by positivity)]

theorem absorb (c : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ 12288000*(c:ℝ)*err m ≤ 1 := by
  obtain ⟨m,h⟩ := exists_nat_gt (12288000*(c:ℝ)*C+1)
  have o : 0 ≤ C := by unfold C;positivity
  have j : (1:ℝ) ≤ m := by linarith [show 0 ≤ 12288000*(c:ℝ)*C by positivity]
  have u : (m:ℝ) ≤ (m:ℝ)^6 := by simpa using pow_le_pow_right₀ j (by decide : 1 ≤ 6)
  refine ⟨m,by exact_mod_cast j,?_⟩
  unfold err
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
#print axioms uniform
end
end SyracuseWindow

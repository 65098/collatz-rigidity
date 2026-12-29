import ShellSlope
import RecordDyadic

/-! Summation on either side of the cut shell. -/
namespace ShellSum
open Finset ShellSlope
noncomputable section

theorem width_small {h L : ℕ} (l : 0<L) (m : h ≤ L) : (width L h:ℝ) ≤ 2 := by
  have a : (h+L-1)/L ≤ 1 := by
    have v : (h+L-1)/L < 2 := (Nat.div_lt_iff_lt_mul l).mpr (by omega)
    omega
  unfold width
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) a)

theorem width_large {L : ℕ} (l : 64 ≤ L) (k : ℕ) :
    (width L (L+k):ℝ) ≤ 4*(51/50:ℝ)^k := by
  have t : (L+k+L-1)/L ≤ 2+k/64 := by
    have d := Nat.mod_lt k (by decide : 0<64)
    have e := Nat.div_add_mod k 64
    have f : (L+k+L-1)/L < 3+k/64 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<L)).mpr
      rw [add_mul]
      have := Nat.mul_le_mul_left (k/64) l
      omega
    omega
  unfold width
  push_cast
  apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) t)
  rw [pow_add,show (2:ℝ)^2=4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (51/50:ℝ)^64) (k/64))
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le k 64)

def D : ℝ := ∑' k : ℕ, (k:ℝ)^3 * (99/100:ℝ)^k

theorem nonneg : 0 ≤ D := tsum_nonneg (by intro; positivity)

theorem tail {I : Finset ℕ} {L : ℕ} {r : ℝ} (l : 64 ≤ L)
    (p : 0 ≤ r) (a : (51/50:ℝ)*r ≤ 99/100) (m : ∀ h ∈ I, L ≤ h) :
    (∑ h ∈ I, ((h:ℝ)+1)^3*(width L h:ℝ)*r^h) ≤ 5*((L:ℝ)+1)^3*r^L*D := by
  let f := fun h : ℕ => h-L+1
  have j : Set.InjOn f ↑I := by
    intro i hi k hk e
    have := m i hi
    have := m k hk
    unfold f at e
    omega
  have t := (summable_pow_mul_geometric_of_norm_lt_one 3
    (by norm_num : ‖(99/100:ℝ)‖ < 1)).sum_le_tsum (I.image f) (by intros; positivity)
  rw [sum_image j] at t
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  let k := h-L
  have e : h = L+k := (Nat.add_sub_of_le (m h hh)).symm
  change _ ≤ _ * (((k+1:ℕ):ℝ)^3*(99/100:ℝ)^(k+1))
  conv_lhs => rw [e]
  push_cast
  have d : (L:ℝ)+k+1 ≤ (L+1)*((k:ℝ)+1) := by nlinarith [show 0 ≤ (L:ℝ)*k by positivity]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) d 3) (width_large l k)
      (by positivity) (by positivity)) (pow_nonneg p _))
  rw [pow_add,pow_succ (99/100:ℝ)]
  have v : (51/50:ℝ)^k*r^k ≤ (99/100:ℝ)^k := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) a _
  calc
    _ = ((L:ℝ)+1)^3*r^L*((k:ℝ)+1)^3 * (4*((51/50:ℝ)^k*r^k)) := by ring
    _ ≤ ((L:ℝ)+1)^3*r^L*((k:ℝ)+1)^3 * (5*((99/100:ℝ)^k*(99/100))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show 0 ≤ (99/100:ℝ)^k by positivity]
    _ = _ := by ring

theorem head {I : Finset ℕ} {L : ℕ} {r : ℝ} (l : 0 < L)
    (p : 3/2 ≤ r) (m : ∀ h ∈ I, h < L) :
    (∑ h ∈ I, ((h:ℝ)+1)^3*(width L h:ℝ)*r^h) ≤ 4*((L:ℝ)+1)^3*r^L := by
  have u : 0 ≤ r := by linarith
  have d : I ⊆ range L := fun i hi => mem_range.mpr (m i hi)
  have g : (∑ h ∈ I, r^h) ≤ 2*r^L := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg d (fun _ _ _ => pow_nonneg u _))
    have t := geom_sum_mul r L
    nlinarith [show 0 ≤ ∑ h ∈ range L, r^h by positivity]
  calc
    _ ≤ ((L:ℝ)+1)^3*2*∑ h ∈ I, r^h := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have e : (i:ℝ) ≤ L := by exact_mod_cast (m i hi).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (add_le_add_left e 1) _)
          (width_small l (m i hi).le) (by positivity) (by positivity)) (by positivity)
    _ ≤ ((L:ℝ)+1)^3*2*(2*r^L) := by gcongr
    _ = _ := by ring

#print axioms head
#print axioms width_small
#print axioms tail
end
end ShellSum

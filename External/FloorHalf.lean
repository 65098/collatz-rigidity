import FloorBitsAlt

/-! A translation-square bound for each level. -/
namespace FloorHalf
open Finset FloorBitsPrefix Q3ShellCount
noncomputable section
variable {r h u : ℕ} {A : Finset ℕ}

def grad (f : ℕ → ℝ) (r u t : ℕ) :=
  f (u+2^(r+1)*t) - f (u+2^(r+1)*t+2^r)

theorem gradient (f : ℕ → ℝ) (l : r<h) (m : u<2^r) :
    avg f h (r+1) u - avg f h (r+1) (u+2^r) =
      (∑ t ∈ Q3ShellCount.box (h-(r+1)), grad f r u t)/(2:ℝ)^(h-(r+1)) := by
  have p : u+2^r < 2^(r+1) := by rw [pow_succ]; omega
  rw [FloorBitsPrefix.prefix f l (by omega : u<2^(r+1)),FloorBitsPrefix.prefix f l p,
    ←sub_div,←sum_sub_distrib,box,pow_succ' 2 (h-(r+1))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [grad,Nat.add_right_comm u (2^r)]

theorem meanSquare (f : ℕ → ℝ) (s : ℕ) :
    ((∑ i ∈ box s, f i)/(2:ℝ)^s)^2 ≤ (∑ i ∈ box s, (f i)^2)/(2:ℝ)^s := by
  have e := sum_mul_sq_le_sq_mul_sq (box s) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,FloorZeroOne.size,mul_one,
    Nat.cast_pow,Nat.cast_ofNat] at e
  rw [div_pow,sq ((2:ℝ)^s),div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ 2^s)).trans (le_of_eq (by ring))

theorem jensen (f : ℕ → ℝ) (l : r<h) :
    B f h r ≤ (∑ i ∈ range (2^r), ∑ t ∈ box (h-(r+1)), (grad f r i t)^2) /
      (4*(2:ℝ)^(h-1)) := by
  rw [B,show h-1=h-(r+1)+r by omega,pow_add 2 (h-(r+1)),
    show (4:ℝ)*(2^(h-(r+1))*2^r)=2^(h-(r+1))*(4*2^r) by ring]
  conv_rhs => rw [←div_div,sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  rw [gradient f l (mem_range.mp hi)]
  exact meanSquare ..

theorem top (f : ℕ → ℝ) (r : ℕ) :
    B f (r+1) r = (∑ i ∈ range (2^r),
      (f (2^(r+1)+i) - f (2^(r+1)+i+2^r))^2)/(4*(2:ℝ)^r) := by
  rw [B]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [gradient f (Nat.lt_succ_self r) (mem_range.mp hi),Nat.sub_self,
    show box 0={1} by ext x; simp [box],sum_singleton,grad,
    Nat.mul_one,Nat.add_comm i,pow_zero,div_one]

def turns (A : Finset ℕ) (r : ℕ) :=
  (range (2^r)).filter fun i => bit A (2^(r+1)+i) ≠ bit A (2^(r+1)+i+2^r)

theorem count (a : A ⊆ box (r+1)) :
    FloorBits.B A (r+1) r = ((turns A r).card:ℝ)/(4*(2:ℝ)^r) := by
  rw [←B_bit a,top]
  congr 1
  unfold turns
  rw [←sum_boole]
  apply sum_congr rfl
  intro i _
  unfold bit
  split_ifs <;> norm_num at *

#print axioms jensen
#print axioms top
#print axioms count
end
end FloorHalf

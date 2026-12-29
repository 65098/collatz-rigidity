import FloorBitsPrefix

/-! The exact alternating square of a single binary level. -/
namespace FloorBitsPrefix
open Finset Q3ShellCount
noncomputable section
variable {h r u : ℕ}

theorem pair (g : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range (2*n), (-1:ℝ)^t*g t) =
    ∑ i ∈ range n, (g (2*i)-g (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      pow_succ _ (2*n),pow_mul]
    norm_num
    ring

theorem doubled (g : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ Ico (2*n) (2*(2*n)), (-1:ℝ)^t*g t) =
    ∑ i ∈ Ico n (2*n), (g (2*i)-g (2*i+1)) := by
  rw [sum_Ico_eq_sub _ (by omega),pair,pair,sum_Ico_eq_sub _ (by omega)]

def alt (f : ℕ → ℝ) (h r u : ℕ) :=
  (∑ t ∈ Ico (2^(h-r)) (2*2^(h-r)), (-1:ℝ)^t*f (u+2^r*t))/(2:ℝ)^(h-r)

theorem diff (f : ℕ → ℝ) (l : r<h) (m : u<2^r) :
    avg f h (r+1) u-avg f h (r+1) (u+2^r) = 2*alt f h r u := by
  have p : u+2^r < 2^(r+1) := by rw [pow_succ]; omega
  rw [FloorBitsPrefix.prefix f l (by omega : u<2^(r+1)),FloorBitsPrefix.prefix f l p,
    ←sub_div,←sum_sub_distrib,alt]
  rw [show h-r=h-(r+1)+1 by omega,pow_succ' 2 (h-(r+1)),
    pow_succ' (2:ℝ) (h-(r+1)),doubled (fun t => f (u+2^r*t))]
  rw [←mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring_nf

theorem alternating (f : ℕ → ℝ) (l : r<h) :
    B f h r = (∑ u ∈ range (2^r), (alt f h r u)^2)/(2:ℝ)^r := by
  rw [B,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (4*2^r),mul_assoc,
    mul_left_comm,mul_sum]
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [diff f l (mem_range.mp hu)]
  ring

theorem alternating_bit {A : Finset ℕ} (a : A ⊆ box h) (l : r<h) :
    FloorBits.B A h r =
      (∑ u ∈ range (2^r), ((∑ t ∈ Ico (2^(h-r)) (2*2^(h-r)),
        (-1:ℝ)^t*bit A (u+2^r*t))/(2:ℝ)^(h-r))^2)/(2:ℝ)^r := by
  rw [←B_bit a]
  exact alternating (bit A) l

#print axioms alternating_bit
#print axioms diff
#print axioms alternating
end
end FloorBitsPrefix

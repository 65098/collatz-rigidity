-- Lean 4.30.0-rc2. Relative landing data determine the small source to high precision.
import StripLandingRun
import ForestCubeDensity
namespace GuardDigitRatio
open StripLandingCell FloorVisits OddCharge CrossScale Clock24 Finset Classical
noncomputable section
def norm (x t : ℕ) : ℝ := (top x t:ℝ)/3^odds x t
def scale (w : ℕ) := (2:ℝ)^(w+4)
def Label (L c x : ℕ) (r : ℝ) := ∃ z v i j, Landing L x z i ∧ Landing L (x+c) v j ∧
    norm (x+c) j = r*norm x i
theorem normBounds {w L x z i : ℕ} (l : StripLandingCell.floor (w+5)≤L)
    (p : Landing L x z i) : (x:ℝ) ≤ norm x i ∧ scale w * norm x i ≤ (scale w+1)*x := by
  have a : base x i ≤ top x i := ordered x i
  have b := StripLandingTail.cheap p l (StripLandingCell.factor (w+5))
  have e : top x i=base x i+loss x i := (Nat.add_sub_of_le a).symm
  have f : 2^(w+4)*top x i ≤ (2^(w+4)+1)*base x i := by
    rw [e,mul_add,add_mul,one_mul]
    rw [show w+5=w+4+1 by omega,pow_succ,mul_assoc] at b
    have u : loss x i ≤ 2^(w+4)*loss x i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [← mul_assoc,mul_right_comm] at b
    omega
  unfold norm scale
  constructor
  · rw [le_div_iff₀ (by positivity),mul_comm];unfold base at a;exact_mod_cast a
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc, mul_comm (x:ℝ)]
  unfold base at f
  exact_mod_cast f

theorem cone {w L x c : ℕ} {r : ℝ} (l : StripLandingCell.floor (w+5)≤L)
    (u : x<c) (p : Label L c x r) :
    (1:ℝ)/2 ≤ r-1 ∧
    scale w*c-3*c ≤ scale w*(r-1)*x ∧ scale w*(r-1)*x ≤ scale w*c+3*c := by
  obtain ⟨z,v,i,j,a,b,e⟩ := p
  obtain ⟨t,h⟩ := normBounds l a
  obtain ⟨s,g⟩ := normBounds l b
  rw [e] at s g
  push_cast at s g
  have f : (x:ℝ)<c := by exact_mod_cast u
  have n : 0≤norm x i := (Nat.cast_nonneg _).trans t
  have q : 0≤r := by
    by_contra! v
    linarith [mul_nonpos_of_nonpos_of_nonneg v.le n, Nat.cast_nonneg (α:=ℝ) x]
  have k : 16≤scale w := by
    unfold scale
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have sk : 0≤scale w := by linarith
  have d : scale w*(r-1)*x ≤ scale w*c+3*c := by
    linarith only [g,mul_le_mul_of_nonneg_left t (mul_nonneg sk q),f,Nat.cast_nonneg (α:=ℝ) c]
  have o : r*x≤3*c := by
    by_contra! v
    nlinarith only [d,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr v.le),
      mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr f.le),v,f,Nat.cast_nonneg (α:=ℝ) c]
  have z : scale w*c-3*c ≤ scale w*(r-1)*x := by
    linarith only [mul_le_mul_of_nonneg_left h q,o,mul_le_mul_of_nonneg_left s (by linarith : 0≤scale w)]
  refine ⟨?_,z,d⟩
  by_contra! v
  have t1 : 0≤scale w := by linarith
  linarith only [z,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.le
    (Nat.cast_nonneg (α:=ℝ) x)) t1,mul_le_mul_of_nonneg_left f.le t1,
    mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) c),f,Nat.cast_nonneg (α:=ℝ) x]
theorem close {w L x y c h : ℕ} {r : ℝ} (l : StripLandingCell.floor (w+5)≤L)
    (u : x<c) (v : y<c) (s : x<2^(h+1)) (a : w≤h+1)
    (p : Label L c x r) (q : Label L c y r) : y-x<2^(h+1-w) := by
  obtain ⟨z,b,_⟩ := cone l u p
  have d := (cone l v q).2.2
  have k : 16≤scale w := by
    unfold scale
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have f : (c:ℝ) ≤ 2*(r-1)*x := by
    by_contra! t
    linarith only [b,mul_le_mul_of_nonneg_left t.le (by linarith : 0≤scale w),
      mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) c), t,
      mul_nonneg (by linarith : 0≤r-1) (Nat.cast_nonneg (α:=ℝ) x)]
  have e : (x:ℝ)<2^(h+1) := by exact_mod_cast s
  by_contra! n
  have m : (x:ℝ)+2^(h+1-w) ≤ y := by
    exact_mod_cast (show x+2^(h+1-w)≤y by have := Nat.two_pow_pos (h+1-w);omega)
  have g := mul_le_mul_of_nonneg_left m (show 0≤scale w*(r-1) from
    mul_nonneg (by linarith) (by linarith))
  have t : scale w*2^(h+1-w)=16*(2:ℝ)^(h+1) := by
    unfold scale
    rw [← pow_add,show w+4+(h+1-w)=4+(h+1) by omega,pow_add];norm_num
  have j := mul_lt_mul_of_pos_left e (by linarith : 0<r-1)
  linarith only [b,d,f,g,congrArg (fun z => z*(r-1)) t,j,
    mul_nonneg (by linarith : 0≤r-1) (Nat.cast_nonneg (α:=ℝ) x)]
#print axioms close
end
end GuardDigitRatio

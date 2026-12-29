import FuseRoot
namespace FuseDrift
open FuseState FuseRoot
noncomputable section

def base (h : ℕ) : ℝ := h + 1000000*(300-(h+300)*p^h)
def cost (h : ℕ) (c : ℤ) := a^h*root c + 2*p^h*(depth h c:ℝ)
def V (w : State) := base w.1 + cost w.1 w.2

theorem lower (h : ℕ) : (h:ℝ) ≤ base h := by
  have t : ((h:ℝ)+300)*p^h ≤ 300 := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      rw [pow_succ,Nat.cast_succ]
      have u := pow_pos pp h
      unfold p at *
      linarith only [u,ih,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) u.le]
  unfold base
  linarith only [t]

theorem bound (h : ℕ) (c : ℤ) : (h:ℝ)+a^h*root c ≤ V (h,c) := by
  change _ ≤ base h + cost h c
  unfold cost
  have l := lower h
  have v := pp
  linarith only [l,show 0 ≤ 2*p^h*(depth h c:ℝ) by positivity]

theorem concave (h : ℕ) :
    base (h+2)+base h+(8*h+20)*p^h ≤ 2*base (h+1) := by
  unfold base
  rw [pow_succ p (h+1),pow_succ p h]
  push_cast
  have u := pow_pos pp h
  unfold p at *
  linarith only [u,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) u.le]

theorem surcharge (h : ℕ) (c : ℤ) : 2*p^h*(depth h c:ℝ) ≤ 4*h*p^h := by
  have t : (depth h c:ℝ) ≤ 2*h := by exact_mod_cast FuseState.le h c
  linarith only [mul_le_mul_of_nonneg_left t (pow_pos pp h).le]

theorem even (h : ℕ) (c : ℤ) (u : c%2=0) :
    V (lo (h,c)) + V (hi (h,c)) ≤ 2*V (h,c) := by
  simp only [V,lo,hi,u,if_true,cost]
  have v := rootPos c
  cases h with
  | zero =>
    have d (z : ℤ) : depth 0 z = 0 := by have := FuseState.le 0 z;omega
    simp only [pow_zero,one_mul,d,Nat.cast_zero,mul_zero,add_zero,Nat.cast_zero]
    linarith only [evenZero c u,evenLo c u,v]
  | succ h =>
    have j := fall (Nat.succ_pos h) u
    have f : (depth (h+1) (c/2):ℝ)+depth (h+1) ((3*c+1-3^(h+1))/2)+1 ≤
        2*(depth (h+1) c:ℝ) := by exact_mod_cast j
    have y := mul_le_mul_of_nonneg_left f (pow_pos pp (h+1)).le
    have aa := (pow_pos ap (h+1)).le
    linarith only [y,mul_le_mul_of_nonneg_left (evenLo c u) aa,
      mul_le_mul_of_nonneg_left (evenHi (h+1) c u) aa,error (h+1),
      mul_nonneg aa v,pow_pos pp (h+1)]

theorem oddCost (h : ℕ) (c : ℤ) (u : c%2≠0) :
    cost (h+2) ((3*c+1)/2) + cost h ((c-3^h)/2) ≤
      2*cost (h+1) c + (8*h+20)*p^h := by
  have l := surcharge (h+2) ((3*c+1)/2)
  have j := surcharge h ((c-3^h)/2)
  have e := mul_le_mul_of_nonneg_left (up c u) (pow_pos ap (h+2)).le
  have f := mul_le_mul_of_nonneg_left (down h c u) (pow_pos ap h).le
  have r := error h
  have b := pow_le_pow_left₀ ap.le (show a ≤ p by norm_num [a,p]) h
  have t := mul_nonneg (pow_pos ap h).le (rootPos c)
  have v := pow_pos pp h
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) v.le
  have y := mul_nonneg (pow_pos pp (h+1)).le (Nat.cast_nonneg (α:=ℝ) (depth (h+1) c))
  unfold cost
  simp only [pow_succ a,pow_succ p,Nat.cast_add,Nat.cast_ofNat] at l e y ⊢
  unfold p a at *
  linarith only [l,j,e,f,r,b,t,v,w,y]

theorem odd (h : ℕ) (c : ℤ) (u : c%2≠0) :
    V (lo (h+1,c)) + V (hi (h+1,c)) ≤ 2*V (h+1,c) := by
  simp only [V,lo,hi,if_neg u,Nat.succ_ne_zero,Nat.add_sub_cancel,if_false]
  linarith only [concave h,oddCost h c u]

def small (w : State) := w.1=0 ∧ root w.2 ≤ 10000000

theorem outside (w : State) (e : ¬small w) :
    V (lo w)+V (hi w) ≤ 2*V w := by
  obtain ⟨h,c⟩ := w
  by_cases u : c%2=0
  · exact even h c u
  cases h with
  | succ h => exact odd h c u
  | zero =>
    have t : 10000000 < root c := lt_of_not_ge fun f => e ⟨rfl,f⟩
    have l := surcharge 1 ((3*c+1)/2)
    have j := surcharge 1 ((1-3*c)/2)
    have d : depth 0 c = 0 := by have := FuseState.le 0 c;omega
    simp only [V,lo,hi,if_neg u,if_true,cost,base,d,a]
    norm_num [p] at j l ⊢
    linarith only [up c u,flip c u,t,j,l]

#print axioms outside
end
end FuseDrift

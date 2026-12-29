import FuseDelay
namespace FuseCharge
open Classical FuseState FuseRoot FuseDrift FuseDelay
noncomputable section
variable {H h : ℕ} {c : ℤ}

def waitTime (H : ℕ) (w : State) := bill H w.1 + 2*depth w.1 w.2
def work (H : ℕ) (w : State) := (H:ℝ)*V w + waitTime H w

theorem reduce (p : 0 < h) (a : h < H) :
    waitTime H (lo (h,c))+waitTime H (hi (h,c))+2 ≤ 2*waitTime H (h,c) := by
  by_cases u : c%2=0
  · simp only [waitTime,lo,hi,if_pos u]
    have f := fall p u
    omega
  cases h with
  | zero => omega
  | succ h =>
    simp only [waitTime,lo,hi,if_neg u,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [show h+1+1=h+2 by rfl]
    have y := bend (show h < H by omega)
    unfold fee at y
    have t := FuseDelay.cap (h+2) ((3*c+1)/2)
    have v := FuseDelay.cap h ((c-3^h)/2)
    omega

theorem floor (c : ℤ) (H : ℕ) : waitTime H (0,c) = 0 := by
  have d : depth 0 c = 0 := Nat.eq_zero_of_le_zero (by simpa using FuseState.le 0 c)
  simp [waitTime,bill,d]

theorem start (c : ℤ) (H : ℕ) (u : 0 < H) :
    work H (lo (0,c)) + work H (hi (0,c)) + 2 ≤
      2*work H (0,c) + if small (0,c) then 5000000*(H:ℝ) else 0 := by
  have d : depth 0 c = 0 := by have := FuseState.le 0 c;omega
  have r : 1 ≤ (H:ℝ) := by exact_mod_cast u
  have e : V (0,c) = root c := by simp [V,base,cost,d]
  have cut (b : ℝ) (g : b ≤ 2-root c/20) :
      (H:ℝ)*b ≤ if small (0,c) then 5000000*(H:ℝ) else 0 := by
    split
    · have v := rootPos c
      linarith only [mul_le_mul_of_nonneg_left (show b ≤ 5000000 by linarith) (Nat.cast_nonneg (α:=ℝ) H)]
    rename_i t
    have v : 10000000 < root c := lt_of_not_ge fun l => t ⟨rfl,l⟩
    have alt : b ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) alt
  by_cases v : c%2=0
  · have y : V (lo (0,c))+V (hi (0,c))+2 ≤ 2*V (0,c)+(2-root c/20) := by
      have t (j : ℤ) : V (0,j) = root j := by
        have j0 : depth 0 j = 0 := by have := FuseState.le 0 j;omega
        simp [V,cost,base,j0]
      simp only [lo,hi,v,if_true,t]
      linarith only [evenZero c v,evenLo c v,rootPos c]
    have j := cut (2-root c/20) (by linarith)
    have w : waitTime H (lo (0,c)) = 0 := by simp [lo,v,floor]
    have z : waitTime H (hi (0,c)) = 0 := by simp [hi,v,floor]
    unfold work
    rw [w,z,floor]
    push_cast
    linarith only [r,j,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) H)]
  have g (z : ℤ) : V (1,z) ≤ 2010010+4/7*root z := by
    have a : (depth 1 z:ℝ) ≤ 2 := by exact_mod_cast FuseState.le 1 z
    norm_num [V,cost,base,FuseRoot.a,FuseRoot.p]
    linarith only [a]
  have w (z : ℤ) : (waitTime H (1,z):ℝ) ≤ 26*H := by
    have t := FuseState.le 1 z
    have j := FuseDelay.upper H 1
    exact_mod_cast (show waitTime H (1,z) ≤ 26*H from by simp only [waitTime];omega)
  have y : V (lo (0,c))+V (hi (0,c))+54 ≤ 2*V (0,c)+(4030000-root c/2) := by
    rw [e]
    simp only [lo,hi,if_neg v,if_true]
    linarith only [g ((3*c+1)/2),g ((1-3*c)/2),up c v,flip c v,rootPos c]
  have j : (H:ℝ)*(4030000-root c/2) ≤ if small (0,c) then 5000000*(H:ℝ) else 0 := by
    split
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (rootPos c),r]
    rename_i t
    have z : 10000000 < root c := lt_of_not_ge fun l => t ⟨rfl,l⟩
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith
  have b : (waitTime H (lo (0,c)):ℝ) ≤ 26*H := by simp only [lo,if_neg v];exact w _
  have i : (waitTime H (hi (0,c)):ℝ) ≤ 26*H := by simp only [hi,if_neg v,if_true];exact w _
  unfold work
  rw [floor,Nat.cast_zero]
  linarith only [r,j,b,i,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) H)]

theorem step (H : ℕ) (w : State) (p : 0 < H) (u : w.1 < H) :
    work H (lo w) + work H (hi w) + 2 ≤
      2*work H w + if small w then 5000000*(H:ℝ) else 0 := by
  obtain ⟨h,c⟩ := w
  by_cases v : h=0
  · subst h;exact start c H p
  have t : ¬small (h,c) := fun e => v e.1
  have e : (waitTime H (lo (h,c)):ℝ) + waitTime H (hi (h,c))+2 ≤ 2*(waitTime H (h,c):ℝ) :=
    by exact_mod_cast reduce (c:=c) (Nat.pos_of_ne_zero v) u
  rw [if_neg t]
  unfold work
  linarith only [e,mul_le_mul_of_nonneg_left (outside (h,c) t) (Nat.cast_nonneg (α:=ℝ) H)]

theorem lower (H : ℕ) (w : State) : (H:ℝ)*w.1 ≤ work H w := by
  have e := FuseDrift.bound w.1 w.2
  have a := (le_add_of_nonneg_right (mul_nonneg (pow_pos ap w.1).le (rootPos w.2))).trans e
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg H)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem upper (H : ℕ) (w : State) (p : 0 < H) :
    work H w ≤ (H:ℝ)*(32*w.1+300000000+a^w.1*root w.2) := by
  obtain ⟨h,c⟩ := w
  have b : base h ≤ (h:ℝ)+300000000 := by
    unfold base
    linarith only [mul_nonneg (show 0 ≤ (h:ℝ)+300 by positivity) (pow_pos pp h).le]
  have t : 2*FuseRoot.p^h*(depth h c:ℝ) ≤ 4*h :=
    (surcharge h c).trans ((mul_le_mul_of_nonneg_left
      (pow_le_one₀ pp.le (by norm_num [FuseRoot.p])) (by positivity)).trans (mul_one _).le)
  have v : V (h,c) ≤ 5*h+300000000+a^h*root c := by
    simp only [V,cost]
    linarith only [b,t]
  have y : (waitTime H (h,c):ℝ) ≤ 26*(h:ℝ)*H := by
    have z := FuseDelay.upper H h
    have g := FuseState.le h c
    have j := Nat.le_mul_of_pos_right h p
    exact_mod_cast (show waitTime H (h,c) ≤ 26*h*H by simp only [waitTime];nlinarith)
  unfold work
  simp only
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) H),y,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (Nat.cast_nonneg (α:=ℝ) h)]
#print axioms step
end
end FuseCharge

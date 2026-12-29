import ActiveRank
namespace ActiveWalk
noncomputable section
def amp (c : ℤ) : ℝ := Real.sqrt (c.natAbs : ℝ)
def psi (s : S) : ℝ := (0.57:ℝ)^s.1 * amp s.2
def r : ℝ := 0.99
def u : ℝ := 0.995
theorem root {h : ℕ} {x c : ℤ} {k : ℕ} {a : ℝ}
    (e : 2*x.natAbs≤k*c.natAbs+3^h) (g : (k:ℝ)≤2*a^2) (p : 0≤a) :
    amp x ≤ a * amp c + (1.735:ℝ)^h := by
  have z : 2*(x.natAbs:ℝ)≤(k:ℝ)*(c.natAbs:ℝ)+3^h := by exact_mod_cast e
  have v := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) c.natAbs)
  have b : (3:ℝ)^h≤((1.735:ℝ)^h)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold amp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have w : 0≤a*Real.sqrt (c.natAbs:ℝ)*1.735^h := by positivity
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity)]
  linarith [sq_nonneg ((1.735:ℝ)^h)]

theorem small {h : ℕ} {x c : ℤ} (e : 2*x.natAbs≤c.natAbs+3^h) :
    amp x ≤ 0.71 * amp c + (1.735:ℝ)^h :=
  root (k:=1) (by simpa using e) (by norm_num) (by norm_num)
theorem big {h : ℕ} {x c : ℤ} (e : 2*x.natAbs≤3*c.natAbs+3^h) :
    amp x ≤ 1.23 * amp c + (1.735:ℝ)^h :=
  root (k:=3) e (by norm_num) (by norm_num)

theorem drift (s : S) :
    psi (L s)+psi (R s) ≤ 1.96 * psi s + 4*r^s.1 := by
  rcases s with ⟨h,c⟩
  have est : (0.57:ℝ)^h * 1.735^h≤r^h := by
    rw [← mul_pow];exact pow_le_pow_left₀ (by norm_num) (by norm_num [r]) _
  have pp : 0≤(0.57:ℝ)^h*amp c := by unfold amp;positivity
  have tp : 1≤(3:ℤ)^h := one_le_pow₀ (by norm_num)
  have cast : ((3^h:ℕ):ℤ)=3^h := by simp
  have od := three h
  have q : 0≤(0.57:ℝ)^h := by positivity
  have t : 0≤(0.57:ℝ)^h*1.735^h := by positivity
  by_cases z : c%2=0
  · have l := mul_le_mul_of_nonneg_left (small (x:=c/2) (c:=c) (h:=h) (by omega)) q
    have d := mul_le_mul_of_nonneg_left (big (x:=(3*c+1-3^h)/2) (c:=c) (h:=h) (by omega)) q
    simp only [L,R,z,if_true,psi]
    linarith
  have l := mul_le_mul_of_nonneg_left (big (x:=(3*c+1)/2) (c:=c) (h:=h) (by omega)) q
  cases h with
  | zero =>
    have d := big (x:=(1-3*c)/2) (c:=c) (h:=0) (by omega)
    simp only [L,R,z,if_false,if_true,psi,pow_zero,pow_one] at *
    linarith
  | succ j =>
    have m := three j
    have w : ((3^j:ℕ):ℤ)=3^j := by simp
    have v : (3:ℕ)^j≤3^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have d := mul_le_mul_of_nonneg_left (small (x:=(c-3^j)/2) (c:=c) (h:=j+1) (by omega)) q
    simp only [L,R,z,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel,psi]
    rw [pow_succ (0.57:ℝ) (j+1)]
    rw [pow_succ (0.57:ℝ) j] at *
    linarith
#print axioms drift
end
end ActiveWalk

import FuseTime
namespace FuseWarm
open FuseState FuseRoot FuseLimit FuseTime
noncomputable section

def gap (w : State) := a^w.1*root w.2
def q : ℝ := 49/50
def K (T : ℕ) : ℝ := 300000000+5000000*T

theorem contract (w : State) :
    gap (lo w)+gap (hi w) ≤ 2*(q*gap w+1) := by
  obtain ⟨h,c⟩ := w
  have r := rootPos c
  have v (j : ℕ) := (pow_pos ap j).le
  have t (j : ℕ) := (error j).trans (pow_le_one₀ pp.le (by norm_num [p]))
  by_cases u : c%2=0
  · simp only [gap,lo,hi,if_pos u,q]
    linarith only [mul_le_mul_of_nonneg_left (evenLo c u) (v h),
      mul_le_mul_of_nonneg_left (evenHi h c u) (v h),mul_nonneg (v h) r,t h]
  cases h with
  | zero =>
    simp only [gap,lo,hi,if_neg u,if_true,pow_one,pow_zero,one_mul,q,a]
    linarith only [up c u,flip c u,r]
  | succ h =>
    have f := mul_le_mul_of_nonneg_left (up c u) (v (h+2))
    have g := mul_le_mul_of_nonneg_left (down h c u) (v h)
    have l := pow_le_one₀ ap.le (by norm_num [a]) (n:=h)
    have y := t h
    have z := mul_nonneg (v h) r
    simp only [gap,lo,hi,if_neg u,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,q,pow_succ a] at f ⊢
    unfold a at *
    linarith only [f,g,l,y,z]

theorem second (w : State) :
    ((lo w).1:ℝ)^2+((hi w).1:ℝ)^2 ≤ 2*((w.1:ℝ)^2+1) := by
  obtain ⟨h,c⟩ := w
  by_cases u : c%2=0
  · simp only [lo,hi,if_pos u];linarith
  cases h with
  | zero => norm_num [lo,hi,u]
  | succ h =>
    simp only [lo,hi,if_neg u,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.cast_succ]
    linarith

def scale (t : ℕ) (w : State) := Real.sqrt ((w.1:ℝ)^2+t)

theorem smooth (t : ℕ) (w : State) :
    scale t (lo w)+scale t (hi w) ≤ 2*scale (t+1) w := by
  have e (j : ℕ) (v : State) : scale j v ^2 = (v.1:ℝ)^2+j := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (by unfold scale;positivity)
  have a := e (t+1) w
  rw [Nat.cast_succ] at a
  nlinarith only [e t (lo w),e t (hi w),a,second w,sq_nonneg (scale t (lo w)-scale t (hi w))]

theorem warm {T H : ℕ} (u : Ready T) (p : 0 < H) (t : ℕ) (w : State) :
    (H:ℝ)*miss (H*H+t) w ≤ K T + 32*scale t w + 50*(1-q^t) + q^t*gap w := by
  induction t generalizing w with
  | zero =>
    have g := tail u p w
    simp only [scale,Nat.cast_zero,add_zero,Real.sqrt_sq (Nat.cast_nonneg _),
      pow_zero,one_mul,sub_self,mul_zero,gap,K]
    linarith only [g]
  | succ t ih =>
    have y := mul_le_mul_of_nonneg_left (contract w) (show 0 ≤ q^t by unfold q;positivity)
    have e := ih (lo w)
    have f := ih (hi w)
    rw [←Nat.add_assoc,miss,pow_succ]
    unfold q at e f y ⊢
    linarith only [e,f,y,smooth t w]

def clock (H R : ℕ) := H*H+50*(R*R)
def price (T R : ℕ) := K T+51+256*(R:ℝ)

theorem wide {T H R : ℕ} (u : Ready T) (p : 0 < H) {h c : ℕ}
    (i : h ≤ R) (l : c ≤ 2^(R*R)) :
    (H:ℝ)*miss (clock H R) (h,c) ≤ price T R := by
  let t := 50*(R*R)
  have f : scale t (h,c) ≤ 8*R := by
    unfold scale t
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    have e : (h:ℝ)^2 ≤ (R:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast i) _
    nlinarith only [e,sq_nonneg (R:ℝ)]
  have b : gap (h,c) ≤ (2:ℝ)^(R*R) := by
    change a^h*root (c:ℤ) ≤ _
    apply (mul_le_of_le_one_left (rootPos _) (pow_le_one₀ ap.le (by norm_num [a]))).trans
    simp only [root,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have e : (1:ℝ) ≤ 2^(R*R) := one_le_pow₀ (by norm_num)
    exact (show (c:ℝ) ≤ 2^(R*R) by exact_mod_cast l).trans (by nlinarith)
  have j : q^t*gap (h,c) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left b (by unfold q;positivity)).trans
    unfold t
    rw [pow_mul,←mul_pow]
    exact pow_le_one₀ (by unfold q;positivity) (by norm_num [q])
  change (H:ℝ)*miss (H*H+t) (h,c) ≤ _
  unfold price
  linarith only [warm u p t (h,c),j,f,show 0 ≤ q^t by unfold q;positivity]
#print axioms wide
end
end FuseWarm

import ActiveDrift
namespace ActiveWalk
noncomputable section
def toll (s : S) : ℝ := 6 * r^s.1 * rank s.1 s.2
def arch (h : ℕ) : ℝ := 200000000 * (1-u^h)
def cost (s : S) : ℝ := toll s + arch s.1
theorem rp : 0 < r := by norm_num [r]
theorem up : 0 < u := by norm_num [u]
theorem ru (j : ℕ) : r^j≤u^j := pow_le_pow_left₀ rp.le (by norm_num [r,u]) _
theorem slow (j : ℕ) : ((j:ℝ)+2)*r^j≤200*u^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have a := ru j
    have b := pow_pos up j
    unfold r u at *
    linarith

theorem tollPos (s : S) : 0≤toll s := by unfold toll r;positivity
theorem archPos (h : ℕ) : 0≤arch h := by
  have g := pow_le_one₀ up.le (show u≤1 by norm_num [u]) (n:=h)
  unfold arch;linarith
theorem unit (j : ℕ) (c : ℤ) (k : ℕ) (l : j≤k) (b : k≤j+2) :
    toll (k,c) ≤ 2400*u^j := by
  have g : (rank k c:ℝ) ≤ 2*((j:ℝ)+2) := by exact_mod_cast (cap k c).trans (by omega : 2*k≤2*(j+2))
  have e : r^k ≤ r^j := pow_le_pow_of_le_one rp.le (by norm_num [r]) l
  unfold toll
  simp only
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤6)) g
    (by positivity) (by unfold r;positivity))
  linarith [slow j]

theorem pay (j : ℕ) (c : ℤ) :
    cost (L (j+1,c)) + cost (R (j+1,c)) + 6*r^(j+1) ≤ 2*cost (j+1,c) := by
  by_cases z : c%2=0
  · have f : (rank (j+1) (c/2):ℝ) + rank (j+1) ((3*c+1-3^(j+1))/2) + 1 ≤ 2*(rank (j+1) c:ℝ) :=
      by exact_mod_cast fall (Nat.succ_pos j) z
    have k := mul_le_mul_of_nonneg_left f (pow_pos rp (j+1)).le
    simp only [cost,toll,L,R,z,if_true]
    linarith
  · have left := unit j ((3*c+1)/2) (j+2) (by omega) (by omega)
    have right := unit j ((c-3^j)/2) j (by omega) (by omega)
    have pos := tollPos (j+1,c)
    have q : r^(j+1)≤u^j := (pow_le_pow_of_le_one rp.le (by norm_num [r]) (by omega : j≤j+1)).trans (ru j)
    have d : arch (j+2)+arch j+5000*u^j=2*arch (j+1) := by
      unfold arch;rw [pow_succ u (j+1),pow_succ u j];unfold u;ring
    simp only [L,R,z,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel,cost]
    linarith [pow_pos up j]

theorem zeroPay (c : ℤ) :
    cost (L (0,c)) + cost (R (0,c)) + 6 ≤ 500000000 := by
  have k (d : ℤ) (h : ℕ) (b : h≤2) : cost (h,d) ≤ 200002400 := by
    have a := unit 0 d h (by omega) b
    rw [pow_zero] at a
    simp only [cost,arch];linarith [pow_pos up h]
  have e (s : S) (b : s.1≤2) : cost s ≤ 200002400 := k s.2 s.1 b
  have v : (L (0,c)).1≤2 := by simp only [L];split <;> simp
  have w : (R (0,c)).1≤2 := by simp only [R,if_true];split <;> simp
  linarith [e _ v,e _ w]
def price (s : S) : ℝ := if s=dead then 0 else r^s.1
theorem capital : ∃ V : S → ℝ, ∀ s, 0≤V s ∧ mean V s + price s ≤ V s := by
  obtain ⟨f,h,g⟩ := reserve (20000000000^2)
  let V (s : S) := psi s + cost s + 250000000*f s
  refine ⟨V,fun s => ?_⟩
  have p : 0≤psi s := by unfold psi amp;positivity
  have q : 0≤cost s := add_nonneg (tollPos s) (archPos _)
  have a := h s
  refine ⟨by unfold V;linarith [a.1],?_⟩
  by_cases z : s=dead
  · subst s;simp only [mean,show L dead=dead by decide,show R dead=dead by decide,price,if_true];linarith
  have w := drift s
  have b := a.2
  unfold mean at b
  rw [price,if_neg z,mean]
  unfold V
  rcases s with ⟨_|j,c⟩
  · simp only [pow_zero] at *
    by_cases t : c.natAbs≤20000000000^2
    · have k := g c (by intro e;subst c;exact z rfl) t
      unfold mean at k
      linarith [zeroPay c]
    · have t' : (20000000000:ℝ)^2≤(c.natAbs:ℝ) := by exact_mod_cast (le_of_not_ge t)
      have e : (20000000000:ℝ)≤psi (0,c) := by
        simp only [psi,amp,pow_zero,one_mul]
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr t'
      linarith [zeroPay c]
  · simp only at *
    linarith [pay j c]
#print axioms pay
#print axioms capital
end
end ActiveWalk

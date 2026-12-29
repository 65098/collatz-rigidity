import ActiveLow
namespace ActiveWalk
noncomputable section
def level (s : S) : ℝ := s.1
def height (b : Budget) (s : S) := level s + b.V s
def peak : S := (0,1)
theorem stable (b : Budget) (s : S) : mean (height b) s≤height b s := by
  have p : mean level s≤level s+price s := by
    by_cases e : s=dead
    · subst s;rw [mean,show L dead=dead by decide,show R dead=dead by decide];simp [price]
    rw [price,if_neg e]
    rcases s with ⟨_|j,c⟩
    · simp only [mean,L,R,level,pow_zero,if_true];split <;> simp
    · have v := pow_pos rp (j+1)
      simp only [mean,L,R,level,Nat.succ_ne_zero,if_false]
      split <;> simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] <;> linarith
  have u := b.payOne s
  unfold mean at *
  unfold height;linarith
theorem ampPos (s : S) : 0≤psi s := by unfold psi amp;positivity
theorem livePos (s : S) : 0≤live s := by unfold live;split <;> norm_num

def liftCost (b : Budget) (H : ℕ) (s : S) := 50*psi s + (b.B+100)*charge b H s
theorem liftFree (b : Budget) (H : ℕ) (s : S) : 0≤liftCost b H s :=
  add_nonneg (mul_nonneg (by norm_num) (ampPos s))
    (mul_nonneg (by linarith [b.pos]) (fee b H s).1)
theorem rootCost (b : Budget) (H : ℕ) (p : 1≤H) :
    liftCost b H peak ≤ (50+(b.B+100)*64*b.V peak)*(H:ℝ)^2 := by
  have d : low H peak=0 := by
    have v : rank 0 1=0 := Nat.eq_zero_of_le_zero (cap 0 1)
    simp [low,curve,width,stay,peak,v]
  have a : psi peak=1 := by simp [psi,peak,amp]
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have w : (width H)^2 ≤ 4*(H:ℝ)^2 := by unfold width;nlinarith
  have t := mul_le_mul_of_nonneg_right w
    (mul_nonneg (show 0≤b.B+100 by linarith [b.pos]) (b.free peak))
  unfold liftCost charge
  rw [d,a];linarith [one_le_pow₀ e (n:=2)]

theorem payDrift (s : S) : 50*mean psi s+psi s≤50*psi s +100*live s := by
  by_cases e : s=dead
  · subst s;rw [mean,show L dead=dead by decide,show R dead=dead by decide]
    simp [psi,amp,live,dead]
  rw [live,if_neg e,mean]
  linarith [drift s,pow_le_one₀ rp.le (by norm_num [r] : r≤1) (n:=s.1)]
theorem raw (H : ℕ) (s : S) : (H:ℝ)*live s≤H*flag H s+level s := by
  have t : 0≤level s := by unfold level;positivity
  by_cases e : s=dead
  · subst s;simp [level,live,flag,dead]
  by_cases z : s.1≤H
  · simp [live,flag,e,z,t]
  have f : (H:ℝ)≤level s := by unfold level;exact_mod_cast (le_of_not_ge z)
  simpa [live,flag,e,z] using f

theorem bridge (b : Budget) (H : ℕ) (s : S) :
    (H:ℝ)*(psi s+b.B*live s) ≤ H*(liftCost b H s-mean (liftCost b H) s)+(b.B+100)*height b s := by
  have g := mul_le_mul_of_nonneg_left (raw H s) (show 0≤b.B+100 by linarith [b.pos])
  have j := mul_le_mul_of_nonneg_left (b.free s) (show 0≤b.B+100 by linarith [b.pos])
  have z := mul_le_mul_of_nonneg_left (fee b H s).2 (show 0≤b.B+100 by linarith [b.pos])
  have t := payDrift s
  unfold mean at z t
  have a : psi s+b.B*live s≤liftCost b H s-mean (liftCost b H) s+(b.B+100)*(live s-flag H s) := by
    unfold mean liftCost;linarith
  unfold height
  linarith [mul_le_mul_of_nonneg_left a (by positivity : 0≤(H:ℝ))]

theorem chargeMax (b : Budget) (k : ℕ) (s : S) :
    charge b k s ≤ 30*width k^3*(psi s+b.B*live s) := by
  have v : width k ^ 2 ≤ width k ^ 3 := pow_le_pow_right₀ (wp k) (by decide)
  have e := mul_le_mul_of_nonneg_right v (b.free s)
  have a : live s≤psi s+b.B*live s := by
    linarith [mul_le_mul_of_nonneg_right b.pos (livePos s),ampPos s]
  have y : 0≤width k^3 := by unfold width;positivity
  unfold charge
  linarith [(lowBound k s).2,mul_le_mul_of_nonneg_left a y,mul_le_mul_of_nonneg_left (b.capOne s) y]
#print axioms bridge
end
end ActiveWalk

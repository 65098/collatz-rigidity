import ActiveReserve
namespace ActiveWalk
noncomputable section
def width (k : ℕ) : ℝ := k+1
def curve (k h : ℕ) : ℝ := width k * (width k+1) -
  ((k+1-h:ℕ):ℝ) * (((k+1-h:ℕ):ℝ)+1)
def stay (k : ℕ) (s : S) : ℝ := if s.1≤k then 2*rank s.1 s.2 else 0
def low (k : ℕ) (s : S) := 5*width k * curve k s.1 + stay k s
theorem wp (k : ℕ) : 1≤width k := by unfold width;linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem cv (k h : ℕ) : 0≤curve k h ∧ curve k h≤2*(width k)^2 := by
  have p : ((k+1-h:ℕ):ℝ)≤width k := by unfold width;exact_mod_cast Nat.sub_le (k+1) h
  have q : 0≤((k+1-h:ℕ):ℝ) := by positivity
  unfold curve;constructor <;> nlinarith [wp k]
theorem bend (k j : ℕ) (p : j≤k) :
    curve k (j+2)+curve k j+2=2*curve k (j+1) := by
  unfold curve
  by_cases z : j=k
  · subst j;rw [show k+1-(k+2)=0 by omega,show k+1-k=1 by omega,Nat.sub_self];push_cast;ring
  rw [show k+1-j=(k+1-(j+2))+2 by omega,show k+1-(j+1)=(k+1-(j+2))+1 by omega]
  push_cast;ring
theorem st (k : ℕ) (s : S) : 0≤stay k s ∧ stay k s≤4*width k := by
  unfold stay width;split
  · constructor
    · positivity
    · exact_mod_cast (show 2*rank s.1 s.2≤4*(k+1) by have := cap s.1 s.2;omega)
  · simp;positivity
theorem lowBound (k : ℕ) (s : S) :
    0≤low k s ∧ low k s≤14*(width k)^3*live s := by
  have a := st k s
  have p := wp k
  have w := cv k s.1
  unfold low
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) w.1) a.1
  by_cases z : s=dead
  · subst s
    have v : rank 0 0=0 := Nat.eq_zero_of_le_zero (cap 0 0)
    simp [live,stay,curve,width,dead,v]
  rw [live,if_neg z]
  have q : width k≤width k^3 := by simpa using pow_le_pow_right₀ p (by decide : 1≤3)
  linarith [mul_le_mul_of_nonneg_left w.2 (by linarith : 0≤width k)]
theorem lowPositive (k j : ℕ) (c : ℤ) :
    mean (low k) (j+1,c) + flag k (j+1,c) ≤ low k (j+1,c) := by
  have p := wp k
  by_cases z : c%2=0
  · simp only [mean,L,R,z,if_true,low,stay,flag,dead,ne_eq,Prod.mk.injEq,Nat.succ_ne_zero,
      false_and,not_false_eq_true,true_and]
    by_cases e : j+1≤k
    · simp only [if_pos e]
      have f : (rank (j+1) (c/2):ℝ) + rank (j+1) ((3*c+1-3^(j+1))/2) + 1 ≤ 2*(rank (j+1) c:ℝ) :=
        by exact_mod_cast fall (Nat.succ_pos j) z
      linarith
    · simp only [if_neg e];linarith
  · simp only [mean,L,R,z,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel,low]
    by_cases t : j≤k
    · have a := (st k (j+2,(3*c+1)/2)).2
      have b := (st k (j,(c-3^j)/2)).2
      have d := (st k (j+1,c)).1
      have f : flag k (j+1,c)≤1 := by unfold flag;split <;> norm_num
      linarith [congrArg (fun x => width k*x) (bend k j t)]
    · have q (l : ℕ) (b : j≤l) (d : ℤ) : stay k (l,d)=0 := if_neg (show ¬ l≤k by omega)
      have e (l : ℕ) (b : j≤l) : curve k l=width k*(width k+1) := by
        simp [curve,show k+1-l=0 by omega]
      rw [q _ (by omega),q j (by omega),q _ (by omega),e _ (by omega),e j (by omega),e _ (by omega)]
      rw [flag,if_neg (by simp;omega)];linarith

theorem lowPay (k : ℕ) (s : S) :
    mean (low k) s+flag k s≤low k s+16*(width k)^2*price s := by
  rcases s with ⟨_|j,c⟩
  · have a (x : S) (w : x.1≤1) : low k x≤14*(width k)^2 := by
      have q : curve k x.1≤2*width k := by
        rcases (show x.1=0 ∨ x.1=1 by omega) with v|v
        · simp [v,curve,width];linarith [Nat.cast_nonneg (α:=ℝ) k]
        · rw [v];simp [curve,width];linarith
      have t := mul_le_mul_of_nonneg_left q (show 0≤width k by linarith [wp k])
      unfold low;nlinarith [(st k x).2,wp k]
    by_cases e : ((0,c):S)=dead
    · rw [e,mean,show L dead=dead by decide,show R dead=dead by decide]
      simp [price,flag]
    rw [mean,price,if_neg e]
    simp only [pow_zero]
    have u := a (L (0,c)) (by simp only [L];split <;> simp)
    have v := a (R (0,c)) (by simp only [R,if_true];split <;> simp)
    have w : flag k (0,c)≤1 := by unfold flag;split <;> norm_num
    nlinarith [(lowBound k (0,c)).1,wp k]
  · apply le_trans (lowPositive _ _ _)
    exact le_add_of_nonneg_right (by unfold price r;split <;> positivity)

def charge (b : Budget) (k : ℕ) (s : S) := low k s + 16*(width k)^2*b.V s
theorem fee (b : Budget) (k : ℕ) (s : S) :
    0≤charge b k s ∧ mean (charge b k) s+flag k s≤charge b k s := by
  constructor
  · exact add_nonneg (lowBound _ _).1 (mul_nonneg (by positivity) (b.free _))
  · have h := mul_le_mul_of_nonneg_left (b.payOne s) (by positivity : 0≤16*width k^2)
    have t := lowPay k s
    unfold mean at *
    unfold charge
    linarith
#print axioms fee
end
end ActiveWalk

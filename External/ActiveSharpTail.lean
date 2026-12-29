import ActiveSquare
namespace ActiveWalk.Sharp
noncomputable section
def liftCost (b : Budget) (H : ℕ) (s : S) := 50*psi s + (b.B+100)*charge b H s
theorem liftFree (b : Budget) (H : ℕ) (s : S) : 0≤liftCost b H s :=
  add_nonneg (mul_nonneg (by norm_num) (ampPos s))
    (mul_nonneg (by linarith [b.pos]) (fee b H s).1)
theorem rootCost (b : Budget) (H : ℕ) (p : 1≤H) :
    liftCost b H peak ≤ (50+(b.B+100)*28*b.V peak)*(H:ℝ) := by
  have c := capCharge b H peak
  have a : psi peak=1 := by simp [psi,peak,amp]
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have w : cost H ≤ 28*(H:ℝ) := by
    have t := (capCost H).2
    unfold width at t;linarith
  have t := mul_le_mul_of_nonneg_right w (b.free peak)
  simp only [show peak.1=0 from rfl,min_eq_left (Nat.zero_le H),Nat.cast_zero,add_zero] at c
  unfold liftCost
  rw [a]
  linarith [mul_le_mul_of_nonneg_left (c.trans t) (show 0≤b.B+100 by linarith [b.pos])]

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

def scale (b : Budget) : ℝ := 14*(50+(b.B+100)*28*b.V peak+(b.B+100)*height b peak)
theorem scalePos (b : Budget) : 0≤scale b := by
  have p := b.free peak
  have q : 0≤b.B := by linarith [b.pos]
  unfold scale height level;positivity
theorem atSquare (b : Budget) (k H : ℕ) (p : 1≤H) :
    (H:ℝ)*tree (charge b k) (H^2) peak ≤ scale b*width k^2 := by
  let a := 14*width k^2
  have ap : 0≤a := by unfold a width;positivity
  let g (s : S) := a*H*liftCost b H s
  let z (s : S) := a*(b.B+100)*height b s
  have g0 (s) : 0≤g s := mul_nonneg (mul_nonneg ap (by positivity)) (liftFree _ _ _)
  have hf (s) : mean (charge b k) s ≤ charge b k s := by
    have e : 0≤flag k s := by unfold flag;split <;> norm_num
    linarith [(fee b k s).2]
  have hz (s) : mean z s≤z s := by
    have e := mul_le_mul_of_nonneg_left (stable b s)
      (mul_nonneg ap (show 0≤b.B+100 by linarith [b.pos]))
    unfold mean at *;unfold z;linarith only [e]
  have link (s) : (H:ℝ)*charge b k s ≤ g s-mean g s+z s := by
    have j := mul_le_mul_of_nonneg_left (bridge b H s) ap
    have l := mul_le_mul_of_nonneg_left (chargeMax b k s) (show 0≤(H:ℝ) by positivity)
    unfold mean at *
    unfold g z
    change (H:ℝ)*charge b k s ≤ (H:ℝ)*(a*_) at l
    linarith only [j,l]
  have w := trade (by positivity) g0 hf hz link (H^2) peak
  push_cast at w
  have m := mul_le_mul_of_nonneg_left (rootCost b H p) (mul_nonneg ap (show 0≤(H:ℝ) by positivity))
  have h : 0<(H:ℝ) := by exact_mod_cast p
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  unfold g z at w
  unfold a at w m
  unfold scale
  linarith only [w,m]

theorem spend (b : Budget) (k n : ℕ) (s : S) :
    ∑ i ∈ Finset.range n, tree (flag k) i s ≤ charge b k s := by
  induction n generalizing s with
  | zero => simpa using (fee b k s).1
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [tree,mean,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    rw [← div_eq_mul_inv]
    have a := (fee b k s).2
    unfold mean at a
    linarith [ih (L s),ih (R s)]
theorem delay (b : Budget) (k n t : ℕ) (s : S) :
    ∑ i ∈ Finset.range n, tree (flag k) (t+i) s ≤ tree (charge b k) t s := by
  induction t generalizing s with
  | zero => simpa only [Nat.zero_add,tree] using spend b k n s
  | succ t ih =>
    simp only [Nat.succ_add,tree,mean,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    linarith [ih (L s),ih (R s)]

theorem tail (b : Budget) (k H n : ℕ) (p : 1≤H) :
    (H:ℝ)*(∑ i ∈ Finset.range n, rate k (H^2+i))≤scale b*width k^2 := by
  apply le_trans _ (atSquare b k H p)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [event];exact delay b k n _ peak
#print axioms tail
end
end ActiveWalk.Sharp


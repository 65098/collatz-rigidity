import ActiveTime
namespace ActiveWalk
noncomputable section
theorem decay {f : S → ℝ} (h : ∀ s, mean f s≤f s) (n : ℕ) (s : S) :
    tree f n s≤f s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ (h s)
    rw [tree,mean,mean];linarith [ih (L s),ih (R s)]
theorem trade {f g z : S → ℝ} {A : ℝ} (p : 0≤A) (q : ∀ s, 0≤g s)
    (u : ∀ s, mean f s≤f s) (v : ∀ s, mean z s≤z s)
    (t : ∀ s, A*f s≤g s-mean g s+z s) (n : ℕ) (s : S) :
    n*A*tree f n s ≤ g s+n*z s := by
  induction n generalizing s with
  | zero => simpa using q s
  | succ n ih =>
    have b := mul_le_mul_of_nonneg_left (decay u (n+1) s) p
    have d := mul_le_mul_of_nonneg_left (v s) (show 0≤(n:ℝ) by positivity)
    have e := t s
    rw [Nat.cast_succ,tree] at *
    unfold mean at b d e ⊢
    linarith only [ih (L s),ih (R s),b,d,e]

def scale (b : Budget) : ℝ := 30*(50+(b.B+100)*64*b.V peak+(b.B+100)*height b peak)
theorem scalePos (b : Budget) : 0≤scale b := by
  have p := b.free peak
  have q : 0≤b.B := by linarith [b.pos]
  unfold scale height level;positivity
theorem atCube (b : Budget) (k H : ℕ) (p : 1≤H) :
    (H:ℝ)*tree (charge b k) (H^3) peak ≤ scale b*width k^3 := by
  let a := 30*width k^3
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
  have w := trade (by positivity) g0 hf hz link (H^3) peak
  push_cast at w
  have m := mul_le_mul_of_nonneg_left (rootCost b H p) (mul_nonneg ap (show 0≤(H:ℝ) by positivity))
  have h : 0<(H:ℝ) := by exact_mod_cast p
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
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
    (H:ℝ)*(∑ i ∈ Finset.range n, rate k (H^3+i))≤scale b*width k^3 := by
  apply le_trans _ (atCube b k H p)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [event];exact delay b k n _ peak
#print axioms tail
end
end ActiveWalk

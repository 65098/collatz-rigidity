import ActiveSlice
namespace ActiveWalk.Sharp
noncomputable section
def charge (b : Budget) : ℕ → S → ℝ
  | 0 => b.V
  | k+1 => fun s => charge b k s + slice (k+1) s + wt (k+1)*b.V s

theorem fee (b : Budget) (k : ℕ) (s : S) :
    0≤charge b k s ∧ mean (charge b k) s+flag k s≤charge b k s := by
  induction k with
  | zero =>
    have a : flag 0 s ≤ price s := by
      by_cases z : s=dead
      · subst s;simp [flag,price]
      by_cases e : s.1=0
      · simp [flag,price,e,z]
      simp only [price,if_neg z,flag,if_neg (show ¬(s≠dead ∧ s.1≤0) by omega)]
      exact (pow_pos rp _).le
    exact ⟨b.free s,le_trans (add_le_add_right a _) (b.payOne s)⟩
  | succ k ih =>
    have w := mul_le_mul_of_nonneg_left (b.payOne s) (wtPos (k+1))
    have u := tollStep k s
    constructor
    · exact add_nonneg (add_nonneg ih.1 (bounds k s).1) (mul_nonneg (wtPos _) (b.free s))
    · unfold mean at *
      simp only [charge]
      linarith [ih.2]

def cost (k : ℕ) : ℝ := 1+4*total k+2*k
theorem capCost (k : ℕ) : 0≤cost k ∧ cost k≤14*width k := by
  have z : (total k:ℝ)≤3*k := by exact_mod_cast sumV k
  unfold cost width
  exact ⟨by positivity,by linarith⟩
theorem capCharge (b : Budget) (k : ℕ) (s : S) :
    charge b k s≤cost k*(b.V s+min s.1 k) := by
  induction k with
  | zero => simp [charge,cost,total]
  | succ k ih =>
    have l : cost (k+1)=cost k+wt (k+1) := by
      unfold cost wt;rw [add];push_cast;ring
    have q : ((min s.1 k:ℕ):ℝ)≤min s.1 (k+1) := by exact_mod_cast min_le_min_left s.1 (Nat.le_succ k)
    have h := mul_le_mul_of_nonneg_left q (capCost k).1
    have f := (bounds k s).2
    unfold baseline at f
    rw [charge,l]
    linarith
theorem chargeMax (b : Budget) (k : ℕ) (s : S) :
    charge b k s ≤ 14*width k^2*(psi s+b.B*live s) := by
  let W := psi s+b.B*live s
  have u : live s≤W := by unfold W;linarith [mul_le_mul_of_nonneg_right b.pos (livePos s),ampPos s]
  have a : ((min s.1 k:ℕ):ℝ) ≤ k*live s := by
    by_cases e : s=dead
    · subst s;simp [dead,live]
    rw [live,if_neg e,mul_one];exact_mod_cast min_le_right _ _
  have c : b.V s+min s.1 k ≤ width k*W := by
    have e : b.V s ≤ W := b.capOne s
    unfold width;linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)]
  apply le_trans (capCharge b k s)
  apply le_trans (mul_le_mul (capCost k).2 c (add_nonneg (b.free _) (by positivity))
    (by unfold width;positivity))
  unfold W;exact le_of_eq (by ring)
#print axioms fee
#print axioms chargeMax
end
end ActiveWalk.Sharp

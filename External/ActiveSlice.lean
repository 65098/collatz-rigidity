import ActiveValuation
namespace ActiveWalk.Sharp
noncomputable section
def wt (j : ℕ) : ℝ := 4*v j + 2
def baseline (j h : ℕ) : ℝ := wt j * min h j
def slice (j : ℕ) (s : S) := baseline j s.1 -
    if s.1=j then 2*((v j : ℝ)-rank s.1 s.2) else 0

theorem wtPos (j : ℕ) : 0≤wt j := by unfold wt;positivity
theorem bounds (k : ℕ) (s : S) : 0≤slice (k+1) s ∧ slice (k+1) s≤baseline (k+1) s.1 := by
  unfold slice;split
  · rename_i e
    have q : (rank s.1 s.2:ℝ)≤v (k+1) := by rw [e];exact_mod_cast rankV _ _
    rw [e] at q
    rw [e,baseline,min_self]
    have t : (1:ℝ)≤(↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
    have g := mul_le_mul_of_nonneg_left t (wtPos (k+1))
    unfold wt at *
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (rank (k+1) s.2)]
  · rw [sub_zero];exact ⟨mul_nonneg (wtPos _) (by positivity),le_rfl⟩

theorem tollStep (k : ℕ) (s : S) : mean (slice (k+1)) s+flag (k+1) s ≤
    slice (k+1) s+flag k s+wt (k+1)*price s := by
  have y : 0≤wt (k+1)*price s := mul_nonneg (wtPos _) (by
    unfold price;split;exact le_rfl;exact (pow_pos rp _).le)
  by_cases z : s=dead
  · subst s;rw [mean,show L dead=dead by decide,show R dead=dead by decide];simp [flag,price]
  rw [flag,flag,price,if_neg z]
  simp only [z,ne_eq,not_false_eq_true,true_and]
  have q : mean (slice (k+1)) s≤(baseline (k+1) (L s).1+baseline (k+1) (R s).1)/2 := by
    unfold mean;linarith [(bounds k (L s)).2,(bounds k (R s)).2]
  rw [price,if_neg z] at y
  rcases s with ⟨_|j,c⟩
  · have a (h : ℕ) (l : h≤1) : baseline (k+1) h≤wt (k+1) := by
      have p : ((min h (k+1):ℕ):ℝ)≤1 := by exact_mod_cast (show min h (k+1)≤1 by omega)
      simpa [baseline] using mul_le_mul_of_nonneg_left p (wtPos (k+1))
    have u := a (L (0,c)).1 (by simp only [L];split <;> simp)
    have w := a (R (0,c)).1 (by simp only [R,if_true];split <;> simp)
    simp only [Nat.zero_le,if_true,pow_zero]
    linarith [(bounds k (0,c)).1]
  simp only at *
  by_cases e : j=k
  · subst j
    rw [if_pos (le_refl _),if_neg (by omega : ¬ k+1≤k)]
    by_cases v0 : c%2=0
    · have f : (rank (k+1) (c/2):ℝ) + rank (k+1) ((3*c+1-3^(k+1))/2) + 1 ≤ 2*(rank (k+1) c:ℝ) :=
        by exact_mod_cast fall (Nat.succ_pos k) v0
      simp only [mean,L,R,v0,if_true,slice]
      linarith
    · simp only [L,R,v0,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel,baseline,
        min_eq_right (by omega : k+1≤k+2),min_eq_left (by omega : k≤k+1)] at q
      simp only [slice,if_true,baseline,min_self,Nat.cast_succ] at q ⊢
      unfold wt at *
      linarith [Nat.cast_nonneg (α:=ℝ) (rank (k+1) c)]
  have d : (if j+1≤k+1 then (1:ℝ) else 0)=(if j+1≤k then (1:ℝ) else 0) := by
    split <;> split <;> first | rfl | omega
  rw [d,slice,if_neg (by simp;omega : ¬ ((j+1,c):S).1=k+1)]
  simp only [L,R,Nat.succ_ne_zero,if_false] at q
  by_cases b : c%2=0
  · simp only [b,if_true] at q;linarith
  simp only [b,if_false,Nat.add_sub_cancel,baseline] at q
  unfold baseline
  rcases lt_or_gt_of_ne e with a|a
  · simp only [min_eq_left (by omega : j+2≤k+1),min_eq_left (by omega : j+1≤k+1),
      min_eq_left (by omega : j≤k+1),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at q ⊢
    linarith
  · simp only [min_eq_right (by omega : k+1≤j+2),min_eq_right (by omega : k+1≤j+1),
      min_eq_right (by omega : k+1≤j)] at q ⊢
    linarith
#print axioms tollStep
end
end ActiveWalk.Sharp

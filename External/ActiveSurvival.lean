import ActiveQuarter
namespace ActiveWalk
noncomputable section
theorem liveFalls (s : S) : mean live s ≤ live s := by
  by_cases e : s=dead
  · subst s;rw [mean,show L dead=dead by decide,show R dead=dead by decide];linarith
  have a (y : S) : live y≤1 := by unfold live;split <;> norm_num
  rw [live,if_neg e,mean];linarith [a (L s),a (R s)]
theorem survival (D : Budget) (H : ℕ) (p : 1≤H) :
    H * tree live (H^2) peak ≤ 29*D.V peak := by
  let g (s) := (H:ℝ)*Sharp.charge D H s
  have l (s) : 0≤g s := mul_nonneg (Nat.cast_nonneg _) (Sharp.fee D H s).1
  have d (s) : (H:ℝ)*live s ≤ g s-mean g s+height D s := by
    have u := mul_le_mul_of_nonneg_left (Sharp.fee D H s).2 (Nat.cast_nonneg (α:=ℝ) H)
    unfold mean at *
    unfold g height
    linarith [raw H s,D.free s]
  have w := trade (Nat.cast_nonneg _) l liveFalls (stable D) d (H^2) peak
  have c := Sharp.capCharge D H peak
  simp only [show peak.1=0 from rfl,min_eq_left (Nat.zero_le H),Nat.cast_zero,add_zero] at c
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have k : Sharp.cost H ≤ 28*(H:ℝ) := by
    have t := (Sharp.capCost H).2;unfold width at t;linarith
  have m := mul_le_mul_of_nonneg_left (c.trans (mul_le_mul_of_nonneg_right k (D.free peak)))
    (Nat.cast_nonneg (α:=ℝ) H)
  have z : height D peak=D.V peak := by simp [height,level,peak]
  rw [z,Nat.cast_pow] at w
  unfold g at w
  apply le_of_mul_le_mul_left _ (pow_pos (show 0<(H:ℝ) by linarith) 2)
  linarith only [m,w]
theorem allBad : ∃ C : ℝ, 0≤C ∧ ∀ H : ℕ, 1≤H →
    H * ((PrimitiveRoots.tally (SummitResidue.Bad (H^2)) (2^(H^2)):ℝ)/2^(H^2)) ≤ C := by
  obtain ⟨D⟩ := existsBudget
  refine ⟨29*D.V peak,mul_nonneg (by norm_num) (D.free _),?_⟩
  intro H p
  have u (x n : ℕ) : Clock24.odds x n≤n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Clock24.odds];omega
  have y (n : ℕ) : SummitResidue.Bad n=AdjacentSmall.active n n := by
    funext x;apply propext
    simp only [AdjacentSmall.active,AdjacentSmall.gap]
    exact ⟨fun e => ⟨e,by have := u x n;have := u (x+1) n;omega⟩,And.left⟩
  have z (m n : ℕ) (s : S) : tree (flag m) n s≤tree live n s := by
    induction n generalizing s with
    | zero =>
      by_cases f : s=dead
      · subst s;simp [tree,flag,live]
      simp only [tree,live,if_neg f,flag];split <;> norm_num
    | succ n ih => rw [tree,tree,mean,mean];linarith [ih (L s),ih (R s)]
  rw [y]
  change H * rate (H^2) (H^2) ≤ _
  rw [event]
  exact (mul_le_mul_of_nonneg_left (z _ _ _) (Nat.cast_nonneg _)).trans (survival D H p)
#print axioms allBad
end
end ActiveWalk

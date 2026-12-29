import RecordEncode

/-! Every block longer than the initial all-ones binary suffix loses
at least one maximal growth step. The block lengths can be doubled. -/
namespace FloorGrowthLoss
open Q1Retention PeriodSpine RecordEncode
variable {x L q t : ℕ}

theorem step (o : x%2=1) : 2*(S x+1)=3*(x+1) ∨ S x ≤ x := by
  obtain ⟨l,e⟩ := digit_spec o
  by_cases a : digit x=1
  · rw [a,pow_one] at e
    exact Or.inl (by omega)
  have w : 4*S x ≤ 3*x+1 :=
    (Nat.mul_le_mul_right (S x) (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 2≤digit x))).trans e.le
  exact Or.inr (by omega)

theorem upper (o : x%2=1) (t : ℕ) :
    (S^[t] x:ℝ)+1 ≤ (3/2:ℝ)^t*((x:ℝ)+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : (2:ℝ)*((S (S^[t] x):ℝ)+1) ≤ 3*((S^[t] x:ℝ)+1) := by
      exact_mod_cast (show 2*(S (S^[t] x)+1) ≤ 3*(S^[t] x+1) by
        rcases step (oddIter (by omega) o t) with h|h <;> omega)
    rw [Function.iterate_succ_apply',pow_succ]
    linarith only [e,ih]

theorem drop (o : x%2=1) (a : x+1<2^L) :
    ∃ i<L, S (S^[i] x) ≤ S^[i] x := by
  by_contra! u
  have e (j : ℕ) (h : j≤L) : 2^j*(S^[j] x+1)=3^j*(x+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have w := (step (oddIter (by omega) o j)).resolve_right (u j h).not_ge
      rw [Function.iterate_succ_apply',pow_succ,pow_succ 3,mul_assoc,w,
        mul_left_comm (2^j),ih (by omega)]
      ring
  have d := (Nat.Coprime.pow L L (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    (show 2^L ∣ 3^L*(x+1) from ⟨_,(e L le_rfl).symm⟩)
  exact a.not_ge (Nat.le_of_dvd (by omega) d)

theorem block (o : x%2=1) (a : x+1<2^L) :
    (S^[L] x:ℝ)+1 ≤ (3/2:ℝ)^L*(2/3*((x:ℝ)+1)) := by
  obtain ⟨i,l,e⟩ := drop o a
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤L from l)
  have g : (S^[i+1] x:ℝ)+1 ≤ (3/2:ℝ)^i*((x:ℝ)+1) := by
    rw [Function.iterate_succ_apply']
    exact (add_le_add_left (Nat.cast_le.mpr e) _).trans (upper o i)
  rw [Nat.add_comm,Function.iterate_add_apply,pow_add,pow_succ]
  exact (upper (oddIter (by omega) o (i+1)) m).trans
    ((mul_le_mul_of_nonneg_left g (by positivity : 0≤(3/2:ℝ)^m)).trans_eq (by ring))

theorem doubled (a : x+1<2^L) : S^[L] x+1 < 2^(2*L) := by
  rw [two_mul,pow_add]
  have g := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos L)
  rw [mul_add,mul_one] at g
  have := height x L
  have := Nat.two_pow_pos L
  omega

theorem bound (o : x%2=1) (a : x+1<2^L) (h : (2^q-1)*L≤t) :
    (S^[t] x:ℝ)+1 ≤ (3/2:ℝ)^t*((2/3:ℝ)^q*((x:ℝ)+1)) := by
  induction q generalizing x L t with
  | zero => simpa using upper o t
  | succ q ih =>
    have r : (2^(q+1)-1)*L = (2^q-1)*(2*L)+L := by
      rw [pow_succ,←mul_assoc,←Nat.succ_mul]
      congr 1
      have := Nat.two_pow_pos q
      omega
    rw [r] at h
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show L≤t by omega)
    have b := ih (oddIter (by omega) o L) (doubled a)
      (show (2^q-1)*(2*L) ≤ m by omega)
    rw [e,Nat.add_comm,Function.iterate_add_apply,pow_add,pow_succ (2/3:ℝ)]
    apply b.trans
    apply le_trans _ (le_of_eq (by ring :
      (3/2:ℝ)^m*((2/3:ℝ)^q*((3/2:ℝ)^L*(2/3*((x:ℝ)+1)))) = _))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (block o a) (by positivity)) (by positivity)

#print axioms drop
#print axioms block
#print axioms bound
end FloorGrowthLoss

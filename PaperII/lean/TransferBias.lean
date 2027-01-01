import TransferCodes
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit
open scoped Classical
noncomputable section
theorem strip (E r t a : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (at' : a ≤ t) (ar : a ≤ r) (te : t ≤ E) (re : r ≤ E)
    (left : (r:ℝ) ≤ q*((E-t:ℕ):ℝ)) (right : ((E-r:ℕ):ℝ) ≤ q*((E-t:ℕ):ℝ)) :
    ((E-t).choose (r-a) : ℝ) ≤ q^t * E.choose r := by
  induction t generalizing a r E with
  | zero => obtain rfl : a = 0 := by omega
            simp
  | succ t ih =>
    cases E with
    | zero => omega
    | succ E =>
      simp only [Nat.succ_sub_succ_eq_sub] at left right ⊢
      have aux (k : ℕ) (hk : ((k+1:ℕ):ℝ) ≤ q*((E-t:ℕ):ℝ)) :
          (E.choose k:ℝ) ≤ q*(E+1).choose (k+1) := by
        have u : ((k+1:ℕ):ℝ) ≤ q*((E+1:ℕ):ℝ) :=
          hk.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hq)
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (↑(E+1:ℕ):ℝ))
        rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul]
        nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg ((E+1).choose (k+1)) (α:=ℝ))]
      rw [pow_succ, mul_assoc]
      cases a with
      | zero =>
        by_cases p : r ≤ E
        · have k : (E.choose r:ℝ) ≤ q*(E+1).choose r := by
            rw [← Nat.choose_symm p,← Nat.choose_symm re,show E+1-r=E-r+1 by omega]
            exact aux _ (by rwa [show E-r+1=E+1-r by omega])
          exact (ih E r 0 (by omega) (by omega) (by omega) p left
            ((Nat.cast_le.mpr (by omega : E-r ≤ E+1-r)).trans right)).trans
              (mul_le_mul_of_nonneg_left k (by positivity))
        · rw [Nat.sub_zero,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
          positivity
      | succ a =>
        cases r with
        | zero => omega
        | succ r =>
          rw [Nat.succ_sub_succ_eq_sub] at right ⊢
          exact (ih E r a (by omega) (by omega) (by omega) (by omega)
            ((Nat.cast_le.mpr (by omega : r ≤ r+1)).trans left) right).trans
            (mul_le_mul_of_nonneg_left (aux _ left) (by positivity))

def part (E r t : ℕ) (P : Finset ℕ) := (codes E r).filter fun x => x%2^t ∈ P

theorem partBound {E r t : ℕ} {q : ℝ} (P : Finset ℕ) (hq : 0 ≤ q)
    (te : t ≤ E) (re : r ≤ E)
    (left : (r:ℝ) ≤ q*((E-t:ℕ):ℝ)) (right : ((E-r:ℕ):ℝ) ≤ q*((E-t:ℕ):ℝ)) :
    ((part E r t P).card : ℝ) ≤ P.card * (q^t * E.choose r) := by
  let f := fun p => (codes E r).filter fun x => x%2^t=p
  have sub : part E r t P ⊆ P.biUnion f := by
    intro x hx
    obtain ⟨g,h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨g,rfl⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  by_cases h : (f p).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have e := (mem_filter.mp a).2.1
    have l := (lift_run t (x%2^t) (x/2^t)).2
    rw [Nat.mod_add_div,b] at l
    have g := (compose x t (E-t)).2
    rw [Nat.add_sub_of_le te,e,l] at g
    have k := fixedCode t (E-t) r p
    rw [Nat.add_sub_of_le te] at k
    exact (Nat.cast_le.mpr k).trans (strip E r t _ q hq (clock_le p t) (by omega) te re left right)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

theorem middle {E r t : ℕ} {q : ℝ} (P : Finset ℕ) (hq : 0 ≤ q) (uq : q ≤ 3/4)
    (te : t ≤ E+1) (re : r ≤ E)
    (left : (↑(r+1:ℕ):ℝ) ≤ q*((E+1-t:ℕ):ℝ))
    (right : ((E+1-(r+1):ℕ):ℝ) ≤ q*((E+1-t:ℕ):ℝ)) :
    ((part (E+1) (r+1) t P).card:ℝ) ≤ (4*P.card*q^t) * (oddCodes E r).card := by
  rw [oddCount,codesExact]
  apply (partBound P hq te (by omega) left right).trans
  have m : E+1 ≤ 4*(r+1) := by
    have w := right.trans (mul_le_mul uq (Nat.cast_le.mpr (show E+1-t ≤ E+1 by omega))
        (by positivity) (by norm_num))
    rw [Nat.cast_sub (by omega : r+1 ≤ E+1)] at w
    push_cast at w
    exact_mod_cast (show (E:ℝ)+1 ≤ 4*(r+1:ℝ) by linarith)
  have e : (E+1).choose (r+1) ≤ 4 * E.choose r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1)
    rw [← Nat.add_one_mul_choose_eq]
    nlinarith [Nat.mul_le_mul_right (E.choose r) m]
  have j : ((E+1).choose (r+1):ℝ) ≤ 4 * (E.choose r:ℝ) := by exact_mod_cast e
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ q^t))
    (Nat.cast_nonneg P.card)).trans (le_of_eq (by ring))
end
end Q3Transfer
#print axioms Q3Transfer.middle

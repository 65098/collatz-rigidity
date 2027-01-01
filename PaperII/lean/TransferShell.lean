import TransferLine
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real
open scoped Classical
noncomputable section
def listCost (Y X b d t : ℕ) (P : Finset ℕ) : ℝ :=
  (shell Y X b d).cost fun y => ∑ x ∈ tree y X b d, hits t P x

def fee (Y X n : ℕ) (u : ℝ) :=
  2*(6/5:ℝ)^n*Y + (6*(n:ℝ))*(4*Y+((X:ℝ)+Y)*fade u^n)

variable {Y X b E n t : ℕ}
theorem shortLine (P : Finset ℕ) (nE : 4*E ≤ n) :
    (∑ x ∈ lines Y X b (n+1) E, hits t P x) ≤ 2*(6/5:ℝ)^n*Y := by
  have h : lines Y X b (n+1) E ⊆ range (2^E*(2*Y)) := by
    intro x hx
    have q := (mem_Ico.mp (mem_filter.mp (memLine.mp hx).2.2.2.2).1).2
    have k := (boundsRun x E).1
    exact mem_range.mpr (lt_of_le_of_lt ((Nat.le_mul_of_pos_left x (by positivity)).trans k)
      (Nat.mul_lt_mul_of_pos_left q (by positivity)))
  have u : (2:ℝ)^E ≤ (6/5:ℝ)^n := calc
    _ ≤ ((6/5:ℝ)^4)^E := by gcongr;norm_num
    _ ≤ _ := by rw [←pow_mul];gcongr;norm_num
  calc
    _ ≤ ∑ _x ∈ lines Y X b (n+1) E, (1:ℝ) := sum_le_sum fun x _ => by
      unfold hits;split <;>norm_num
    _ ≤ ((2^E*(2*Y):ℕ):ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card h).trans (card_range _).le)
    _ ≤ _ := by push_cast; nlinarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg Y)]

theorem fullLine {u : ℝ} (P : Finset ℕ) (a : 0 < u) (c : u ≤ 1/8)
    (s : Regime Y X b n) (ht : 4*(t:ℝ) ≤ u*n)
    (le : E < 3*(n+1)+2) :
    (∑ x ∈ lines Y X b (n+1) E, hits t P x) ≤
      rate t (1/2+2*u) P * (∑ _x ∈ lines Y X b (n+1) E, (1:ℝ)) + fee Y X n u := by
  have hn := s.depth
  by_cases h : 4*E ≤ n
  · apply (shortLine P h).trans
    unfold fee rate fade
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  cases E with
  | zero => omega
  | succ E =>
    have v : (t:ℝ) ≤ u*(↑(E+1:ℕ):ℝ) := by
      have k : (n:ℝ) ≤ 4*(↑(E+1:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 4*(E+1))
      linarith [mul_le_mul_of_nonneg_left k a.le]
    have te : t ≤ E+1 := Nat.cast_le.mp (v.trans (by
      simpa using mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (Nat.cast_nonneg (E+1))))
    apply (deepLine P a c (show n ≤ 4*(E+1) by omega) te v).trans
    apply add_le_add le_rfl
    have uy : (2:ℝ)^(E+2) ≤ Y := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
        (show E+2 ≤ 20*(n+1) by omega)).trans s.tall
    have uy' : (2:ℝ)^(E+1) ≤ Y :=
      (pow_le_pow_right₀ (by norm_num) (by omega : E+1 ≤ E+2)).trans uy
    have g : (E:ℝ)+1 ≤ 6*n := by exact_mod_cast (by omega : E+1 ≤ 6*n)
    unfold fee fade
    apply le_add_of_nonneg_of_le (by positivity)
    gcongr

theorem shellBound {u : ℝ} (P : Finset ℕ) (a : 0 < u) (c : u ≤ 1/8)
    (s : Regime Y X b n) (ht : 4*(t:ℝ) ≤ u*n) :
    listCost Y X b (n+1) t P ≤ rate t (1/2+2*u) P +
      (6*(n:ℝ)) * fee Y X n u / (shell Y X b (n+1)).mass := by
  let w := shell Y X b (n+1)
  have m : (∑ y ∈ w.targets, ∑ _x ∈ tree y X b (n+1), (1:ℝ)) = w.mass := by
    simp [w,Window.mass,Window.n,shell]
  have g := sum_le_sum (s:=range (3*(n+1)+2)) fun i hi => fullLine P a c s ht (mem_range.mp hi)
  rw [sum_add_distrib,←mul_sum,shellSum s.high s.cap,shellSum s.high s.cap,m,
      sum_const,card_range,nsmul_eq_mul] at g
  unfold listCost Window.cost
  rw [div_le_iff₀ s.massPos,add_mul,div_mul_cancel₀ _ s.massPos.ne']
  apply g.trans
  have l : ((3*(n+1)+2:ℕ):ℝ) ≤ 6*n := by exact_mod_cast (by have := s.depth;omega : 3*(n+1)+2 ≤ 6*n)
  unfold fee fade
  gcongr
end
end Q3Transfer
#print axioms Q3Transfer.shellBound

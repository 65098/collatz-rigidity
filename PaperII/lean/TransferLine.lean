import TransferSlice
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real
open scoped Classical
noncomputable section

variable {Y X b d E n t : ℕ}
theorem splitOdd (Y X b d E : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ range (2^(E+1+1)), f z*bins Y X b d (E+1) z) =
    ∑ r ∈ range (E+1), ∑ z ∈ oddCodes E r, f z*bins Y X b d (E+1) z := by
  have h : ∀ r, oddCodes E r =
      (range (2^(E+1+1))).filter fun z =>
        clock z (E+1)=r+1 ∧ run z (E+1)%2=1 ∧ z%2=1 := by
    intro r
    ext z
    simp [oddCodes,codes,and_assoc]
  simp_rw [h,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases p : (fiber Y X b d (E+1) z).Nonempty
  · obtain ⟨k,hk⟩ := p
    obtain ⟨_,o,_,_,g⟩ := memFiber.mp hk
    rw [(advance _ _ _).2] at o
    have v := shell_odd g
    rw [(liftCode (E+1) z k).1,mul_left_comm (3^_)] at v
    have a : run z (E+1)%2=1 := by omega
    have pos : 1 ≤ clock z (E+1) := by rw [clock,o];omega
    have le := clock_le z (E+1)
    have e (r : ℕ) : (clock z (E+1)=r+1 ∧ run z (E+1)%2=1 ∧ z%2=1) ↔
        r=clock z (E+1)-1 := by omega
    simp_rw [e]
    rw [sum_ite_eq']
    simp [show clock z (E+1)-1 ∈ range (E+1) by rw [mem_range]; omega]
  · simp [bins,not_nonempty_iff_eq_empty.mp p]

theorem hitEq (Y X b d E t : ℕ) (P : Finset ℕ) (te : t ≤ E+1) :
    (∑ x ∈ lines Y X b d (E+1), hits t P x) =
    ∑ r ∈ range (E+1), ∑ z ∈ oddCodes E r, hits t P z*bins Y X b d (E+1) z := by
  rw [←splitOdd,←splitLine]
  refine sum_congr rfl fun z _ => ?_
  have a (k : ℕ) : hits t P (z+2^(E+1+1)*k)=hits t P z := by
    have e := Nat.pow_dvd_pow 2 (show t ≤ E+1+1 by omega)
    obtain ⟨m,hm⟩ := e
    rw [hits,hits,hm,mul_assoc,Nat.add_mul_mod_self_left]
  simp only [a,sum_const,nsmul_eq_mul,bins];ring

theorem allEq (Y X b d E : ℕ) :
    (∑ _x ∈ lines Y X b d (E+1), (1:ℝ)) =
    ∑ r ∈ range (E+1), ∑ z ∈ oddCodes E r, bins Y X b d (E+1) z := by
  have h := splitOdd Y X b d E (fun _ => 1)
  simp only [one_mul] at h
  rw [← h,← splitLine Y X b d (E+1) (fun _ => (1:ℝ))]
  simp [bins]

def fade (u : ℝ) := exp (-(u^2)/4)

theorem deepLine {u : ℝ} (P : Finset ℕ) (a : 0 < u) (c : u ≤ 1/8)
    (nE : n ≤ 4*(E+1)) (nt : t ≤ E+1) (ht : (t:ℝ) ≤ u*(↑(E+1:ℕ):ℝ)) :
    (∑ x ∈ lines Y X b d (E+1), hits t P x) ≤
      rate t (1/2+2*u) P * (∑ _x ∈ lines Y X b d (E+1), (1:ℝ)) +
      ((E:ℝ)+1) * (4*2^(E+2)+((X:ℝ)+2^(E+1))*fade u^n) := by
  have cs (x : ℝ) : ((E:ℝ)+1)*x = ∑ _i ∈ range (E+1), x := by simp
  rw [hitEq _ _ _ _ _ _ _ nt, allEq,mul_sum,cs,←sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have re : r ≤ E := by rw [mem_range] at hr;omega
  have q : 0 ≤ 1/2+2*u := by linarith
  have h : 1/2+2*u ≤ 3/4 := by linarith
  have small : (1/2+u)*(↑(E+1:ℕ):ℝ) ≤ (1/2+2*u)*(↑(E+1-t:ℕ):ℝ) := by
    rw [Nat.cast_sub nt]
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t)]
  by_cases loc : (↑(r+1:ℕ):ℝ) ≤ (1/2+2*u)*(↑(E+1-t:ℕ):ℝ) ∧
      ((E+1-(r+1):ℕ):ℝ) ≤ (1/2+2*u)*(↑(E+1-t:ℕ):ℝ)
  · apply (middleSum P q h nt re loc.1 loc.2).trans
    unfold fade
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have far : (1/2+u)*(↑(E+1:ℕ):ℝ) ≤ (r+1:ℝ) ∨
      (1/2+u)*(↑(E+1:ℕ):ℝ) ≤ ((E+1-(r+1):ℕ):ℝ) := by
    by_contra! hn
    exact loc ⟨(by simpa using hn.1.le.trans small),hn.2.le.trans small⟩
  have dec : exp (-(u^2)*(↑(E+1:ℕ):ℝ)) ≤ fade u^n := by
    unfold fade
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have f : (n:ℝ) ≤ 4*(↑(E+1:ℕ):ℝ) := by exact_mod_cast nE
    linarith [mul_le_mul_of_nonneg_left f (sq_nonneg u)]
  have v : 0 ≤ rate t (1/2+2*u) P * ∑ z ∈ oddCodes E r, bins Y X b d (E+1) z := by
    unfold bins rate
    positivity
  exact (farSum P a (by linarith) re far).trans
    ((mul_le_mul_of_nonneg_left dec (by positivity)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left v)))
end
end Q3Transfer
#print axioms Q3Transfer.deepLine

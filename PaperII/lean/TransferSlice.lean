import TransferFiber
import TransferTail
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real
open scoped Classical
noncomputable section
def hits (t : ℕ) (P : Finset ℕ) (x : ℕ) : ℝ := if x%2^t ∈ P then 1 else 0
def rate (t : ℕ) (q : ℝ) (P : Finset ℕ) : ℝ := 4*P.card*q^t
def bins (Y X b d E : ℕ) (z : ℕ) : ℝ := (fiber Y X b d E z).card

variable {Y X b d E r t : ℕ}
theorem bin_le (z : ℕ) : bins Y X b d E z ≤ (X:ℝ)/2^E+1 := by
  have h : fiber Y X b d E z ⊆ range (X/2^E+1) := by
    intro k hk
    have a := (memFiber.mp hk).1
    refine mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_))
    rw [pow_succ] at a
    nlinarith
  have a := (card_le_card h).trans (card_range _).le
  refine (Nat.cast_le.mpr a).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  gcongr
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm]; exact_mod_cast Nat.mul_div_le X (2^E)

theorem middleSum {q : ℝ} (P : Finset ℕ) (hq : 0 ≤ q) (uq : q ≤ 3/4)
    (te : t ≤ E+1) (re : r ≤ E)
    (left : (↑(r+1:ℕ):ℝ) ≤ q*((E+1-t:ℕ):ℝ))
    (right : ((E+1-(r+1):ℕ):ℝ) ≤ q*((E+1-t:ℕ):ℝ)) :
    (∑ z ∈ oddCodes E r, hits t P z * bins Y X b d (E+1) z) ≤
      rate t q P * (∑ z ∈ oddCodes E r, bins Y X b d (E+1) z) + 4*2^(E+2) := by
  let A := oddCodes E r
  let B := A.filter fun z => z%2^t ∈ P
  let f := bins Y X b d (E+1)
  have eq : (∑ z ∈ A, hits t P z*f z) = ∑ z ∈ B, f z := by
    simp [B,sum_filter,hits,ite_mul]
  rw [eq]
  have l : B ⊆ part (E+1) (r+1) t P := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  have m : (B.card:ℝ) ≤ rate t q P*A.card :=
    (Nat.cast_le.mpr (card_le_card l)).trans (middle P hq uq te re left right)
  have n : (B.card:ℝ) ≤ 2^(E+2) := by
    have u : B ⊆ range (2^(E+2)) := fun _ h =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    exact_mod_cast (card_le_card u).trans (card_range _).le
  have hp : A.Nonempty := card_pos.mp (by
    unfold A
    rw [oddCount,codesExact]
    exact Nat.choose_pos re)
  obtain ⟨z,hz,zmin⟩ := exists_min_image A f hp
  calc
    _ ≤ ∑ _i ∈ B, (f z+4) := sum_le_sum fun i hi => by
      unfold f bins
      exact_mod_cast fiberGap (Y:=Y) (X:=X) (b:=b) (d:=d) (mem_filter.mp hi).1 hz
    _ = (B.card:ℝ)*f z+4*B.card := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ rate t q P*A.card*f z+4*2^(E+2) :=
      add_le_add (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)) (by gcongr)
    _ ≤ _ := by
      rw [mul_assoc]
      have pos : 0 ≤ rate t q P := by unfold rate; positivity
      gcongr
      rw [← nsmul_eq_mul,←sum_const]
      exact sum_le_sum zmin

theorem farSum {u : ℝ} (P : Finset ℕ) (a : 0 < u) (c : u ≤ 1/4)
    (re : r ≤ E)
    (far : (1/2+u)*(↑(E+1:ℕ):ℝ) ≤ (r+1:ℝ) ∨
      (1/2+u)*(↑(E+1:ℕ):ℝ) ≤ ((E+1-(r+1):ℕ):ℝ)) :
    (∑ z ∈ oddCodes E r, hits t P z * bins Y X b d (E+1) z) ≤
      ((X:ℝ)+2^(E+1))*exp (-(u^2)*(↑(E+1:ℕ):ℝ)) := by
  have k : ((oddCodes E r).card:ℝ) ≤ 2^(E+1)*exp (-(u^2)*(↑(E+1:ℕ):ℝ)) := by
    have g := card_filter_le (codes (E+1) (r+1)) (fun z => z%2=1)
    rw [codesExact] at g
    apply (Nat.cast_le.mpr g).trans
    rcases far with h|h
    · exact biased (by omega) a c (by simpa using h)
    · rw [←Nat.choose_symm (show r+1 ≤ E+1 by omega)]
      exact biased (by omega) a c h
  calc
    _ ≤ ∑ _z ∈ oddCodes E r, ((X:ℝ)/2^(E+1)+1) := by
      apply sum_le_sum
      intro z _
      refine le_trans ?_ (bin_le (Y:=Y) (b:=b) (d:=d) z)
      unfold hits
      split
      · simp
      · rw [zero_mul]; exact Nat.cast_nonneg _
    _ ≤ (2^(E+1)*exp (-(u^2)*(↑(E+1:ℕ):ℝ)))*((X:ℝ)/2^(E+1)+1) := by
      rw [sum_const,nsmul_eq_mul];gcongr
    _ = _ := by field_simp
end
end Q3Transfer
#print axioms Q3Transfer.middleSum
#print axioms Q3Transfer.farSum

-- Lean 4.19 / 4.30-rc2. No Guard assumption for the slope-matched obstruction.
import GuardPeakFamily
namespace GuardPeakClock
open CrossScale Clock24
theorem row {a y r j d : Nat} (p : 2≤r)
    (eq : 3^r*(y+1)=2^j*a+1) (sync : run y d=run (2^j*a) d)
    (count : r≤odds y d) : j<d := by
  apply Nat.lt_of_not_ge
  intro le
  have hit : run y j=a := by
    rw [← Nat.add_sub_of_le le,shifted,sync,← shifted,Nat.add_sub_of_le le,PrimitiveRoots.halve]
  have inc (k : Nat) (l : d≤k) : odds y d≤odds y k := by
    induction k with
    | zero => rw [show d=0 by omega];exact Nat.le_refl _
    | succ k ih =>
      by_cases h : d=k+1
      · rw [h];exact Nat.le_refl _
      have := ih (by omega)
      rw [odds];omega
  have mono := inc j le
  have pos : 0<j := by
    by_cases h : j=0
    · rw [h,odds] at mono;omega
    omega
  have ev : y%2=0 := by
    have w : 2∣2^j*a := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 pos) _
    by_cases h : y%2=0
    · exact h
    have z := Nat.dvd_mul_left_of_dvd (show 2∣y+1 by omega) (3^r)
    rw [eq] at z;omega
  exact Nat.not_lt_of_ge (Nat.le_trans count mono) (deficit ev p eq hit)

theorem adjacent : 3^1*(2+1)=2^3*1+1 ∧ run 2 2=run (2^3*1) 2 ∧ odds 2 2=1 := by
  decide
#print axioms row
end GuardPeakClock

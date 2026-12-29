import PortResidualCriterion
import DensityTargets

namespace DensitySquare
open PortResidualRim PortResidualCriterion

def D (c : ℕ) := K c * (4*(c+1)+1)

private theorem square {n : ℕ} (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; nlinarith

theorem absorb {c n : ℕ} (h : 4+2*c+8*D c ≤ n)
    (b : 2*D c * baseBill c (n*n) (2*(n*n)) ≤ n*3^(2*(n*n))) :
    target c (n*n) (2*(n*n)) (2*(c+1)*n) := by
  let B := baseBill c (n*n) (2*(n*n))
  let P := 3^(2*(n*n))
  have p : 0 < P := by unfold P; positivity
  have w : 8*D c*n ≤ 2^n :=
    (Nat.mul_le_mul_right n (by omega : 8*D c ≤ n)).trans (square (by omega))
  have f : K c*(2*(2*(c+1)*n)+1) ≤ D c*n := by
    unfold D
    rw [mul_assoc (K c)]
    apply Nat.mul_le_mul_left
    nlinarith
  apply reduce (a:=n) (by nlinarith [Nat.zero_le (c*c*(n*n)), Nat.zero_le (c*(n*n))])
    (by nlinarith)
  rw [show 2*(n*n)+1-n*n = n*n+1 by omega]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ f)
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  change 2*(D c*n*(2^n*B+(2*(n*n)+1)*(2*P))) < 2*(2^n*((n*n+1)*P))
  have u := Nat.mul_le_mul_left (n*2^n) b
  have v := Nat.mul_le_mul_right ((n*n+1)*P) w
  change n*2^n*(2*D c*B) ≤ n*2^n*(n*P) at u
  linarith only [u,v,show 0 < 2^n*P by positivity, Nat.zero_le (D c*n*P)]

end DensitySquare

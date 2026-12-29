-- Lean 4.19 / 4.30-rc2. Conditional on the finite Net and the two shell counts.
import Proofs.TurnBudget
import OrbitProject
namespace OrbitPower
open OrbitWindows TurnBudget GateTest PrimitiveRoots Classical
noncomputable def shell (M : Nat) := tally (fun t => M≤t ∧ Boundary t) (2*M)

theorem compress {N q R c M : Nat} (net : Net N q R) (big : 2≤N)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : N≤c*tally (fun x => ¬Converges (N+x)) N)
    (l : q≤M) (r : R+1≤M) :
    N≤120*c*(shell (4*N)+1)*M := by
  have h : B N≤3*shell (4*N) := by
    unfold B shell
    rw [show 2*(4*N)=8*N by omega]
    exact OrbitProject.project N
  apply Nat.le_trans (total net big yes no)
  have t := Nat.mul_le_mul (show 6*q≤6*M by omega)
    (show 6*B N+3≤18*(shell (4*N)+1) by omega)
  have u := Nat.mul_le_mul (show 2*R+1≤2*M by omega)
    (show 2*B N+3≤6*(shell (4*N)+1) by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left c (Nat.add_le_add t u))
  rw [Nat.mul_mul_mul_comm 6 M 18,Nat.mul_mul_mul_comm 2 M 6,← Nat.add_mul]
  apply Nat.le_of_eq
  rw [show 6*18+2*6=120 by decide]
  ac_rfl

theorem power {N q R c M a b L : Nat} (net : Net N q R) (big : 2≤N)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : N≤c*tally (fun x => ¬Converges (N+x)) N)
    (l : q≤M) (r : R+1≤M) (size : M^(a+b)≤L^(a+b)*N^b) :
    N^a≤(120*c*(shell (4*N)+1)*L)^(a+b) := by
  have w := Nat.pow_le_pow_left (compress net big yes no l r) (a+b)
  rw [Nat.pow_add N,Nat.mul_pow] at w
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<N) (n:=b))
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.le_trans w (Nat.mul_le_mul_left _ size)
#print axioms power
end OrbitPower

import Proofs.TurnBudget
import OrbitProject

namespace TurnScale
open TurnBudget OrbitWindows GateTest PrimitiveRoots

noncomputable def B' (N : Nat) := tally (fun t => 4*N≤t ∧ Boundary t) (8*N)

theorem project {N q R c : Nat} (net : Net N q R) (big : 2≤N)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : N≤c*tally (fun x => ¬Converges (N+x)) N) :
    N ≤ c*(6*q*(18*B' N+3)+(2*R+1)*(6*B' N+3)) := by
  have h : B N≤3*B' N := OrbitProject.project N
  apply Nat.le_trans (TurnBudget.total net big yes no)
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem square {q c : Nat} (net : Net (q*q) q (5*q)) (big : 2≤q*q)
    (yes : q*q≤c*tally (fun x => Converges (q*q+x)) (q*q))
    (no : q*q≤c*tally (fun x => ¬Converges (q*q+x)) (q*q)) :
    q ≤ 174*c*(B' (q*q)+1) := by
  have p := net.pos
  apply Nat.le_of_mul_le_mul_left _ p
  apply Nat.le_trans (project net big yes no)
  apply Nat.le_trans (Nat.mul_le_mul_left c (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show 2*(5*q)+1≤11*q by omega)) _))
  rw [Nat.mul_comm 6 q,Nat.mul_comm 11 q,Nat.mul_assoc q 6,Nat.mul_assoc q 11,
    ← Nat.mul_add q,Nat.mul_left_comm c q,Nat.mul_comm 174 c,Nat.mul_assoc c]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  omega

end TurnScale

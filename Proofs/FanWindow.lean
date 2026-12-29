import SpineMass
import FanActual
import Proofs.FirstBudget

namespace FanWindow
open FirstBudget FanActual SpineFan PortMinimum PairDelay PrimitiveRoots WordCover OddCharge Classical

theorem project (a D E j u B : Nat) (q : Min a j u) (big : 3*B+1<2*u) :
    Mass (2^j*a) D E ≤ tally (fun i => HighMinimum a B (2^D+i)) (2^D) * 2^E := by
  unfold Mass pairs tally
  rw [Nat.mul_comm _ (2^E), ← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  rw [← SpineMass.flat (2^E)]
  apply HubVariance.mono
  intro v _
  by_cases r : Hit (2^j*a) (2^D+i) (2^E+v)
  · obtain ⟨t, _, e⟩ := r
    have y : HighMinimum a B (2^D+i) := ⟨a,j,u,⟨0,rfl⟩,q,⟨t,e⟩,.inr big⟩
    simp [bit,y]
    split <;> omega
  · simp [bit,r]

theorem bound (a D E k m T B W l j u : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l)
    (q : Min a j u) (big : 3*B+1<2*u) :
    20^k*Mass (2^j*a) D E ≤ cost D k m T B W l * 2^E := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (project a D E j u B q big))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (FanActual.minimum a D k m T B W l pos p dep time cap cut size level h)

theorem window (a D E k m T B W l j u : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l)
    (q : Min a j u) (big : 3*B+1<2*u)
    (C : Nat) (many : 2^D*2^E < C*Mass (2^j*a) D E) :
    20^k*2^D < C*cost D k m T B W l := by
  have z := Nat.mul_lt_mul_of_pos_left many (show 0<20^k from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm (20^k) C, ← Nat.mul_assoc] at z
  have r := Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left C
    (bound a D E k m T B W l j u pos p dep time cap cut size level h q big))
  rw [← Nat.mul_assoc C] at r
  exact Nat.lt_of_mul_lt_mul_right r

end FanWindow

import ExitDeadline
import Proofs.DelayedTrace
import Proofs.SharedShell
namespace DeadlineTrace
open ExitDeadline SharedShell PostLandingTrace PrimitiveRoots OddCharge WordCover Classical

def Clean (P : Nat → Prop) (d B n M H : Nat) (U : Nat → Nat) (i : Nat) :=
  P (2^d+i) ∧ (∃ z, MobileTail.Arrive B n (2^d) z i) ∧
    ¬Delayed B n (2^d) M H U i

def cost (d k m T W l M H : Nat) :=
  m*budget (d+1) k T +
    2*W*(m*(9*k)+1)*(2^H*(22*(19^k*2^(l+H))+20^k*(9*k*M)))

-- The same deadline exception is used for every anchor in the list.
theorem combined (P : Nat → Prop) (d k m T B W l M H : Nat) (U : Nat → Nat)
    (p : 2≤k) (depth : m*(k-1)+9*k≤d+1)
    (cap : 2*T<2^(d+1-m*(k-1))) (enough : m*(9*k)≤T)
    (cut : 2^(d+1-m*(k-1))≤B+1) (size : m*(9*k)*(2*2^d)<B*W)
    (level : B<2^l) (range : 9*k≤l+H) :
    20^k*shell P d ≤
      20^k*tally (Clean P d B (m*(9*k)) M H U) (2^d) + cost d k m T W l M H := by
  let A := Late (2^d) (m*(9*k)) (d+1-m*(k-1))
  let E := Delayed B (m*(9*k)) (2^d) M H U
  let F := Clean P d B (m*(9*k)) M H U
  have part : shell P d ≤ tally F (2^d) + (tally A (2^d) + tally E (2^d)) := by
    unfold shell tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    change bit (P (2^d+i)) ≤ bit (F i) + (bit (A i) + bit (E i))
    by_cases s : P (2^d+i)
    · by_cases t : E i
      · simp [bit,s,t];omega
      rcases firstOrLate (D:=d) (i:=i) (n:=m*(9*k)) cut with a|a
      · have f : F i := ⟨s,a,t⟩
        simp [bit,s,f]
      · have v : A i := a
        simp [bit,s,v];omega
    · simp [bit,s]
  have q := Nat.mul_le_mul_left (20^k) part
  rw [Nat.mul_add,Nat.mul_add] at q
  exact Nat.le_trans q (Nat.add_le_add_left (Nat.add_le_add (schedule d k m T p depth cap enough)
    (PostLandingTrace.total _ _ _ _ l k _ _ U (by omega) size level range)) _)

theorem retain (P : Nat → Prop) (C d k m T B W l M H : Nat) (U : Nat → Nat)
    (pos : 2^d < 2*C*shell P d)
    (p : 2≤k) (depth : m*(k-1)+9*k≤d+1)
    (cap : 2*T<2^(d+1-m*(k-1))) (enough : m*(9*k)≤T)
    (cut : 2^(d+1-m*(k-1))≤B+1) (size : m*(9*k)*(2*2^d)<B*W)
    (level : B<2^l) (range : 9*k≤l+H)
    (small : 4*C*cost d k m T W l M H ≤ 20^k*2^d) :
    2^d < 4*C*tally (Clean P d B (m*(9*k)) M H U) (2^d) := by
  have q := Nat.mul_le_mul_left (4*C) (combined P d k m T B W l M H U p depth cap enough cut size level range)
  have t := Nat.mul_lt_mul_of_pos_left pos (show 0<20^k from Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_left_comm (4*C) (20^k),Nat.mul_left_comm (4*C) (20^k)] at q
  apply Nat.lt_of_mul_lt_mul_left (a:=20^k)
  rw [Nat.mul_left_comm (20^k) (2*C),Nat.mul_assoc 2 C] at t
  rw [Nat.mul_left_comm (20^k) (4*C),Nat.mul_assoc 4 C] at q
  omega
end DeadlineTrace

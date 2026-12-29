import DelaySchedule
import Proofs.SharedShell

namespace ScheduleShell
open DelaySchedule SharedShell PrimitiveRoots WordCover OddCharge Classical

/-- An uncaught point either never lands or avoids the listed orbits
through the first landing plus 9*k further shortcut steps. -/
def Outside (P : Nat → Prop) (d j k M : Nat) (U : Nat → Nat) (i : Nat) :=
  P (2^d+i) ∧ ¬Catch j (2^d) k M U i

def cost (d j J k M h w T W V : Nat) :=
  2*W*(T+1)*((19^J*2^(j+1))*(k+1)) +
  2*V*(T+1)*(22*(19^J*2^h)+20^J*(9*J*M)) +
  w*ExitDeadline.budget (d+1) J T

theorem combined (P : Nat → Prop) (d j J k M h w T W V : Nat) (U : Nat → Nat)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V) :
    20^J*shell P d ≤ 20^J*tally (Outside P d j k M U) (2^d) +
      cost d j J k M h w T W V := by
  have s : shell P d ≤ tally (Outside P d j k M U) (2^d) +
      tally (Catch j (2^d) k M U) (2^d) := by
    unfold shell tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases a : Catch j (2^d) k M U i <;> by_cases p : P (2^d+i) <;>
      simp [Outside,bit,a,p]
  have q := Nat.mul_le_mul_left (20^J) s
  rw [Nat.mul_add] at q
  exact Nat.le_trans q (Nat.add_le_add_left (allTimes d j J k M h w T W V U
    large margin gap g start cut depth time cap size size2) _)

theorem retain (P : Nat → Prop) (C d j J k M h w T W V : Nat) (U : Nat → Nat)
    (pos : 2^d < 2*C*shell P d)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V)
    (small : 4*C*cost d j J k M h w T W V ≤ 20^J*2^d) :
    2^d < 4*C*tally (Outside P d j k M U) (2^d) := by
  have q := Nat.mul_le_mul_left (4*C) (combined P d j J k M h w T W V U
    large margin gap g start cut depth time cap size size2)
  have t := Nat.mul_lt_mul_of_pos_left pos (show 0<20^J from Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_left_comm (4*C) (20^J),Nat.mul_left_comm (4*C) (20^J)] at q
  apply Nat.lt_of_mul_lt_mul_left (a:=20^J)
  rw [Nat.mul_left_comm (20^J) (2*C),Nat.mul_assoc 2 C] at t
  rw [Nat.mul_left_comm (20^J) (4*C),Nat.mul_assoc 4 C] at q
  omega

end ScheduleShell

-- Lean 4.19.0. Requires the unified core Proofs.TimedSchedule plus JointClocks.
import Proofs.TimedSchedule
import JointClocks
namespace TimelyJoint
open JointDelay DelayChain TimedSchedule SharedShell SharedTrace PrimitiveRoots
open CrossScale Clock24 FloorVisits WordCover OddCharge Classical

def Strong (P : Nat → Prop) (d j J k M h0 T : Nat) (U : Nat → Nat) (i : Nat) :=
  Clean P d j k M h0 T U i ∧ ¬Loss d j J k T i

theorem retain (P : Nat → Prop) (C d j J k M h w T W V : Nat) (U : Nat → Nat)
    (pos : 2^d < 2*C*shell P d)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V)
    (small : 4*C*(ScheduleShell.cost d j J k M h w T W V + billAt d J k T*d) ≤ 20^J*2^d) :
    2^d < 4*C*tally (Strong P d j J k M (d+1-w*(J-1)) T U) (2^d) := by
  let h0 := d+1-w*(J-1)
  have a : tally (Clean P d j k M h0 T U) (2^d) ≤
      tally (Strong P d j J k M h0 T U) (2^d)+tally (Loss d j J k T) (2^d) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases b : Loss d j J k T i <;> simp [Strong,bit,b] <;> split <;> omega
  have z := Nat.le_of_lt (Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide)
    (show d+1-w*(J-1)≤j by omega)))
  have l := JointDelay.total d j J k T (by omega) z g margin
  have y := Nat.mul_le_mul_left (20^J) a
  rw [Nat.mul_add] at y
  have c := TimedSchedule.combined P d j J k M h w T W V U large margin gap
    (by omega) start cut depth time cap size size2
  have f : 20^J*shell P d ≤ 20^J*tally (Strong P d j J k M h0 T U) (2^d) +
      (ScheduleShell.cost d j J k M h w T W V + billAt d J k T*d) := by
    unfold h0 at *;omega
  have q := Nat.mul_le_mul_left (4*C) f
  have t := Nat.mul_lt_mul_of_pos_left pos (show 0<20^J from Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_left_comm (4*C) (20^J),Nat.mul_left_comm (4*C) (20^J)] at q
  apply Nat.lt_of_mul_lt_mul_left (a:=20^J)
  rw [Nat.mul_left_comm (20^J) (2*C),Nat.mul_assoc 2 C] at t
  rw [Nat.mul_left_comm (20^J) (4*C),Nat.mul_assoc 4 C] at q
  unfold h0 at *
  omega

theorem extend {P : Nat → Prop} {d j J k M h0 T i : Nat} {U : Nat → Nat}
    (p : Strong P d j J k M h0 T U i) (margin : 3*J≤k)
    (m : Nat) (big : level j k m<d) :
    ∃ y r z t, Landing (2^(level j k m)) (2^d+i) y r ∧
      Landing (2^j) (2^d+i) z t ∧ t≤T ∧ r+m*(9*k+1)≤t ∧
      ∀ b≤r+m*(9*k+1)+9*k, ¬Trace M U (run (2^d+i) b) := by
  obtain ⟨⟨_,f,_,z,t,s,a⟩,q⟩ := p
  have ok : ¬Fail j k m (2^d) T J i := by
    rintro ⟨u,l,w⟩
    have e := Nat.mul_le_mul_right (3*k+11) (show u+1≤m by omega)
    exact q ⟨_,by unfold level at *;omega,Nat.le_add_right _ _,.inl w⟩
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show level j k m+1≤d by omega)
  rw [Nat.pow_succ] at high
  have : 0<2^(level j k m) := Nat.pow_pos (by decide)
  obtain ⟨v,r,b,u⟩ := chain a s (by omega : 2^(level j k m)<2^d) margin ok
  exact ⟨v,r,z,t,b,a,s,u,fun b l e => f ⟨z,t,a,b,by omega,e⟩⟩
#print axioms retain
#print axioms extend
end TimelyJoint

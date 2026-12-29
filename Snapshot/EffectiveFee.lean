-- Lean 4.19.0, core Proofs.JointPair. All constants integral.
import Proofs.JointPair
namespace EffectiveFee
open JointDelay

def wide (d b T : Nat) := (4*T+1)*2^(d-b)
def full (d j J k M h w T : Nat) :=
  ScheduleShell.cost d j J k M h w T (wide d j T) (wide d h T) + billAt d J k T*d

theorem normalize (d j J k M h w T : Nat) (a : j≤d) (b : h≤d)
    (s : 20^J*M≤19^J*2^h) :
    full d j J k M h w T ≤
      (4*T+1)*(T+1)*(4*(k+1)+2*(22+9*J)+88*w+4*(k+1+22*(9*J+1))*d)*(19^J*2^d) := by
  have z : 22*(19^J*2^h)+20^J*(9*J*M) ≤ (22+9*J)*(19^J*2^h) := by
    rw [Nat.add_mul,Nat.mul_left_comm (20^J)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ s) _
  unfold full ScheduleShell.cost wide ExitDeadline.budget billAt
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _) _) _)
  rw [Nat.pow_succ 2 j,Nat.pow_succ 2 d]
  have f : 2^(d-j)*2^j=2^d := by rw [← Nat.pow_add,Nat.sub_add_cancel a]
  have g : 2^(d-h)*2^h=2^d := by rw [← Nat.pow_add,Nat.sub_add_cancel b]
  rw [Nat.mul_add ((4*T+1)*(T+1)),Nat.mul_add ((4*T+1)*(T+1)),
    Nat.mul_add ((4*T+1)*(T+1)),Nat.add_mul _ _ (19^J*2^d),Nat.add_mul _ _ (19^J*2^d),Nat.add_mul _ _ (19^J*2^d)]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · rw [show 4=2*2 by decide]
        conv => rhs; rhs; rhs; rw [← f]
        exact Nat.le_of_eq (by ac_rfl)
      · conv => rhs; rhs; rhs; rw [← g]
        exact Nat.le_of_eq (by ac_rfl)
    · rw [show 88=44*2 by decide]
      exact Nat.le_of_eq (by ac_rfl)
  · rw [show 4=2*2 by decide]
    exact Nat.le_of_eq (by ac_rfl)

theorem absorb (r J : Nat) (e : J=112*r) :
    2^(8*r)*19^J≤20^J := by
  rw [show J=14*(8*r) by omega,Nat.pow_mul 19,Nat.pow_mul 20,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem small (C d j J k M h w T r : Nat) (base : 100≤r)
    (c : C≤2^r) (lo : 100*J≤d) (high : d≤2^r)
    (a : j≤d) (b : h≤d) (s : M≤2^r) (deep : J+r≤h)
    (e : J=112*r) (g : k≤d) (u : w≤d) (v : T≤20*d) :
    4*C*full d j J k M h w T≤20^J*2^d := by
  have z : 20^J*M≤19^J*2^h := by
    have f := Nat.pow_le_pow_left (by decide : 20≤19*2) J
    rw [Nat.mul_pow] at f
    apply Nat.le_trans (Nat.mul_le_mul f s)
    rw [Nat.mul_assoc,← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) deep)
  let A := 2^(r+10)
  have A0 : A=2^r*1024 := by unfold A;rw [Nat.pow_add]
  have f : 4*C≤A := by omega
  have t : 4*T+1≤A := by omega
  have l : T+1≤A := by omega
  have p : 4*(k+1)+2*(22+9*J)+88*w+4*(k+1+22*(9*J+1))*d≤A*A := by
    have y : 4*(k+1)+2*(22+9*J)+88*w+4*(k+1+22*(9*J+1))≤A := by omega
    have x := Nat.mul_le_mul y (show d+1≤A by omega)
    rw [Nat.mul_succ,Nat.add_mul] at x
    omega
  apply Nat.le_trans (Nat.mul_le_mul f (normalize d j J k M h w T a b z))
  apply Nat.le_trans (Nat.mul_le_mul_left A (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul t l) p)))
  have y : A*(A*A*(A*A))≤2^(8*r) := by
    unfold A
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ y) (absorb r J e))
#print axioms small
end EffectiveFee
